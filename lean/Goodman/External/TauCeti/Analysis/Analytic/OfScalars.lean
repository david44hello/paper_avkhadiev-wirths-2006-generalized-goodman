/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Analytic/OfScalars.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Scalar formal multilinear series -/

public section

open scoped BigOperators ENNReal NNReal

namespace FormalMultilinearSeries

variable {𝕜 E : Type*} [Field 𝕜] [Ring E] [Algebra 𝕜 E] [TopologicalSpace E] [IsTopologicalRing E]

/-- Evaluating a term of the change-of-origin series of a scalar series at two constant vectors
produces the corresponding binomial coefficient. -/
theorem changeOriginSeries_ofScalars_apply {𝕂 R : Type*} [NontriviallyNormedField 𝕂]
    [NormedCommRing R] [NormedAlgebra 𝕂 R] (c : ℕ → 𝕂) (x y : R) (n l : ℕ) :
    (((ofScalars R c).changeOriginSeries n l) (fun _ ↦ x)) (fun _ ↦ y) =
      Nat.choose (n + l) l • (c (n + l) • (x ^ l * y ^ n)) := by
  -- The change-of-origin API exposes this coefficient through its defining finite sum. After
  -- unfolding it, each summand places `x` at the `l` indices of its finset and `y` elsewhere.
  rw [changeOriginSeries]
  simp only [_root_.sum_apply]
  simp_rw [changeOriginSeriesTerm_apply]
  have hx (s : {s : Finset (Fin (n + l)) // s.card = l}) :
      ofScalars R c (n + l) (s.val.piecewise (fun _ ↦ x) (fun _ ↦ y)) =
        c (n + l) • (x ^ l * y ^ n) := by
    simp only [ofScalars, _root_.smul_apply, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
      List.prod_ofFn, Finset.prod_piecewise, Finset.univ_inter, Finset.prod_const,
      Finset.card_univ_sdiff, Fintype.card_fin, s.property, Nat.add_sub_cancel]
  simp_rw [hx]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin]

/-- Inside the ball of convergence of a scalar series, the binomially weighted coefficient
series sums to the corresponding coefficient after changing the origin to `y`. -/
theorem _root_.TauCeti.hasSum_choose_mul_mul_pow_changeOrigin_ofScalars
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂] {c : ℕ → 𝕂} {y : 𝕂}
    (hy : ‖y‖ₑ < (ofScalars 𝕂 c).radius) (k : ℕ) :
    HasSum (fun n ↦ (n.choose k : 𝕂) * c n * y ^ (n - k))
      ((ofScalars 𝕂 c).changeOrigin y k fun _ ↦ 1) := by
  have hsum := hasSum_apply
    (((ofScalars 𝕂 c).hasFPowerSeriesOnBall_changeOrigin k (pos_of_gt hy)).hasSum
      (mem_eball_zero_iff.mpr hy)) fun _ ↦ (1 : 𝕂)
  rw [zero_add] at hsum
  -- Reindex along `l ↦ l + k`; the binomial coefficient vanishes at indices below `k`.
  refine ((add_left_injective k).hasSum_iff fun n hn ↦ ?_).mp (hsum.congr_fun fun l ↦ ?_)
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp fun h ↦ hn ⟨n - k, Nat.sub_add_cancel h⟩)]
  · simp only [Function.comp_apply, changeOriginSeries_ofScalars_apply,
      Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, one_pow, mul_one]
    rw [add_comm l k, Nat.choose_symm_add]
    ring

/-- Inside its ball of convergence, the iterated derivatives of a scalar power series are
given by the termwise differentiated series. -/
theorem _root_.HasFPowerSeriesOnBall.iteratedDeriv_eq_tsum_descFactorial_mul_pow
    {𝕂 : Type*} [NontriviallyNormedField 𝕂] [CompleteSpace 𝕂]
    {f : 𝕂 → 𝕂} {c : ℕ → 𝕂} {r : ℝ≥0∞}
    (hf : HasFPowerSeriesOnBall f (ofScalars 𝕂 c) 0 r) {y : 𝕂} (hy : ‖y‖ₑ < r) (n : ℕ) :
    iteratedDeriv n f y = ∑' k : ℕ, (k.descFactorial n : 𝕂) * c k * y ^ (k - n) := by
  set p := ofScalars 𝕂 c
  -- the `n`-th derivative at `y` is `n!` times the `n`-th coefficient of the series recentred
  -- at `y`, and that coefficient is the sum of the change-of-origin series
  have hderiv : iteratedDeriv n f y = (n.factorial : 𝕂) * p.changeOrigin y n fun _ ↦ 1 := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [zero_add, nsmul_eq_mul] using ((hf.changeOrigin hy).factorial_smul 1 n).symm
  have hsum := TauCeti.hasSum_choose_mul_mul_pow_changeOrigin_ofScalars
    (hy.trans_le hf.r_le) n
  rw [hderiv]
  refine ((hsum.mul_left (n.factorial : 𝕂)).congr_fun fun k ↦ ?_).tsum_eq.symm
  simp only [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  ring

/-- The iterated derivatives at zero of the sum of a scalar formal multilinear series over a
complete nontrivially normed field recover its coefficients, up to the factorial normalization. -/
theorem iteratedDeriv_ofScalarsSum_zero {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    (c : ℕ → 𝕜) (hc : 0 < (ofScalars 𝕜 c).radius) (n : ℕ) :
    iteratedDeriv n (ofScalarsSum (E := 𝕜) c) 0 = n.factorial * c n := by
  have h := ((ofScalars 𝕜 c).hasFPowerSeriesOnBall hc).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := 0) (by simpa using hc) n
  rw [ofScalarsSum, h, tsum_eq_single n fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

end FormalMultilinearSeries

