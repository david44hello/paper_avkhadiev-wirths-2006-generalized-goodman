/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Mathlib

/-!
# The area integral of `|k'|²` over a disc

For a power series `k(z) = ∑ c_n z^n` the integral of `|k'|²` over `|z| ≤ r` is `π ∑ n |c_n|² r^{2n}`.
Only the two parts that the area theorem needs are here: equality for polynomials, and one inequality
for functions that are holomorphic in the unit disc.
-/

@[expose] public section

namespace Goodman.PlaneDegree

open Complex Metric MeasureTheory Set
open ComplexConjugate

/-- The integral of `z^p conj(z)^q` over a disc is `0` for `p ≠ q`: a rotation changes its sign. -/
private lemma moment_ne {p q : ℕ} (hpq : p ≠ q) (r : ℝ) :
    ∫ z in closedBall (0 : ℂ) r, z ^ p * conj z ^ q = 0 := by
  have hd : ((p : ℝ) - q) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hpq)
  set t : ℝ := Real.pi / ((p : ℝ) - q) with ht
  set a : Circle := Circle.exp t with ha
  have hac : (a : ℂ) = exp (t * I) := Circle.coe_exp t
  have hsign : (a : ℂ) ^ p * conj (a : ℂ) ^ q = -1 := by
    rw [hac, ← exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, ← exp_pi_mul_I]
    congr 1
    simp only [map_mul, conj_ofReal, conj_I]
    have h1 : (t : ℂ) * ((p : ℂ) - q) = Real.pi := by
      rw [ht]
      have : ((p : ℂ) - q) ≠ 0 := by exact_mod_cast hd
      push_cast
      field_simp
    linear_combination I * h1
  have hpre : (rotation a) ⁻¹' closedBall (0 : ℂ) r = closedBall 0 r := by
    rw [LinearIsometryEquiv.preimage_closedBall, map_zero]
  have h1 := (rotation a).measurePreserving.setIntegral_preimage_emb
    (rotation a).toHomeomorph.measurableEmbedding (fun z : ℂ => z ^ p * conj z ^ q)
    (closedBall (0 : ℂ) r)
  rw [hpre] at h1
  have h2 : ∀ z : ℂ, (rotation a z) ^ p * conj (rotation a z) ^ q = -1 * (z ^ p * conj z ^ q) := by
    intro z
    rw [rotation_apply, map_mul, mul_pow, mul_pow, ← hsign]
    ring
  simp only [h2] at h1
  rw [integral_const_mul] at h1
  have h3 : (2 : ℂ) * ∫ z in closedBall (0 : ℂ) r, z ^ p * conj z ^ q = 0 := by
    linear_combination -h1
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

/-- The integral of `|z|^{2p}` over a disc. -/
private lemma moment_eq (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z in closedBall (0 : ℂ) r, ‖z‖ ^ (2 * p) = Real.pi * r ^ (2 * p + 2) / (p + 1) := by
  have h1 : ∀ z : ℂ, (closedBall (0 : ℂ) r).indicator (fun z => ‖z‖ ^ (2 * p)) z =
      (fun s : ℝ => (Iic r).indicator (fun s => s ^ (2 * p)) s) ‖z‖ := by
    intro z
    simp only [indicator, mem_closedBall_zero_iff, mem_Iic]
  rw [← integral_indicator measurableSet_closedBall, integral_congr_ae (ae_of_all _ h1),
    integral_fun_norm_addHaar volume (fun s : ℝ => (Iic r).indicator (fun s => s ^ (2 * p)) s)]
  have h2 : ∀ s : ℝ, s ^ (Module.finrank ℝ ℂ - 1) • (Iic r).indicator (fun s => s ^ (2 * p)) s =
      (Iic r).indicator (fun s => s ^ (2 * p + 1)) s := by
    intro s
    rw [Complex.finrank_real_complex]
    by_cases hs : s ∈ Iic r
    · rw [indicator_of_mem hs, indicator_of_mem hs, smul_eq_mul, pow_succ]
      ring
    · rw [indicator_of_notMem hs, indicator_of_notMem hs, smul_zero]
  simp only [h2]
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hr,
    integral_pow, Complex.finrank_real_complex]
  have h3 : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [h3]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  have h4 : (p : ℝ) + 1 ≠ 0 := by positivity
  have h5 : (2 * (p : ℝ) + 1 + 1) ≠ 0 := by positivity
  rw [zero_pow (by omega)]
  field_simp
  ring

/-- The integral of `z^p conj(z)^p` over a disc. -/
private lemma moment_self (p : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ∫ z in closedBall (0 : ℂ) r, z ^ p * conj z ^ p =
      ((Real.pi * r ^ (2 * p + 2) / (p + 1) : ℝ) : ℂ) := by
  rw [← moment_eq p hr, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  simp only
  rw [← mul_pow, mul_conj, normSq_eq_norm_sq, pow_mul]
  push_cast
  rfl

/-- The area integral for a polynomial. -/
theorem disc_integral_polynomial (N : ℕ) (a : ℕ → ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ∫ z in closedBall (0 : ℂ) r, ‖∑ n ∈ Finset.range N, (n : ℂ) * a n * z ^ (n - 1)‖ ^ 2 =
      Real.pi * ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n) := by
  have hint : ∀ n m : ℕ, IntegrableOn (fun z : ℂ => ((n : ℂ) * a n * z ^ (n - 1)) *
      conj ((m : ℂ) * a m * z ^ (m - 1))) (closedBall 0 r) := fun n m =>
    (by fun_prop : Continuous fun z : ℂ => ((n : ℂ) * a n * z ^ (n - 1)) *
      conj ((m : ℂ) * a m * z ^ (m - 1))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r)
  have hterm : ∀ n m : ℕ, ∫ z in closedBall (0 : ℂ) r, ((n : ℂ) * a n * z ^ (n - 1)) *
      conj ((m : ℂ) * a m * z ^ (m - 1)) =
      if m = n then ((Real.pi * ((n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n)) : ℝ) : ℂ) else 0 := by
    intro n m
    have h1 : ∀ z : ℂ, ((n : ℂ) * a n * z ^ (n - 1)) * conj ((m : ℂ) * a m * z ^ (m - 1)) =
        ((n : ℂ) * a n * ((m : ℂ) * conj (a m))) * (z ^ (n - 1) * conj z ^ (m - 1)) := by
      intro z
      simp only [map_mul, map_pow, map_natCast]
      ring
    simp only [h1]
    rw [integral_const_mul]
    split_ifs with hnm
    · subst hnm
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        simp
      · obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, moment_self p hr]
        have h2 : a (p + 1) * conj (a (p + 1)) = ((‖a (p + 1)‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_conj, normSq_eq_norm_sq]
        have h3 : ((p : ℂ) + 1) ≠ 0 := by exact_mod_cast p.succ_ne_zero
        push_cast at h2 ⊢
        rw [show 2 * (p + 1) = 2 * p + 2 by ring]
        field_simp
        linear_combination ((r : ℂ) ^ (2 * p + 2)) * h2
    · rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        simp
      rcases Nat.eq_zero_or_pos m with h0' | h0'
      · subst h0'
        simp
      rw [moment_ne (by omega) r, mul_zero]
  have hsq : ∀ z : ℂ, ((‖∑ n ∈ Finset.range N, (n : ℂ) * a n * z ^ (n - 1)‖ ^ 2 : ℝ) : ℂ) =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N, ((n : ℂ) * a n * z ^ (n - 1)) *
        conj ((m : ℂ) * a m * z ^ (m - 1)) := by
    intro z
    rw [← normSq_eq_norm_sq, ← mul_conj, map_sum, Finset.sum_mul_sum]
  have hC : ((∫ z in closedBall (0 : ℂ) r,
      ‖∑ n ∈ Finset.range N, (n : ℂ) * a n * z ^ (n - 1)‖ ^ 2 : ℝ) : ℂ) =
      ((Real.pi * ∑ n ∈ Finset.range N, (n : ℝ) * ‖a n‖ ^ 2 * r ^ (2 * n) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp only [hsq]
    rw [integral_finsetSum _ fun n _ => integrable_finsetSum _ fun m _ => hint n m]
    rw [Finset.mul_sum, ofReal_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [integral_finsetSum _ fun m _ => hint n m]
    simp only [hterm]
    rw [Finset.sum_ite_eq' (Finset.range N) n, if_pos hn]
  exact_mod_cast hC

/-- A power series that converges in the unit disc is the Taylor series of its sum. -/
theorem hasFPowerSeriesOnBall_of_hasSum (k : ℂ → ℂ) (c : ℕ → ℂ)
    (hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (k z)) :
    HasFPowerSeriesOnBall k (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have heb : Metric.eball (0 : ℂ) 1 = ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  refine ⟨?_, by norm_num, fun {y} hy => ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ => ?_
    have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    have hs := (hc (ρ : ℂ) (by simpa using hρ1)).summable
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    have h0 := hs.tendsto_atTop_zero.norm
    rw [norm_zero] at h0
    refine h0.congr fun n => ?_
    rw [norm_mul, norm_pow, FormalMultilinearSeries.ofScalars_norm]
    simp
  · have hy1 : y ∈ ball (0 : ℂ) 1 := by rwa [heb] at hy
    have h1 := hc y hy1
    rw [zero_add]
    refine h1.congr_fun fun n => ?_
    simp [FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]

/-- The sum of a power series that converges in the unit disc is holomorphic there. -/
theorem differentiableOn_of_hasSum (k : ℂ → ℂ) (c : ℕ → ℂ)
    (hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (k z)) :
    DifferentiableOn ℂ k (ball 0 1) := by
  have heb : Metric.eball (0 : ℂ) 1 = ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  rw [← heb]
  exact (hasFPowerSeriesOnBall_of_hasSum k c hc).differentiableOn

/-- The area integral of a holomorphic function is at least each partial sum. -/
theorem disc_integral_ge (k : ℂ → ℂ) (c : ℕ → ℂ)
    (hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (k z)) (r : ℝ) (hr : 0 ≤ r)
    (hr1 : r < 1) (N : ℕ) :
    Real.pi * ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n) ≤
      ∫ z in closedBall (0 : ℂ) r, ‖deriv k z‖ ^ 2 := by
  set S : ℕ → ℂ → ℂ := fun M z => ∑ n ∈ Finset.range M, c n * z ^ n with hS
  have heb : Metric.eball (0 : ℂ) 1 = ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  -- the partial sums converge locally uniformly
  have hp := hasFPowerSeriesOnBall_of_hasSum k c hc
  have hloc : TendstoLocallyUniformlyOn S k Filter.atTop (ball 0 1) := by
    have h1 := hp.tendstoLocallyUniformlyOn'
    rw [heb] at h1
    refine h1.congr fun M z _ => ?_
    simp [hS, FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm]
  have hSd : ∀ M, Differentiable ℂ (S M) := fun M => by
    simp only [hS]
    fun_prop
  have hder := hloc.deriv (Filter.Eventually.of_forall fun M => (hSd M).differentiableOn) isOpen_ball
  have hSder : ∀ M z, deriv (S M) z = ∑ n ∈ Finset.range M, (n : ℂ) * c n * z ^ (n - 1) := by
    intro M z
    simp only [hS]
    rw [deriv_fun_sum fun n _ => by fun_prop]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [deriv_const_mul _ (by fun_prop), deriv_pow_field]
    ring
  have hK : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hunif : TendstoUniformlyOn (deriv ∘ S) (deriv k) Filter.atTop (closedBall 0 r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hder _ hK
      (isCompact_closedBall 0 r)
  have hkd : DifferentiableOn ℂ k (ball 0 1) := by
    rw [← heb]
    exact hp.differentiableOn
  have hkc : ContinuousOn (deriv k) (closedBall 0 r) :=
    (hkd.deriv isOpen_ball).continuousOn.mono hK
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn hkc
  have hlim : Filter.Tendsto (fun M => ∫ z in closedBall (0 : ℂ) r, ‖deriv (S M) z‖ ^ 2) Filter.atTop
      (nhds (∫ z in closedBall (0 : ℂ) r, ‖deriv k z‖ ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (B + 1) ^ 2) ?_ ?_ ?_ ?_
    · refine Filter.Eventually.of_forall fun M => ?_
      have hcont : Continuous fun z => ‖deriv (S M) z‖ ^ 2 := by
        simp only [hSder]
        fun_prop
      exact hcont.aestronglyMeasurable
    · filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif 1 one_pos] with M hM
      refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun z hz => ?_)
      have h1 := hM z hz
      rw [dist_eq_norm] at h1
      have h2 : ‖deriv (S M) z‖ ≤ B + 1 := by
        have h3 := norm_sub_norm_le (deriv (S M) z) (deriv k z)
        rw [norm_sub_rev] at h3
        have h4 := hB z hz
        simp only [Function.comp_apply] at h1
        linarith
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) h2 2
    · exact integrableOn_const measure_closedBall_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun z hz => ?_)
      exact ((hunif.tendsto_at hz).norm).pow 2
  refine ge_of_tendsto hlim (Filter.eventually_atTop.2 ⟨N, fun M hM => ?_⟩)
  simp only [hSder]
  rw [disc_integral_polynomial M c r hr]
  refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hM) fun n _ _ => by positivity

end Goodman.PlaneDegree
