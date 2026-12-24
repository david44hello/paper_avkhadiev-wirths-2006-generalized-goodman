-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/OrthogonalPolynomials/GegenbauerClassical.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Goodman.External.PaperLib.Analysis.OrthogonalPolynomials.Jacobi
import Goodman.External.TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-! # Classical Gegenbauer (Ultraspherical) Polynomials -/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma succ_mul_choose {K : Type*} [Field K] [CharZero K] (a : K) (k : ℕ) :
    ((k : K) + 1) * Ring.choose a (k + 1) = a * Ring.choose (a - 1) k := by
  simpa [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right] using
    Ring.choose_smul_choose a (show 1 ≤ k + 1 by omega)

private lemma choose_add_sub_one_eq_gamma {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Ring.choose ((n : ℝ) + s - 1) n = Real.Gamma ((n : ℝ) + s) / ((n ! : ℝ) * Real.Gamma s) := by
  have h1 : (n ! : ℝ) * Ring.choose ((n : ℝ) + s - 1) n = (ascPochhammer ℝ n).eval s := by
    have h : (n ! : ℝ) * Ring.multichoose s n = (ascPochhammer ℕ n).smeval s := by
      simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer s n
    rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] at h
  have h2 := Real.Gamma_add_nat_div_Gamma_eq s
    (fun k hk ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]) (n := n)
  rw [add_comm s (n : ℝ), ← h1] at h2
  have hn : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  field_simp [hn, (Real.Gamma_pos_of_pos hs).ne'] at h2 ⊢; linarith

private lemma choose_add_sub_one_pos {s : ℝ} (hs : 0 < s) (n : ℕ) :
    0 < Ring.choose ((n : ℝ) + s - 1) n := by
  rw [choose_add_sub_one_eq_gamma hs]
  exact div_pos (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    (mul_pos (Nat.cast_pos.mpr n.factorial_pos) (Real.Gamma_pos_of_pos hs))

end Helpers

section Definition

/-- The classical Gegenbauer (ultraspherical) polynomial $C_n^\lambda(X) \in K[X]$ over a
characteristic-zero field `K`, defined via the canonical three-term recurrence. -/
noncomputable def gegenbauerPoly (K : Type*) [Field K] [CharZero K] (lam : K) : ℕ → K[X]
  | 0 => 1
  | 1 => C (2 * lam) * X
  | n + 2 =>
      C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerPoly K lam (n + 1) -
      C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n

variable (K : Type*) [Field K] [CharZero K]

@[simp, grind =]
theorem gegenbauerPoly_zero (lam : K) : gegenbauerPoly K lam 0 = 1 := by rfl

@[simp, grind =]
theorem gegenbauerPoly_one (lam : K) : gegenbauerPoly K lam 1 = C (2 * lam) * X := by rfl

/-- Three-term recurrence defining `gegenbauerPoly K lam (n + 2)`. -/
theorem gegenbauerPoly_add_two (lam : K) (n : ℕ) :
    gegenbauerPoly K lam (n + 2) =
      C (2 * ((n : K) + 1 + lam) / ((n : K) + 2)) * X * gegenbauerPoly K lam (n + 1) -
      C (((n : K) + 2 * lam) / ((n : K) + 2)) * gegenbauerPoly K lam n := by rfl

/-- Symmetric three-term recurrence
`(n + 2) • C_{n + 2}^λ = 2(n + 1 + λ) X C_{n + 1}^λ - (n + 2λ) C_n^λ`. -/
theorem gegenbauerPoly_recurrence (lam : K) (n : ℕ) :
    ((n : K) + 2) • gegenbauerPoly K lam (n + 2) =
      C (2 * ((n : K) + 1 + lam)) * X * gegenbauerPoly K lam (n + 1) -
      C ((n : K) + 2 * lam) * gegenbauerPoly K lam n := by
  have hn2 : ((n : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  rw [gegenbauerPoly_add_two, smul_eq_C_mul, mul_sub]
  congr 1
  · rw [← mul_assoc, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn2]
  · rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hn2]

/-- Pointwise evaluation form of the three-term recurrence for `gegenbauerPoly`. -/
theorem eval_gegenbauerPoly_recurrence (lam : K) (n : ℕ) (t : K) :
    2 * ((n : K) + 1 + lam) * t * (gegenbauerPoly K lam (n + 1)).eval t =
      ((n : K) + 2) * (gegenbauerPoly K lam (n + 2)).eval t +
      ((n : K) + 2 * lam) * (gegenbauerPoly K lam n).eval t := by
  have h := congrArg (eval t) (gegenbauerPoly_recurrence K lam n)
  simp only [eval_smul, smul_eq_mul, eval_sub, eval_mul, eval_C, eval_X] at h
  linear_combination -h

/-- Value at `1`: `C_n^λ(1) = Ring.choose (n + 2 * lam - 1) n`. -/
@[simp, grind =]
theorem eval_one_gegenbauerPoly (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).eval 1 = Ring.choose ((n : K) + 2 * lam - 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 => simp
    | k + 2 =>
      have hn2 : ((k : K) + 2) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec := eval_gegenbauerPoly_recurrence K lam k 1
      rw [ih (k + 1) (by omega), ih k (by omega), mul_one,
        show ((k + 1 : ℕ) : K) + 2 * lam - 1 = (k : K) + 2 * lam by push_cast; ring] at hrec
      have hch1 := succ_mul_choose ((k : K) + 2 * lam + 1) (k + 1)
      have hch2 := succ_mul_choose ((k : K) + 2 * lam) k
      rw [show (k : K) + 2 * lam + 1 - 1 = (k : K) + 2 * lam by ring,
        show ((k + 1 : ℕ) : K) + 1 = (k : K) + 2 by push_cast; ring] at hch1
      rw [show ((k + 2 : ℕ) : K) + 2 * lam - 1 = (k : K) + 2 * lam + 1 by push_cast; ring]
      apply mul_left_cancel₀ hn2
      linear_combination -hrec + hch2 - hch1

/-- Degree bound `degree (gegenbauerPoly K lam n) ≤ n`. -/
theorem degree_gegenbauerPoly_le (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam n).degree ≤ (n : WithBot ℕ) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | 1 =>
      rw [gegenbauerPoly_one]
      exact (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))
    | k + 2 =>
      rw [gegenbauerPoly_add_two]
      refine (degree_sub_le _ _).trans (max_le ?_ ?_)
      · have h1 : (C (2 * ((k : K) + 1 + lam) / ((k : K) + 2)) * X).degree ≤ (1 : WithBot ℕ) :=
          (degree_mul_le _ _).trans ((add_le_add degree_C_le degree_X_le).trans (by simp))
        refine (degree_mul_le _ _).trans ((add_le_add h1 (ih (k + 1) (by omega))).trans ?_)
        exact_mod_cast (by omega : 1 + (k + 1) ≤ k + 2)
      · refine (degree_mul_le _ _).trans ((add_le_add degree_C_le (ih k (by omega))).trans ?_)
        rw [zero_add]; exact WithBot.coe_le_coe.mpr (show k ≤ k + 2 by omega)

/-- Natural degree bound `natDegree (gegenbauerPoly K lam n) ≤ n`. -/
theorem natDegree_gegenbauerPoly_le (lam : K) (n : ℕ) : (gegenbauerPoly K lam n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_gegenbauerPoly_le K lam n)

end Definition

section DerivativeAndODE

variable {K : Type*} [Field K] [CharZero K]

private lemma gegenbauer_core_of_shift (lam : K) (k : ℕ)
    (hA1 : C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1) =
      C lam * (gegenbauerPoly K (lam + 1) (k + 1) -
        if k + 1 < 2 then 0 else gegenbauerPoly K (lam + 1) (k + 1 - 2)))
    (hB0 : C ((k : K) + 2 * lam) * gegenbauerPoly K lam k =
      C (2 * lam) * (gegenbauerPoly K (lam + 1) k -
        if k = 0 then 0 else X * gegenbauerPoly K (lam + 1) (k - 1))) :
    C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) =
      C (2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) - gegenbauerPoly K (lam + 1) k) := by
  have hrec := gegenbauerPoly_recurrence K lam k
  rw [smul_eq_C_mul] at hrec
  have hstep : C (2 * ((k : K) + 1 + lam)) * X * gegenbauerPoly K lam (k + 1) =
      C 2 * X * (C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1)) := by
    simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
  rw [hrec, hstep, hA1, hB0]
  rcases k with _ | k'
  · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
      gegenbauerPoly_zero, map_mul, map_ofNat]; ring
  · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
      show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
      show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring

private lemma gegenbauer_shift_identities (lam : K) (n : ℕ) :
    (C ((n : K) + lam) * gegenbauerPoly K lam n =
      C lam * (gegenbauerPoly K (lam + 1) n -
        if n < 2 then 0 else gegenbauerPoly K (lam + 1) (n - 2))) ∧
    (C ((n : K) + 2 * lam) * gegenbauerPoly K lam n =
      C (2 * lam) * (gegenbauerPoly K (lam + 1) n -
        if n = 0 then 0 else X * gegenbauerPoly K (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, gegenbauerPoly_one,
          gegenbauerPoly_zero, mul_one, map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec1 := gegenbauerPoly_recurrence K (lam + 1) k
      rw [smul_eq_C_mul] at hrec1
      have hcore := gegenbauer_core_of_shift lam k (ih (k + 1) (by omega)).1 (ih k (by omega)).2
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : K) + lam = (k : K) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            gegenbauerPoly K (lam + 1) k) =
            C (2 * ((k : K) + 2 + lam)) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (C (k : K) + 2 + C lam) * hcore - C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : K) + 2 * lam = (k : K) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            X * gegenbauerPoly K (lam + 1) (k + 1)) =
            C ((k : K) + 2 + 2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination C ((k : K) + 2 + 2 * lam) * hcore - C (2 * lam) * hdiff

private lemma gegenbauer_core_shift (lam : K) (k : ℕ) :
    C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) =
      C (2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) - gegenbauerPoly K (lam + 1) k) :=
  gegenbauer_core_of_shift lam k (gegenbauer_shift_identities lam (k + 1)).1
    (gegenbauer_shift_identities lam k).2

/-- Derivative shift identity `(C_{n + 1}^λ)' = 2λ C_n^{λ + 1}` in `K[X]`. -/
theorem derivative_gegenbauerPoly (lam : K) (n : ℕ) :
    (gegenbauerPoly K lam (n + 1)).derivative = C (2 * lam) * gegenbauerPoly K (lam + 1) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => simp
    | k + 1 =>
      have hn2 : (C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec := congrArg Polynomial.derivative (gegenbauerPoly_recurrence K lam k)
      rw [smul_eq_C_mul, derivative_C_mul, derivative_sub, derivative_mul, derivative_C_mul,
        derivative_X, mul_one, derivative_C_mul] at hrec
      have hA2 : C (2 * ((k : K) + 1 + lam)) * gegenbauerPoly K lam (k + 1) =
          C (2 * lam) * (gegenbauerPoly K (lam + 1) (k + 1) -
            if k + 1 < 2 then 0 else gegenbauerPoly K (lam + 1) (k + 1 - 2)) := by
        have hA := (gegenbauer_shift_identities lam (k + 1)).1
        rw [show C (2 * ((k : K) + 1 + lam)) * gegenbauerPoly K lam (k + 1) =
          C 2 * (C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1)) by
          simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring,
          hA, ← mul_assoc, ← map_mul]
      apply mul_left_cancel₀ hn2
      rw [hrec, hA2, ih k (by omega)]
      rcases k with _ | k'
      · simp only [show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero, gegenbauerPoly_one,
          gegenbauerPoly_zero, derivative_one, mul_zero, Nat.cast_zero, zero_add,
          map_mul, map_add, map_ofNat, map_one]; ring
      · have hrec1 := gegenbauerPoly_recurrence K (lam + 1) k'
        rw [smul_eq_C_mul] at hrec1
        rw [ih k' (by omega)]
        simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
          show k' + 1 + 1 - 2 = k' by omega, Nat.cast_add, Nat.cast_one, map_mul, map_add,
          map_ofNat, map_one] at hrec1 ⊢
        linear_combination -(2 * C lam) * hrec1

end DerivativeAndODE

/-- **Gegenbauer second-order differential equation** over any characteristic-zero field `K`:
`(1 - X^2) P'' - (2λ + 1) X P' + n(n + 2λ) P = 0`. -/
theorem gegenbauerPoly_ode (K : Type*) [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (1 - X ^ 2) * (gegenbauerPoly K lam n).derivative.derivative -
      C (2 * lam + 1) * X * (gegenbauerPoly K lam n).derivative +
      C ((n : K) * ((n : K) + 2 * lam)) * gegenbauerPoly K lam n = 0 := by
  rcases n with _ | m
  · simp
  · have h1 : (gegenbauerPoly K lam (m + 1)).derivative =
        X * (gegenbauerPoly K lam m).derivative +
          C ((m : K) + 2 * lam) * gegenbauerPoly K lam m := by
      rw [derivative_gegenbauerPoly, (gegenbauer_shift_identities lam m).2]
      rcases m with _ | m'
      · simp
      · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, derivative_gegenbauerPoly]
        ring
    have h2 : X * (gegenbauerPoly K lam (m + 1)).derivative -
        (gegenbauerPoly K lam m).derivative =
        C ((m : K) + 1) * gegenbauerPoly K lam (m + 1) := by
      rcases m with _ | m'
      · simp; ring
      · rw [derivative_gegenbauerPoly, derivative_gegenbauerPoly,
          show ((m' + 1 : ℕ) : K) + 1 = (m' : K) + 2 by push_cast; ring,
          gegenbauer_core_shift lam m']; ring
    have hfirst : (1 - X ^ 2) * (gegenbauerPoly K lam (m + 1)).derivative =
        -C ((m : K) + 1) * X * gegenbauerPoly K lam (m + 1) +
          C ((m : K) + 2 * lam) * gegenbauerPoly K lam m := by linear_combination h1 - X * h2
    have hdiff := congrArg Polynomial.derivative hfirst
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, zero_sub,
      derivative_add, derivative_mul, derivative_mul, derivative_neg, derivative_C, neg_zero,
      zero_mul, derivative_X, mul_one, zero_add, derivative_C_mul,
      show (2 : ℕ) - 1 = 1 by rfl, pow_one] at hdiff
    simp only [Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat,
      map_one] at hdiff h2 ⊢
    linear_combination hdiff - (C (m : K) + 2 * C lam) * h2

section JacobiAndOrthogonality

open MeasureTheory

/-- Bridge to classical Jacobi polynomials for real `0 < lam`:
`C_n^λ = (C(n + 2λ - 1, n) / C(n + λ - 1/2, n)) * P_n^{(λ - 1/2, λ - 1/2)}`. -/
theorem gegenbauerPoly_eq_C_mul_jacobiPoly {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    gegenbauerPoly ℝ lam n =
      C (Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n) *
        jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n := by
  have hreg : ∀ k < n, (k : ℝ) + (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 ≠ 0 := fun k _ ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) n]
  have hode : (1 - X ^ 2) * (gegenbauerPoly ℝ lam n).derivative.derivative +
      (C ((lam - 1 / 2) - (lam - 1 / 2)) - C ((lam - 1 / 2) + (lam - 1 / 2) + 2) * X) *
        (gegenbauerPoly ℝ lam n).derivative +
      C ((n : ℝ) * ((n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1)) *
        gegenbauerPoly ℝ lam n = 0 := by
    have hg := gegenbauerPoly_ode ℝ lam n
    rw [sub_self, map_zero, zero_sub,
      show (lam - 1 / 2 : ℝ) + (lam - 1 / 2) + 2 = 2 * lam + 1 by ring,
      show (n : ℝ) + (lam - 1 / 2) + (lam - 1 / 2) + 1 = (n : ℝ) + 2 * lam by ring]
    linear_combination hg
  have huniq := eq_C_mul_jacobiPoly_of_ode (K := ℝ) (lam - 1 / 2) (lam - 1 / 2) n hreg
    (natDegree_gegenbauerPoly_le ℝ lam n) hode
  have hev := congrArg (eval (1 : ℝ)) huniq
  simp only [eval_mul, eval_C, eval_one_gegenbauerPoly, eval_one_jacobiPoly] at hev
  rw [show lam - 1 / 2 + (n : ℝ) = (n : ℝ) + lam - 1 / 2 by ring] at hev
  have hcho_pos : 0 < Ring.choose ((n : ℝ) + lam - 1 / 2) n := by
    rw [show (n : ℝ) + lam - 1 / 2 = (n : ℝ) + (lam + 1 / 2) - 1 by ring]
    exact choose_add_sub_one_pos (by linarith) n
  rwa [show (gegenbauerPoly ℝ lam n).coeff n /
        (jacobiPoly ℝ (lam - 1 / 2) (lam - 1 / 2) n).coeff n =
      Ring.choose ((n : ℝ) + 2 * lam - 1) n / Ring.choose ((n : ℝ) + lam - 1 / 2) n from
    (eq_div_iff hcho_pos.ne').mpr hev.symm] at huniq

end JacobiAndOrthogonality

end Polynomial
