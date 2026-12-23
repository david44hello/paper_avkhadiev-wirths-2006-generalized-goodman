-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/OrthogonalPolynomials/Jacobi.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
import Goodman.External.TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-! # Classical Jacobi Polynomials -/

public section

noncomputable section

open Finset
open scoped Nat

namespace Polynomial

section Helpers

private lemma ring_choose_mul_choose_add {K : Type*} [Field K] [CharZero K]
    (a : K) {j m : ℕ} (hjm : j ≤ m) :
    (m.choose j : K) * Ring.choose a m = Ring.choose a j * Ring.choose (a - j) (m - j) := by
  simpa [nsmul_eq_mul] using Ring.choose_smul_choose a hjm

private lemma factorial_mul_choose_eq_ascPochhammer {K : Type*} [Field K] [CharZero K]
    (r : K) (n : ℕ) :
    (n ! : K) * Ring.choose (r + n - 1) n = (ascPochhammer K n).eval r := by
  have h1 : (n ! : K) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma c_inv_two_mul_two {K : Type*} [Field K] [CharZero K] :
    (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := by
  rw [← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]

private lemma degree_half_linear_pow_le {K : Type*} [Field K] (c : K) (j : ℕ) :
    ((C (2 : K)⁻¹ * (X - C c)) ^ j).degree ≤ (j : WithBot ℕ) := by
  have h1 : (C (2 : K)⁻¹ * (X - C c)).degree ≤ 1 :=
    (degree_mul_le _ _).trans ((add_le_add degree_C_le (degree_X_sub_C_le c)).trans (by simp))
  simpa using (degree_pow_le _ j).trans (nsmul_le_nsmul_right h1 j)

end Helpers

section Definition

variable (K : Type*) [Field K] [CharZero K]

/-- The classical Jacobi polynomial $P_n^{(\alpha,\beta)}(X) \in K[X]$ over a characteristic-zero
field `K`. -/
noncomputable def jacobiPoly (α β : K) (n : ℕ) : K[X] :=
  ∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
    (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k

/-- Definitional expansion of `Polynomial.jacobiPoly`. -/
theorem jacobiPoly_def (α β : K) (n : ℕ) :
    jacobiPoly K α β n = ∑ k ∈ range (n + 1),
      C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
        (C (2 : K)⁻¹ * (X - 1)) ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k :=
  (rfl)

@[simp]
theorem jacobiPoly_zero (α β : K) : jacobiPoly K α β 0 = 1 := by simp [jacobiPoly_def]

/-- Reflection symmetry `P_n^{(α, β)}(-X) = (-1)^n P_n^{(β, α)}(X)`. -/
theorem jacobiPoly_comp_neg_X (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).comp (-X) = C ((-1 : K) ^ n) * jacobiPoly K β α n := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  have hA : A.comp (-X) = -B := by
    simp only [A, B, mul_comp, C_comp, sub_comp, X_comp, one_comp]; ring
  have hB : B.comp (-X) = -A := by
    simp only [A, B, mul_comp, C_comp, add_comp, X_comp, one_comp]; ring
  change (∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
      A ^ (n - k) * B ^ k).comp (-X) = C ((-1 : K) ^ n) * ∑ k ∈ range (n + 1),
      C (Ring.choose (β + n) k * Ring.choose (α + n) (n - k)) * A ^ (n - k) * B ^ k
  simp only [sum_comp, mul_comp, C_comp, pow_comp, hA, hB, mul_sum]
  rw [← sum_range_reflect _ (n + 1)]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, neg_pow B, neg_pow A]
  have hpow : (-1 : K[X]) ^ k * (-1 : K[X]) ^ (n - k) = C ((-1 : K) ^ n) := by
    rw [← pow_add, Nat.add_sub_of_le hkn, map_pow, map_neg, map_one]
  rw [mul_comm (Ring.choose (α + n) (n - k))]
  linear_combination (C (Ring.choose (β + n) k * Ring.choose (α + n) (n - k)) *
    A ^ (n - k) * B ^ k) * hpow

/-- Pointwise reflection symmetry `P_n^{(α, β)}(-x) = (-1)^n P_n^{(β, α)}(x)`. -/
theorem jacobiPoly_eval_neg (α β : K) (n : ℕ) (x : K) :
    (jacobiPoly K α β n).eval (-x) = (-1 : K) ^ n * (jacobiPoly K β α n).eval x := by
  simpa [eval_comp] using congrArg (eval x) (jacobiPoly_comp_neg_X K α β n)

/-- Expansion of `jacobiPoly` in powers of `(X - 1) / 2` via Chu–Vandermonde. -/
theorem jacobiPoly_eq_sum_sub_one (α β : K) (n : ℕ) :
    jacobiPoly K α β n = ∑ j ∈ range (n + 1),
      C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  have hB : C (2 : K)⁻¹ * (X + 1) = 1 + A := by
    calc C (2 : K)⁻¹ * (X + 1) = C (2 : K)⁻¹ * C 2 + A := by simp only [A, map_ofNat]; ring
      _ = 1 + A := by rw [c_inv_two_mul_two]
  rw [jacobiPoly_def]
  change (∑ k ∈ range (n + 1), C (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) *
      A ^ (n - k) * (C (2 : K)⁻¹ * (X + 1)) ^ k) = _
  simp_rw [hB, add_pow, one_pow, one_mul, mul_sum]
  rw [← sum_range_reflect _ (n + 1)]
  have href : ∀ r ∈ range (n + 1),
      ∑ m ∈ range (n + 1 - 1 - r + 1),
        C (Ring.choose (α + n) (n + 1 - 1 - r) * Ring.choose (β + n) (n - (n + 1 - 1 - r))) *
          A ^ (n - (n + 1 - 1 - r)) *
          (A ^ (n + 1 - 1 - r - m) * (((n + 1 - 1 - r).choose m : ℕ) : K[X])) =
      ∑ j ∈ Ico r (n + 1),
        C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (j - r) : K)) *
          A ^ j := by
    intro r hr
    have hrn : r ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hr)
    rw [show n + 1 - 1 - r = n - r by omega, show n - (n - r) = r by omega, sum_Ico_eq_sum_range,
      show n + 1 - r = n - r + 1 by omega, ← sum_range_reflect _ (n - r + 1)]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmr : m ≤ n - r := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [show n - r + 1 - 1 - m = n - r - m by omega, Nat.choose_symm hmr,
      show n - r - (n - r - m) = m by omega, Nat.add_sub_cancel_left, ← C_eq_natCast]
    calc C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r) * A ^ r *
          (A ^ m * C ((n - r).choose m : K))
        = (C (Ring.choose (α + n) (n - r) * Ring.choose (β + n) r) *
            C ((n - r).choose m : K)) * (A ^ r * A ^ m) := by ring
      _ = _ := by rw [← map_mul, ← pow_add]
  rw [sum_congr rfl href, range_eq_Ico, sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hinner : ∀ r ∈ range (j + 1),
      Ring.choose (α + n) (n - r) * Ring.choose (β + n) r * ((n - r).choose (j - r) : K) =
        Ring.choose (α + n) (n - j) * (Ring.choose (β + n) r * Ring.choose (α + j) (j - r)) := by
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hsym : (n - r).choose (j - r) = (n - r).choose (n - j) := by
      rw [← Nat.choose_symm (by omega : j - r ≤ n - r)]; congr 1; omega
    have hsm := ring_choose_mul_choose_add (α + n) (show n - j ≤ n - r by omega)
    rw [show (α + n : K) - ((n - j : ℕ) : K) = α + j by rw [Nat.cast_sub hjn]; ring,
      show (n - r) - (n - j) = j - r by omega] at hsm
    rw [hsym]; linear_combination Ring.choose (β + n) r * hsm
  simp_rw [← sum_mul, ← map_sum]
  rw [sum_congr rfl hinner, ← mul_sum, ← Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ Ring.choose (β + n) a * Ring.choose (α + j) b),
    ← Ring.add_choose_eq j (Commute.all (β + n) (α + j))]
  congr 2; ring_nf

@[simp]
theorem eval_one_jacobiPoly (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).eval 1 = Ring.choose (α + n) n := by
  rw [jacobiPoly_eq_sum_sub_one, eval_finsetSum, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj0; simp [zero_pow hj0]
  · simp

@[simp]
theorem eval_neg_one_jacobiPoly (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).eval (-1) = (-1 : K) ^ n * Ring.choose (β + n) n := by
  simpa using jacobiPoly_eval_neg K α β n 1

/-- Degree bound `degree (jacobiPoly K α β n) ≤ n`. -/
theorem degree_jacobiPoly_le (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).degree ≤ (n : WithBot ℕ) := by
  rw [jacobiPoly_eq_sum_sub_one]
  refine (degree_sum_le _ _).trans (Finset.sup_le fun j hj ↦ ?_)
  refine (degree_mul_le_of_le degree_C_le (degree_half_linear_pow_le (1 : K) j)).trans ?_
  simpa using WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (mem_range.mp hj))

/-- Natural degree bound `natDegree (jacobiPoly K α β n) ≤ n`. -/
theorem natDegree_jacobiPoly_le (α β : K) (n : ℕ) : (jacobiPoly K α β n).natDegree ≤ n :=
  natDegree_le_of_degree_le (degree_jacobiPoly_le K α β n)

/-- Coefficient of `X^n` in `jacobiPoly K α β n` via Chu–Vandermonde. -/
theorem coeff_jacobiPoly_self (α β : K) (n : ℕ) :
    (jacobiPoly K α β n).coeff n = Ring.choose (α + β + 2 * n) n / 2 ^ n := by
  rw [jacobiPoly_eq_sum_sub_one, finsetSum_coeff, sum_range_succ]
  have hlt : ∑ j ∈ range n,
      (C (Ring.choose (α + n) (n - j) * Ring.choose (n + α + β + j) j) *
        (C (2 : K)⁻¹ * (X - 1)) ^ j).coeff n = 0 := by
    refine sum_eq_zero fun j hj ↦ coeff_eq_zero_of_degree_lt ?_
    refine lt_of_le_of_lt (degree_mul_le_of_le degree_C_le
      (degree_half_linear_pow_le (1 : K) j)) ?_
    simpa using WithBot.coe_lt_coe.mpr (mem_range.mp hj)
  have hndeg : ((X - C (1 : K)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have hlead : ((X - (1 : K[X])) ^ n).coeff n = 1 := by
    rw [← map_one C]; nth_rw 2 [← hndeg]; exact ((monic_X_sub_C (1 : K)).pow n).coeff_natDegree
  rw [hlt, zero_add, Nat.sub_self, Ring.choose_zero_right, one_mul, coeff_C_mul, mul_pow,
    ← map_pow, coeff_C_mul, hlead, mul_one, inv_pow, div_eq_mul_inv]
  congr 2; ring

end Definition

section DifferentialEquation

private lemma deriv_half_linear_pow {K : Type*} [Field K] (c : K) (m : ℕ) :
    ((C (2 : K)⁻¹ * (X + C c)) ^ m).derivative =
      C ((m : K) * 2⁻¹) * (C (2 : K)⁻¹ * (X + C c)) ^ (m - 1) := by
  have h1 : (C (2 : K)⁻¹ * (X + C c)).derivative = C (2 : K)⁻¹ := by simp
  rw [derivative_pow, h1, mul_right_comm, ← map_mul]

private lemma mul_deriv_half_linear_pow {K : Type*} [Field K] (c : K) (m : ℕ) :
    let L : K[X] := C (2 : K)⁻¹ * (X + C c)
    L * (L ^ m).derivative = C ((m : K) * 2⁻¹) * L ^ m := by
  intro L; dsimp only [L]; rw [deriv_half_linear_pow]
  cases m with
  | zero => simp
  | succ r => rw [Nat.add_sub_cancel, pow_succ]; ring

private lemma mul_deriv_deriv_half_linear_pow {K : Type*} [Field K] [CharZero K] (c : K) (m : ℕ) :
    let L : K[X] := C (2 : K)⁻¹ * (X + C c)
    L * (L ^ m).derivative.derivative = C ((m : K) * ((m : K) - 1) * 4⁻¹) * L ^ (m - 1) := by
  intro L; dsimp only [L]
  rcases m with _ | _ | r
  · simp
  · rw [deriv_half_linear_pow]; simp
  · rw [deriv_half_linear_pow, show r + 1 + 1 - 1 = r + 1 by omega, derivative_C_mul,
      deriv_half_linear_pow, Nat.add_sub_cancel, Nat.cast_succ, Nat.cast_succ]
    have hcoeff : C (((r : K) + 1 + 1) * 2⁻¹) * C (((r : K) + 1) * 2⁻¹) =
        C (((r : K) + 1 + 1) * ((r : K) + 1 + 1 - 1) * 4⁻¹) := by
      rw [← map_mul]; congr 1
      have h24 : (2 : K)⁻¹ * 2⁻¹ = 4⁻¹ := by norm_num
      linear_combination ((r : K) + 1 + 1) * ((r : K) + 1) * h24
    calc (C (2 : K)⁻¹ * (X + C c)) *
          (C (((r : K) + 1 + 1) * 2⁻¹) *
            (C (((r : K) + 1) * 2⁻¹) * (C (2 : K)⁻¹ * (X + C c)) ^ r))
        = (C (((r : K) + 1 + 1) * 2⁻¹) * C (((r : K) + 1) * 2⁻¹)) *
            ((C (2 : K)⁻¹ * (X + C c)) * (C (2 : K)⁻¹ * (X + C c)) ^ r) := by ring
      _ = C (((r : K) + 1 + 1) * ((r : K) + 1 + 1 - 1) * 4⁻¹) *
            (C (2 : K)⁻¹ * (X + C c)) ^ (r + 1) := by rw [hcoeff, ← pow_succ']

private lemma jacobi_ode_monomial_term {K : Type*} [Field K] [CharZero K]
    (α β : K) (n k : ℕ) (hk : k ≤ n) :
    let A : K[X] := C (2 : K)⁻¹ * (X - 1)
    let B : K[X] := C (2 : K)⁻¹ * (X + 1)
    (1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k) =
      C ((n - k : K) * ((n - k : K) + α)) *
          (A ^ (n - k) * B ^ k - if k < n then A ^ (n - k - 1) * B ^ (k + 1) else 0) +
        C ((k : K) * ((k : K) + β)) *
          (A ^ (n - k) * B ^ k - if 0 < k then A ^ (n - k + 1) * B ^ (k - 1) else 0) := by
  intro A B
  have hA_eq : A = C (2 : K)⁻¹ * (X + C (-1)) := by simp [A, sub_eq_add_neg]
  have hB_eq : B = C (2 : K)⁻¹ * (X + C 1) := by simp [B]
  have h2 : (C (2 : K)⁻¹ * C 2 : K[X]) = 1 := c_inv_two_mul_two
  have hc2 : (C (2 : K) : K[X]) = 2 := C_ofNat 2
  have h4i : (4 : K) * 4⁻¹ = 1 := by norm_num
  have h2i : (2 : K) * 2⁻¹ = 1 := by norm_num
  have h1X2 : (1 - X ^ 2 : K[X]) = -C 4 * A * B := by
    have h4 : (C (4 : K) * C (2 : K)⁻¹ * C (2 : K)⁻¹ : K[X]) = 1 := by
      rw [← map_mul, ← map_mul, show (4 : K) * 2⁻¹ * 2⁻¹ = 1 by norm_num, map_one]
    have hAB : C 4 * A * B = X ^ 2 - 1 := by
      have hAB' : C 4 * A * B = (C 4 * C (2 : K)⁻¹ * C (2 : K)⁻¹) * (X ^ 2 - 1) := by
        simp only [A, B]; ring
      rw [hAB', h4, one_mul]
    calc (1 - X ^ 2 : K[X]) = -(X ^ 2 - 1) := by ring
      _ = -(C 4 * A * B) := by rw [hAB]
      _ = -C 4 * A * B := by ring
  have hlin : C (β - α) - C (α + β + 2) * X = -C (2 * (β + 1)) * A - C (2 * (α + 1)) * B := by
    have hA2 : C 2 * A = X - 1 := by
      rw [show C (2 : K) * A = (C (2 : K)⁻¹ * C 2) * (X - 1) by simp only [A]; ring, h2, one_mul]
    have hB2 : C 2 * B = X + 1 := by
      rw [show C (2 : K) * B = (C (2 : K)⁻¹ * C 2) * (X + 1) by simp only [B]; ring, h2, one_mul]
    calc C (β - α) - C (α + β + 2) * X
        = -(C β + 1) * (X - 1) - (C α + 1) * (X + 1) := by simp only [map_sub, map_add, hc2]; ring
      _ = -(C β + 1) * (C 2 * A) - (C α + 1) * (C 2 * B) := by rw [← hA2, ← hB2]
      _ = _ := by simp only [map_mul, map_add, map_one]; ring
  set p := n - k
  have hp_cast : (p : K) = (n : K) - k := Nat.cast_sub hk
  have hpA1 := hA_eq ▸ mul_deriv_half_linear_pow (-1 : K) p
  have hqB1 := hB_eq ▸ mul_deriv_half_linear_pow (1 : K) k
  have hpA2 := hA_eq ▸ mul_deriv_deriv_half_linear_pow (-1 : K) p
  have hqB2 := hB_eq ▸ mul_deriv_deriv_half_linear_pow (1 : K) k
  have hpA_d : (A ^ p).derivative = C ((p : K) * 2⁻¹) * A ^ (p - 1) :=
    hA_eq ▸ deriv_half_linear_pow (-1 : K) p
  have hqB_d : (B ^ k).derivative = C ((k : K) * 2⁻¹) * B ^ (k - 1) :=
    hB_eq ▸ deriv_half_linear_pow (1 : K) k
  have hT1 : (-C 4 * (A * (A ^ p).derivative.derivative) -
      C (2 * (α + 1)) * (A ^ p).derivative) * (B * B ^ k) =
      -C ((p : K) * ((p : K) + α)) * (A ^ (p - 1) * B ^ (k + 1)) := by
    rw [hpA2, hpA_d, ← pow_succ' B k]
    have hc : -((4 : K) * ((p : K) * ((p : K) - 1) * 4⁻¹)) - 2 * (α + 1) * ((p : K) * 2⁻¹) =
        -((p : K) * ((p : K) + α)) := by
      linear_combination -(p : K) * ((p : K) - 1) * h4i - (α + 1) * (p : K) * h2i
    calc (-C 4 * (C ((p : K) * ((p : K) - 1) * 4⁻¹) * A ^ (p - 1)) -
          C (2 * (α + 1)) * (C ((p : K) * 2⁻¹) * A ^ (p - 1))) * B ^ (k + 1)
        = C (-((4 : K) * ((p : K) * ((p : K) - 1) * 4⁻¹)) - 2 * (α + 1) * ((p : K) * 2⁻¹)) *
            (A ^ (p - 1) * B ^ (k + 1)) := by
            simp only [map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_neg]
  have hT2 : (-C 4 * (B * (B ^ k).derivative.derivative) -
      C (2 * (β + 1)) * (B ^ k).derivative) * (A * A ^ p) =
      -C ((k : K) * ((k : K) + β)) * (A ^ (p + 1) * B ^ (k - 1)) := by
    rw [hqB2, hqB_d, ← pow_succ' A p]
    have hc : -((4 : K) * ((k : K) * ((k : K) - 1) * 4⁻¹)) - 2 * (β + 1) * ((k : K) * 2⁻¹) =
        -((k : K) * ((k : K) + β)) := by
      linear_combination -(k : K) * ((k : K) - 1) * h4i - (β + 1) * (k : K) * h2i
    calc (-C 4 * (C ((k : K) * ((k : K) - 1) * 4⁻¹) * B ^ (k - 1)) -
          C (2 * (β + 1)) * (C ((k : K) * 2⁻¹) * B ^ (k - 1))) * A ^ (p + 1)
        = C (-((4 : K) * ((k : K) * ((k : K) - 1) * 4⁻¹)) - 2 * (β + 1) * ((k : K) * 2⁻¹)) *
            (A ^ (p + 1) * B ^ (k - 1)) := by
            simp only [map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_neg]
  have hT3 : -C 4 * 2 * (A * (A ^ p).derivative) * (B * (B ^ k).derivative) -
      C (2 * (β + 1)) * (A * (A ^ p).derivative) * B ^ k -
      C (2 * (α + 1)) * A ^ p * (B * (B ^ k).derivative) +
      C ((n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k) =
      (C ((p : K) * ((p : K) + α)) + C ((k : K) * ((k : K) + β))) * (A ^ p * B ^ k) := by
    rw [hpA1, hqB1]
    have hc : -(4 : K) * 2 * ((p : K) * 2⁻¹) * ((k : K) * 2⁻¹) -
        2 * (β + 1) * ((p : K) * 2⁻¹) - 2 * (α + 1) * ((k : K) * 2⁻¹) +
        (n : K) * ((n : K) + α + β + 1) =
          (p : K) * ((p : K) + α) + (k : K) * ((k : K) + β) := by
      have hp' : (p : K) + k = n := by linear_combination hp_cast
      have h42i : (4 : K) * 2 * 2⁻¹ * 2⁻¹ = 2 := by norm_num
      linear_combination -(p : K) * (k : K) * h42i - (β + 1) * (p : K) * h2i -
        (α + 1) * (k : K) * h2i - ((n : K) + (p : K) + (k : K) + α + β + 1) * hp'
    calc -C 4 * 2 * (C ((p : K) * 2⁻¹) * A ^ p) * (C ((k : K) * 2⁻¹) * B ^ k) -
          C (2 * (β + 1)) * (C ((p : K) * 2⁻¹) * A ^ p) * B ^ k -
          C (2 * (α + 1)) * A ^ p * (C ((k : K) * 2⁻¹) * B ^ k) +
          C ((n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k)
        = C (-(4 : K) * 2 * ((p : K) * 2⁻¹) * ((k : K) * 2⁻¹) -
            2 * (β + 1) * ((p : K) * 2⁻¹) - 2 * (α + 1) * ((k : K) * 2⁻¹) +
            (n : K) * ((n : K) + α + β + 1)) * (A ^ p * B ^ k) := by
            simp only [map_add, map_sub, map_neg, map_mul, map_ofNat]; ring
      _ = _ := by rw [hc, map_add]
  have hif1 : C ((p : K) * ((p : K) + α)) * (if k < n then A ^ (p - 1) * B ^ (k + 1) else 0) =
      C ((p : K) * ((p : K) + α)) * (A ^ (p - 1) * B ^ (k + 1)) := by
    split_ifs with hkn; · rfl
    · simp [show p = 0 by omega]
  have hif2 : C ((k : K) * ((k : K) + β)) * (if 0 < k then A ^ (p + 1) * B ^ (k - 1) else 0) =
      C ((k : K) * ((k : K) + β)) * (A ^ (p + 1) * B ^ (k - 1)) := by
    split_ifs with hk0; · rfl
    · simp [show k = 0 by omega]
  have hAB1 : (A ^ p * B ^ k).derivative =
      (A ^ p).derivative * B ^ k + A ^ p * (B ^ k).derivative :=
    derivative_mul
  have hAB2 : (A ^ p * B ^ k).derivative.derivative = (A ^ p).derivative.derivative * B ^ k +
      2 * (A ^ p).derivative * (B ^ k).derivative + A ^ p * (B ^ k).derivative.derivative := by
    rw [hAB1, derivative_add, derivative_mul, derivative_mul]; ring
  rw [← hp_cast, mul_sub, mul_sub, hif1, hif2, h1X2, hlin, hAB2, hAB1]
  linear_combination hT1 + hT2 + hT3

private lemma jacobi_choose_step {K : Type*} [Field K] [CharZero K]
    (α β : K) (n k : ℕ) (hk : k < n) :
    ((n - k : K) * ((n - k : K) + α)) * (Ring.choose (α + n) k * Ring.choose (β + n) (n - k)) =
      ((k + 1 : K) * ((k + 1 : K) + β)) *
        (Ring.choose (α + n) (k + 1) * Ring.choose (β + n) (n - k - 1)) := by
  have h1 := ring_choose_mul_choose_add (α + n) (j := k) (m := k + 1) (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
    Nat.cast_add, Nat.cast_one] at h1
  have h2 := ring_choose_mul_choose_add (β + n) (j := n - k - 1) (m := n - k) (by omega)
  have hch : (n - k).choose (n - k - 1) = n - k := by
    rw [← Nat.choose_symm (by omega), show n - k - (n - k - 1) = 1 by omega, Nat.choose_one_right]
  rw [show n - k - (n - k - 1) = 1 by omega, hch, Ring.choose_one_right, Nat.cast_sub hk.le,
    Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub hk.le, Nat.cast_one] at h2
  rw [show α + n - (k : K) = (n - k : K) + α by ring] at h1
  rw [show β + n - ((n : K) - k - 1) = (k + 1 : K) + β by ring] at h2
  calc ((n - k : K) * ((n - k : K) + α)) * (Ring.choose (α + n) k * Ring.choose (β + n) (n - k))
      = ((n : K) - k) * Ring.choose (β + n) (n - k) *
          (Ring.choose (α + n) k * ((n - k : K) + α)) := by ring
    _ = (Ring.choose (β + n) (n - k - 1) * ((k + 1 : K) + β)) *
          (((k : K) + 1) * Ring.choose (α + n) (k + 1)) := by rw [h2, ← h1]
    _ = _ := by ring

/-- **Jacobi second-order differential equation** over any field `K` of characteristic zero. -/
theorem jacobiPoly_ode (K : Type*) [Field K] [CharZero K] (α β : K) (n : ℕ) :
    (1 - X ^ 2) * (jacobiPoly K α β n).derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * (jacobiPoly K α β n).derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * jacobiPoly K α β n = 0 := by
  let A : K[X] := C (2 : K)⁻¹ * (X - 1)
  let B : K[X] := C (2 : K)⁻¹ * (X + 1)
  let c : ℕ → K := fun k ↦ Ring.choose (α + n) k * Ring.choose (β + n) (n - k)
  let U : ℕ → K[X] := fun k ↦ if k = 0 then 0 else if k - 1 < n then
    C (c (k - 1) * ((n - (k - 1) : K) * ((n - (k - 1) : K) + α))) *
      (A ^ (n - (k - 1)) * B ^ (k - 1)) else 0
  let V : ℕ → K[X] := fun k ↦
    if k ≤ n then C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k) * B ^ k) else 0
  have hP : jacobiPoly K α β n = ∑ k ∈ range (n + 1), C (c k) * (A ^ (n - k) * B ^ k) := by
    rw [jacobiPoly_def]; refine sum_congr rfl fun k _ ↦ by ring
  rw [hP, derivative_sum, derivative_sum, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_add_distrib]
  have hterm : ∀ k ∈ range (n + 1),
      (1 - X ^ 2) * (C (c k) * (A ^ (n - k) * B ^ k)).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (C (c k) * (A ^ (n - k) * B ^ k)).derivative +
        C ((n : K) * ((n : K) + α + β + 1)) * (C (c k) * (A ^ (n - k) * B ^ k)) =
      (U (k + 1) - U k) + (V k - V (k + 1)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [derivative_C_mul, derivative_C_mul]
    have hmul : C (c k) * ((1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
        (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
        C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k)) =
        C (c k) * (C ((n - k : K) * ((n - k : K) + α)) *
            (A ^ (n - k) * B ^ k - if k < n then A ^ (n - k - 1) * B ^ (k + 1) else 0) +
          C ((k : K) * ((k : K) + β)) *
            (A ^ (n - k) * B ^ k - if 0 < k then A ^ (n - k + 1) * B ^ (k - 1) else 0)) :=
      congrArg (C (c k) * ·) (jacobi_ode_monomial_term α β n k hkn)
    have hL : (1 - X ^ 2) * (C (c k) * (A ^ (n - k) * B ^ k).derivative.derivative) +
        (C (β - α) - C (α + β + 2) * X) * (C (c k) * (A ^ (n - k) * B ^ k).derivative) +
        C ((n : K) * ((n : K) + α + β + 1)) * (C (c k) * (A ^ (n - k) * B ^ k)) =
        C (c k) * ((1 - X ^ 2) * (A ^ (n - k) * B ^ k).derivative.derivative +
          (C (β - α) - C (α + β + 2) * X) * (A ^ (n - k) * B ^ k).derivative +
          C ((n : K) * ((n : K) + α + β + 1)) * (A ^ (n - k) * B ^ k)) := by ring
    have hU0 : U k = if 0 < k then
        C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k + 1) * B ^ (k - 1)) else 0 := by
      rcases eq_or_ne k 0 with rfl | hk0; · simp [U]
      · have hpos : 0 < k := Nat.pos_of_ne_zero hk0
        have hk1 : k - 1 < n := by omega
        have hstep := jacobi_choose_step α β n (k - 1) hk1
        rw [show k - 1 + 1 = k by omega, show n - (k - 1) - 1 = n - k by omega,
          Nat.cast_sub hpos, Nat.cast_one, sub_add_cancel] at hstep
        simp only [U, hk0, ↓reduceIte, hk1, hpos, show n - (k - 1) = n - k + 1 by omega]
        congr 2; dsimp only [c]; linear_combination hstep
    have hV0 : V k = if 0 < k then
        C (c k * ((k : K) * ((k : K) + β))) * (A ^ (n - k) * B ^ k) else 0 := by
      rcases eq_or_ne k 0 with rfl | hk0; · simp [V]
      · simp [V, hkn, Nat.pos_of_ne_zero hk0]
    have hV1 : V (k + 1) = if k < n then
        C (c k * ((n - k : K) * ((n - k : K) + α))) * (A ^ (n - k - 1) * B ^ (k + 1)) else 0 := by
      rcases eq_or_lt_of_le hkn with rfl | hklt; · simp [V]
      · have hstep := jacobi_choose_step α β n k hklt
        simp only [V, show k + 1 ≤ n by omega, ↓reduceIte, hklt,
          show n - (k + 1) = n - k - 1 by omega, Nat.cast_add, Nat.cast_one]
        congr 2; dsimp only [c]; linear_combination -hstep
    rw [hL, hmul, hU0, hV0, hV1]
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · have hUk : U (k + 1) = 0 := by simp [U]
      rw [hUk]
      split_ifs with hlt hpos
      · omega
      · omega
      · simp only [map_mul, sub_self, zero_mul, map_zero, zero_add, zero_sub]; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp
    · have hUk : U (k + 1) =
          C (c k * ((n - k : K) * ((n - k : K) + α))) * (A ^ (n - k) * B ^ k) := by
        simp [U, hklt]
      rw [hUk]
      split_ifs with hlt hpos
      · simp only [map_mul]; ring
      · have hk0 : k = 0 := by omega
        subst hk0; simp only [map_mul, Nat.cast_zero, zero_mul, map_zero, zero_sub, sub_zero,
          add_zero]; ring
      · omega
      · omega
  rw [sum_congr rfl hterm, sum_add_distrib, Finset.sum_range_sub U (n + 1),
    Finset.sum_range_sub' V (n + 1)]
  simp [U, V]

private lemma coeff_jacobi_ode_eq {K : Type*} [Field K] (α β : K) (n d : ℕ) {P : K[X]}
    (hd : P.natDegree = d) :
    ((1 - X ^ 2) * P.derivative.derivative + (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P).coeff d =
      ((n - d : K) * ((d : K) + n + α + β + 1)) * P.coeff d := by
  have h01 : P.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega), zero_mul]
  have h02 : P.derivative.derivative.coeff d = 0 := by
    rw [coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),
      zero_mul, zero_mul]
  have hx2 : (X ^ 2 * P.derivative.derivative).coeff d = (d : K) * ((d : K) - 1) * P.coeff d := by
    rcases d with _ | _ | r; · simp
    · simp [coeff_X_pow_mul']
    · rw [coeff_X_pow_mul, coeff_derivative, coeff_derivative, show r + 1 + 1 = r + 2 by rfl]
      push_cast; ring
  have hx1 : (X * P.derivative).coeff d = (d : K) * P.coeff d := by
    cases d with
    | zero => simp
    | succ r => rw [coeff_X_mul, coeff_derivative]; push_cast; ring
  rw [sub_mul, one_mul, sub_mul, mul_assoc (C (α + β + 2)) X P.derivative,
    coeff_add, coeff_add, coeff_sub, coeff_sub, h02, zero_sub, hx2, coeff_C_mul, h01, mul_zero,
    zero_sub, coeff_C_mul, hx1, coeff_C_mul]
  ring

/-- Any polynomial of degree strictly less than `n` solving the `n`-th Jacobi differential
equation vanishes identically whenever `(d : K) + n + α + β + 1 ≠ 0` for all `d < n`. -/
theorem eq_zero_of_jacobi_ode_of_natDegree_lt {K : Type*} [Field K] [CharZero K]
    (α β : K) (n : ℕ)
    (hreg : ∀ d < n, (d : K) + n + α + β + 1 ≠ 0) {P : K[X]} (hdeg : P.natDegree < n)
    (hode : (1 - X ^ 2) * P.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P = 0) :
    P = 0 := by
  by_contra hne
  have hcoeff := congrArg (fun Q : K[X] ↦ Q.coeff P.natDegree) hode
  rw [coeff_jacobi_ode_eq α β n P.natDegree rfl, coeff_zero] at hcoeff
  rcases mul_eq_zero.mp hcoeff with h0 | h0
  · rcases mul_eq_zero.mp h0 with h1 | h1
    · exact sub_ne_zero.mpr (Nat.cast_injective.ne hdeg.ne') h1
    · exact hreg P.natDegree hdeg h1
  · exact leadingCoeff_ne_zero.mpr hne h0

/-- Nonvanishing of the `X^n` coefficient of `jacobiPoly` when
`∀ k < n, (k : K) + n + α + β + 1 ≠ 0`. -/
theorem coeff_jacobiPoly_self_ne_zero {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) :
    (jacobiPoly K α β n).coeff n ≠ 0 := by
  rw [coeff_jacobiPoly_self, div_ne_zero_iff]
  refine ⟨fun h0 ↦ ?_, pow_ne_zero n two_ne_zero⟩
  have hmul := factorial_mul_choose_eq_ascPochhammer ((n : K) + α + β + 1) n
  rw [show (n : K) + α + β + 1 + n - 1 = α + β + 2 * n by ring, h0, mul_zero,
    eq_comm, ascPochhammer_eval_eq_zero_iff] at hmul
  rcases hmul with ⟨k, hk, hkc⟩
  exact hreg k hk (by linear_combination hkc)

/-- Any polynomial of degree `≤ n` solving the `n`-th Jacobi differential equation is a constant
multiple of `jacobiPoly K α β n` when `∀ k < n, (k : K) + n + α + β + 1 ≠ 0`. -/
theorem eq_C_mul_jacobiPoly_of_ode {K : Type*} [Field K] [CharZero K] (α β : K) (n : ℕ)
    (hreg : ∀ k < n, (k : K) + n + α + β + 1 ≠ 0) {P : K[X]} (hdeg : P.natDegree ≤ n)
    (hode : (1 - X ^ 2) * P.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * P.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * P = 0) :
    P = C (P.coeff n / (jacobiPoly K α β n).coeff n) * jacobiPoly K α β n := by
  set c := P.coeff n / (jacobiPoly K α β n).coeff n
  set Q := P - C c * jacobiPoly K α β n
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  have hQ_ode : (1 - X ^ 2) * Q.derivative.derivative +
      (C (β - α) - C (α + β + 2) * X) * Q.derivative +
      C ((n : K) * ((n : K) + α + β + 1)) * Q = 0 := by
    have hJ := congrArg (C c * ·) (jacobiPoly_ode K α β n)
    simp only [mul_zero] at hJ
    dsimp only [Q]
    rw [derivative_sub, derivative_C_mul, derivative_sub, derivative_C_mul]
    linear_combination hode - hJ
  have hQ_coeff : Q.coeff n = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, div_mul_cancel₀ _ (coeff_jacobiPoly_self_ne_zero α β n hreg),
      sub_self]
  have hQ_le : Q.natDegree ≤ n :=
    natDegree_sub_le_iff_left
      ((natDegree_C_mul_le _ _).trans (natDegree_jacobiPoly_le K α β n)) |>.mpr hdeg
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hQ_le), hQ_coeff, map_zero]
  · refine eq_zero_of_jacobi_ode_of_natDegree_lt α β n hreg (lt_of_le_of_ne hQ_le fun hnd ↦ ?_)
      hQ_ode
    have hQne : Q ≠ 0 := fun hz ↦ hn0 (by rw [hz, natDegree_zero] at hnd; exact hnd.symm)
    have hlc := leadingCoeff_ne_zero.mpr hQne
    rw [leadingCoeff, hnd] at hlc
    exact hlc hQ_coeff

end DifferentialEquation

end Polynomial
