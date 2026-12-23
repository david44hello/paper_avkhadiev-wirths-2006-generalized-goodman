/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Goodman.Planar.RiemannMapping
public import Goodman.PlaneDegree.PolynomialArea
public import Goodman.PlaneDegree.DiscIntegral

/-!
# The area theorem
-/

@[expose] public section

namespace Goodman.PlaneDegree

open Complex Metric MeasureTheory Set Polynomial
open ComplexConjugate

/-- The inequality between coefficients: if `P(H(z)) = ∑ λ_j z^{-j} + ∑ c_n z^n`, then
`∑ n |c_n|² ≤ ∑ j |λ_j|²`. -/
theorem coefficient_inequality {h H : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z) (hHi : InjOn H (ball 0 1 \ {0}))
    (P : ℂ[X]) (M : ℕ) (lam c : ℕ → ℂ)
    (hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable (fun n : ℕ => c n * z ^ n))
    (hP : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      P.eval (H z) = (∑ j ∈ Finset.range M, lam j * z⁻¹ ^ j) + ∑' n : ℕ, c n * z ^ n) (N : ℕ) :
    ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 ≤ ∑ j ∈ Finset.range M, (j : ℝ) * ‖lam j‖ ^ 2 := by
  set k : ℂ → ℂ := fun z => ∑' n : ℕ, c n * z ^ n with hkdef
  have hc : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => c n * z ^ n) (k z) :=
    fun z hz => (hsum z hz).hasSum
  have hk : DifferentiableOn ℂ k (ball 0 1) := differentiableOn_of_hasSum k c hc
  have hopen : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have hH : DifferentiableOn ℂ H (ball 0 1 \ {0}) := by
    have h1 : DifferentiableOn ℂ (fun z : ℂ => z⁻¹ + h z) (ball 0 1 \ {0}) :=
      (differentiableOn_inv.mono fun z hz => hz.2).add (hh.mono sdiff_subset)
    exact h1.congr fun z hz => hdef z hz.1 hz.2
  have hHd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, deriv H z ≠ 0 := fun z hz =>
    Goodman.Planar.deriv_ne_zero_of_injOn hopen hH hHi z hz
  have key : ∀ r : ℝ, 0 < r → r < 1 → ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n) ≤
      ∑ j ∈ Finset.range M, (j : ℝ) * (‖lam j‖ ^ 2 / r ^ (2 * j)) := by
    intro r hr hr1
    have h1 := disc_integral_ge k c hc r hr.le hr1 N
    have h2 := polynomial_area hh hH hdef hHd hHi P M lam k hk hP hr hr1
    rw [disc_integral_polynomial M (fun j => conj (lam j) / (r : ℂ) ^ (2 * j)) r hr.le] at h2
    refine (le_of_mul_le_mul_left (h1.trans h2) Real.pi_pos).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    have h3 : ‖conj (lam j) / (r : ℂ) ^ (2 * j)‖ = ‖lam j‖ / r ^ (2 * j) := by
      rw [norm_div, Complex.norm_conj, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos hr]
    rw [h3]
    field_simp
  have hl : Filter.Tendsto (fun r : ℝ => ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n))
      (nhdsWithin 1 (Iio 1)) (nhds (∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2)) := by
    have h1 : Continuous fun r : ℝ => ∑ n ∈ Finset.range N, (n : ℝ) * ‖c n‖ ^ 2 * r ^ (2 * n) := by
      fun_prop
    simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
  have hr : Filter.Tendsto (fun r : ℝ => ∑ j ∈ Finset.range M, (j : ℝ) * (‖lam j‖ ^ 2 / r ^ (2 * j)))
      (nhdsWithin 1 (Iio 1)) (nhds (∑ j ∈ Finset.range M, (j : ℝ) * ‖lam j‖ ^ 2)) := by
    refine Filter.Tendsto.mono_left ?_ nhdsWithin_le_nhds
    refine tendsto_finsetSum _ fun j _ => Filter.Tendsto.const_mul _ ?_
    have h1 : Filter.Tendsto (fun r : ℝ => r ^ (2 * j)) (nhds 1) (nhds 1) := by
      simpa using (continuous_pow (M := ℝ) (2 * j)).tendsto 1
    have h2 : Filter.Tendsto (fun r : ℝ => ‖lam j‖ ^ 2 / r ^ (2 * j)) (nhds 1)
        (nhds (‖lam j‖ ^ 2 / 1)) := tendsto_const_nhds.div h1 one_ne_zero
    rwa [div_one] at h2
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr
  exact key r hr.1 hr.2

/-- **The area theorem** of Gronwall. -/
theorem area_theorem (g : ℂ → ℂ) (b : ℕ → ℂ) (hg : DifferentiableOn ℂ g {ζ | 1 < ‖ζ‖})
    (hgi : InjOn g {ζ | 1 < ‖ζ‖})
    (hs : ∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => b n * (ζ ^ n)⁻¹) (g ζ - ζ)) :
    Summable (fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2) ∧ ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 ≤ 1 := by
  have hinv : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → 1 < ‖z⁻¹‖ := by
    intro z hz hz0
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.2 hz0)).2 (mem_ball_zero_iff.1 hz)
  have hsz : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → HasSum (fun n : ℕ => b n * z ^ n) (g z⁻¹ - z⁻¹) := by
    intro z hz hz0
    simpa [inv_pow] using hs z⁻¹ (hinv z hz hz0)
  have hsum : ∀ z ∈ ball (0 : ℂ) 1, Summable fun n : ℕ => b n * z ^ n := by
    intro z hz
    by_cases hz0 : z = 0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      rw [hz0, zero_pow (by simpa using hn), mul_zero]
    · exact (hsz z hz hz0).summable
  have hle : ∀ N : ℕ, ∑ n ∈ Finset.range N, (n : ℝ) * ‖b n‖ ^ 2 ≤ 1 := by
    intro N
    have h1 := coefficient_inequality (h := fun z => ∑' n : ℕ, b n * z ^ n) (H := fun z => g z⁻¹)
      (differentiableOn_of_hasSum _ b fun z hz => (hsum z hz).hasSum)
      (fun z hz hz0 => by rw [(hsz z hz hz0).tsum_eq]; ring)
      (fun z hz w hw e => inv_injective (hgi (hinv z hz.1 hz.2) (hinv w hw.1 hw.2) e))
      X 2 (fun j => if j = 1 then 1 else 0) b hsum
      (fun z hz hz0 => by
        rw [(hsz z hz hz0).tsum_eq]
        simp [Finset.sum_range_succ]) N
    simpa [Finset.sum_range_succ] using h1
  have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ) * ‖b n‖ ^ 2 := fun n => by positivity
  exact ⟨summable_of_sum_range_le hnn hle, Real.tsum_le_of_sum_range_le hnn hle⟩

end Goodman.PlaneDegree
