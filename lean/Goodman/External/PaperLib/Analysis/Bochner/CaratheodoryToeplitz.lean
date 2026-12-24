-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/Bochner/CaratheodoryToeplitz.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.TauCeti.Analysis.Complex.Herglotz.Basic
import Goodman.External.TauCeti.Analysis.Complex.Poisson.Series
public import Goodman.External.TauCeti.MeasureTheory.Group.Circle
public import Goodman.External.TauCeti.MeasureTheory.Measure.Prokhorov
public import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Canonical Herglotz Measures, Toeplitz Positivity, and the Carathéodory–Toeplitz Theorem -/

public section

open Complex ComplexConjugate Filter Finset MeasureTheory Metric Set
open scoped ComplexOrder ENNReal Matrix NNReal Topology

namespace TauCeti

/-! ### Canonical Herglotz Measure and Operational Calculus -/

section HerglotzMeasure

private lemma continuous_circle_zpow (n : ℤ) : Continuous fun z : Circle ↦ (z : ℂ) ^ n :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) n)).congr
    fun z ↦ Circle.coe_zpow z n

end HerglotzMeasure

/-! ### Schwarz–Herglotz Power-Series Expansion and Uniqueness of Herglotz Transforms -/

section HerglotzSeries

/-- **Schwarz–Herglotz geometric series expansion.** For `z : Circle` and `w ∈ Metric.ball 0 1`,
`((z : ℂ) + w) / ((z : ℂ) - w) = 1 + ∑_{n ≥ 1} (2 * z ^ (-n)) * w ^ n`. -/
theorem hasSum_schwarzHerglotzKernel (z : Circle) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n)
      (((z : ℂ) + w) / ((z : ℂ) - w)) := by
  have hlt : ‖w - 0‖ < ‖(z : ℂ) - 0‖ := by simpa [Circle.norm_coe] using mem_ball_zero_iff.mp hw
  have hsum := hasSum_herglotzRieszKernel hlt
  rw [herglotzRieszKernel_def, sub_zero, sub_zero] at hsum
  refine (hasSum_nat_add_iff' 1).mp ?_
  rw [Finset.sum_range_one, ite_eq_left rfl, pow_zero, mul_one]
  refine hsum.congr_fun fun n ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  rw [div_pow, div_eq_mul_inv, ← zpow_natCast (z : ℂ) (n + 1), ← _root_.zpow_neg]; ring

/-- **Power-series expansion of the Herglotz transform.** For any finite Borel measure `μ` on
`Circle` and `w ∈ Metric.ball 0 1`, `μ.herglotzTransform w` expands as the convergent power series
with constant term `μ.real univ` and `n`-th coefficient `2 * ∫ z : Circle, (z : ℂ) ^ (-n) ∂μ` for
`n ≥ 1`. -/
theorem _root_.MeasureTheory.Measure.hasSum_herglotzTransform
    (μ : Measure Circle) [IsFiniteMeasure μ] {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    HasSum
      (fun n : ℕ ↦
        (if n = 0 then ((μ.real univ : ℝ) : ℂ)
         else 2 * ∫ z : Circle, (z : ℂ) ^ (-(n : ℤ)) ∂μ) * w ^ n)
      (μ.herglotzTransform w) := by
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hmeas (n : ℕ) : AEStronglyMeasurable
      (fun z : Circle ↦ (if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n) μ := by
    refine Continuous.aestronglyMeasurable ?_
    rcases n with _ | n
    · simpa using continuous_const
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (continuous_const.mul (continuous_circle_zpow _)).mul continuous_const
  have hbd (n : ℕ) : ∀ᵐ z : Circle ∂μ,
      ‖(if n = 0 then (1 : ℂ) else 2 * (z : ℂ) ^ (-(n : ℤ))) * w ^ n‖ ≤ 2 * ‖w‖ ^ n := by
    refine Eventually.of_forall fun z ↦ ?_
    rcases n with _ | n
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, norm_mul,
        Complex.norm_ofNat, norm_zpow, Circle.norm_coe, _root_.one_zpow, mul_one, norm_pow, le_rfl]
  have hsum_bd : Summable (fun n : ℕ ↦ 2 * ‖w‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left 2
  have hInt := hasSum_integral_of_dominated_convergence (fun n (_ : Circle) ↦ 2 * ‖w‖ ^ n)
    hmeas hbd (Eventually.of_forall fun _ ↦ hsum_bd)
    (integrable_const (∑' n : ℕ, 2 * ‖w‖ ^ n))
    (Eventually.of_forall fun z ↦ hasSum_schwarzHerglotzKernel z hw)
  rw [μ.herglotzTransform_def]
  refine hInt.congr_fun fun n ↦ ?_
  rcases n with _ | n
  · simp
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      integral_mul_const, integral_const_mul]

end HerglotzSeries

end TauCeti

end
