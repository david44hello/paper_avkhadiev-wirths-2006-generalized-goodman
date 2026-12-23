-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/Prestarlike/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
public import Goodman.External.PaperLib.Analysis.UnivalentFunctions.Subordination
import Goodman.External.TauCeti.Analysis.Analytic.OfScalars

/-! # Foundations of Prestarlike and Universally Prestarlike Functions -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal

namespace Complex
private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

/-- The `n`-th Taylor coefficient `f^{(n)}(0) / n!` of `f : ℂ → ℂ` at the origin. -/
def taylorCoeffZero (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem taylorCoeffZero_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := rfl

private lemma le_radius_ofScalars_of_forall_summable {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
  have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (ha _ hmem).tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := le_radius_ofScalars_of_forall_summable fun _ hz ↦ (hsum _ hz).summable
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy; rw [zero_add]
    exact (hsum y hy).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- Uniqueness of Taylor coefficients on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_eq_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) (n : ℕ) :
    taylorCoeffZero f n = a n := by
  have hrad := zero_lt_one.trans_le (hasFPowerSeriesOnBall_ofScalars_of_hasSum hsum).r_le
  have hev : f =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]; exact (hsum z hz).tsum_eq.symm
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end Complex
