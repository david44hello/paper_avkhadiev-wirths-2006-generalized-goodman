-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/Complex/PositiveRealPart.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.TauCeti.Analysis.Complex.Herglotz.Basic
import Goodman.External.PaperLib.Analysis.Bochner.CaratheodoryToeplitz
import Goodman.External.TauCeti.Analysis.Analytic.OfScalars
import Goodman.External.TauCeti.Analysis.Complex.Conformal.Moebius
public import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Carathéodory Functions of Nonnegative Real Part and Toeplitz Positivity -/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ComplexOrder Matrix ENNReal NNReal

namespace Complex

/-! ### Carathéodory classes, extremal kernel, and Carathéodory–Toeplitz matrices -/

section Defs

/-- A function `F : ℂ → ℂ` belongs to the Carathéodory class on the open unit disc
`Metric.ball (0 : ℂ) 1` if it is complex differentiable on `Metric.ball 0 1` and satisfies
`0 ≤ (F z).re` for every `z ∈ Metric.ball 0 1`. -/
def IsCaratheodoryOnDisc (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (F z).re

/-- Definitional characterization of `Complex.IsCaratheodoryOnDisc`. -/
@[simp, grind =]
theorem isCaratheodoryOnDisc_iff {F : ℂ → ℂ} : IsCaratheodoryOnDisc F ↔
    DifferentiableOn ℂ F (Metric.ball 0 1) ∧ ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 ≤ (F z).re := by
  rw [IsCaratheodoryOnDisc]

/-- A function `F : ℂ → ℂ` belongs to the normalized Carathéodory class `𝒫` if it belongs to the
Carathéodory class on `Metric.ball 0 1` and satisfies `F 0 = 1`. -/
def IsNormalizedCaratheodory (F : ℂ → ℂ) : Prop := IsCaratheodoryOnDisc F ∧ F 0 = 1

/-- Definitional characterization of `Complex.IsNormalizedCaratheodory`. -/
@[simp, grind =]
theorem isNormalizedCaratheodory_iff {F : ℂ → ℂ} : IsNormalizedCaratheodory F ↔
    IsCaratheodoryOnDisc F ∧ F 0 = 1 := by rw [IsNormalizedCaratheodory]

end Defs

/-! ### Convex cone laws and strict positivity dichotomy -/

section ConeAndPositivity

private lemma re_zero_nonneg_of_disc {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) : 0 ≤ (F 0).re :=
  hF.2 0 (mem_ball_self one_pos)

/-- **Strict positivity dichotomy for the Carathéodory class.** Every `F` in the Carathéodory class
on `Metric.ball 0 1` either satisfies `0 < (F z).re` at every point of `Metric.ball 0 1` or equals
a purely imaginary constant `b * I` (`b : ℝ`) throughout `Metric.ball 0 1`. -/
theorem IsCaratheodoryOnDisc.re_pos_or_eq_im_mul_I {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F) :
    (∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re) ∨ ∃ b : ℝ, ∀ z ∈ ball (0 : ℂ) 1, F z = b * I := by
  by_cases hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (F z).re
  · exact Or.inl hpos
  · push Not at hpos
    obtain ⟨z₀, hz₀, hle⟩ := hpos
    have hz₀_re : (F z₀).re = 0 := le_antisymm hle (hF.2 z₀ hz₀)
    right
    refine ⟨(F z₀).im, fun z hz ↦ ?_⟩
    set g : ℂ → ℂ := fun w ↦ exp (-F w)
    have hg_max : IsMaxOn (norm ∘ g) (ball 0 1) z₀ := fun w hw ↦ by
      simp only [Function.comp_apply, g, norm_exp, neg_re, hz₀_re, neg_zero]
      exact Real.exp_le_exp.mpr (neg_nonpos.mpr (hF.2 w hw))
    have hg_const : EqOn g (Function.const ℂ (g z₀)) (ball 0 1) :=
      eq_const_of_exists_max hF.1.neg.cexp hz₀ hg_max
    have hderiv_zero : ∀ w ∈ ball (0 : ℂ) 1, deriv F w = 0 := fun w hw ↦ by
      have hd1 : HasDerivAt g (exp (-F w) * -deriv F w) w :=
        (hF.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.neg.cexp
      have hd2 : HasDerivAt g 0 w := (hasDerivAt_const w (g z₀)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) hg_const)
      have heq := hd1.unique hd2
      rwa [mul_eq_zero, or_iff_right (exp_ne_zero _), neg_eq_zero] at heq
    have hF_const : F z = F z₀ := isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hF.1 hderiv_zero hz hz₀
    rw [hF_const, ← re_add_im (F z₀), hz₀_re]
    simp

/-- Every normalized Carathéodory function has strictly positive real part throughout
`Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.re_pos {F : ℂ → ℂ} (hF : IsNormalizedCaratheodory F) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 < (F z).re := by
  rcases hF.1.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · exact hpos z hz
  · have h0 := congrArg re (hb 0 (mem_ball_self one_pos))
    rw [hF.2] at h0; simp at h0

end ConeAndPositivity

/-! ### Cayley–Schwarz parameterization and the extremal Cayley–Carathéodory kernel -/

section CayleySchwarz

/-- The explicit Cayley–Schwarz contraction `(F z - 1) / (F z + 1)` associated to `F : ℂ → ℂ`. -/
noncomputable def cayleySchwarzMap (F : ℂ → ℂ) (z : ℂ) : ℂ := (F z - 1) / (F z + 1)

/-- Definitional formula for `Complex.cayleySchwarzMap F` as a function `ℂ → ℂ`. -/
theorem cayleySchwarzMap_def (F : ℂ → ℂ) :
    cayleySchwarzMap F = fun z ↦ (F z - 1) / (F z + 1) := by rfl

/-- Pointwise evaluation formula `cayleySchwarzMap F z = (F z - 1) / (F z + 1)`. -/
@[simp, grind =]
theorem cayleySchwarzMap_apply (F : ℂ → ℂ) (z : ℂ) :
    cayleySchwarzMap F z = (F z - 1) / (F z + 1) := by rfl

/-- Explicit properties of `Complex.cayleySchwarzMap F` for `IsNormalizedCaratheodory F`: it is
holomorphic on `Metric.ball 0 1`, fixes `0`, satisfies `‖ω z‖ ≤ ‖z‖`, and recovers `F` via
`F z = (1 + ω z) / (1 - ω z)`. -/
theorem IsNormalizedCaratheodory.cayleySchwarzMap_spec {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) :
    DifferentiableOn ℂ (cayleySchwarzMap F) (ball 0 1) ∧ cayleySchwarzMap F 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) 1, ‖cayleySchwarzMap F z‖ ≤ ‖z‖) ∧
      ∀ z ∈ ball (0 : ℂ) 1, F z = (1 + cayleySchwarzMap F z) / (1 - cayleySchwarzMap F z) := by
  have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, F z + 1 ≠ 0 := fun z hz h0 ↦ by
    have hre := congrArg re h0; simp only [add_re, one_re, zero_re] at hre; linarith [hF.re_pos hz]
  have hω_diff : DifferentiableOn ℂ (cayleySchwarzMap F) (ball 0 1) := by
    rw [cayleySchwarzMap_def]
    exact (hF.1.1.sub (differentiableOn_const 1)).div
      (hF.1.1.add (differentiableOn_const 1)) hden_ne
  have hω0 : cayleySchwarzMap F 0 = 0 := by simp [hF.2]
  have hω_lt_one : ∀ z ∈ ball (0 : ℂ) 1, ‖cayleySchwarzMap F z‖ < 1 := fun z hz ↦ by
    rw [cayleySchwarzMap_apply, norm_div, div_lt_one (norm_pos_iff.mpr (hden_ne z hz))]
    have hdiff_sq : ‖F z + 1‖ ^ 2 - ‖F z - 1‖ ^ 2 = 4 * (F z).re := by
      simp only [← normSq_eq_norm_sq, normSq_apply, add_re, sub_re, one_re, add_im, sub_im, one_im]
      ring
    nlinarith [hF.re_pos hz, norm_nonneg (F z - 1), norm_pos_iff.mpr (hden_ne z hz)]
  have hmaps : MapsTo (cayleySchwarzMap F) (ball 0 1) (closedBall 0 1) :=
    fun z hz ↦ mem_closedBall_zero_iff.mpr (hω_lt_one z hz).le
  refine ⟨hω_diff, hω0, fun z hz ↦ norm_le_norm_of_mapsTo_ball hω_diff hmaps hω0
    (mem_ball_zero_iff.mp hz), fun z hz ↦ ?_⟩
  have h1ω := (isUnit_one_sub_of_norm_lt_one (hω_lt_one z hz)).ne_zero
  have hFz1 := hden_ne z hz
  rw [cayleySchwarzMap_apply]; field_simp [hFz1, h1ω]; ring

private lemma taylor_coeff_eq_of_hasSum_on_ball {F : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * w ^ n) (F w)) (n : ℕ) :
    iteratedDeriv n F 0 / (n.factorial : ℂ) = a n := by
  have hrad : 0 < (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine lt_of_lt_of_le (show (0 : ℝ≥0∞) < ((1 / 2 : ℝ≥0) : ℝ≥0∞) by norm_num) ?_
    refine (FormalMultilinearSeries.ofScalars ℂ a).le_radius_of_summable_norm ?_
    have hw : ((1 / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    convert (hsum _ hw).summable.norm using 1
    ext k; simp
  have hev : F =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun w hw ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]
      exact (hsum w hw).tsum_eq.symm
  rw [hev.iteratedDeriv_eq, FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

end CayleySchwarz

/-! ### Herglotz moment expansion on the unit circle -/

section HerglotzMoments

/-- **Herglotz moment expansion.** For any finite Borel measure `μ` on `Circle` and any
`w ∈ Metric.ball 0 1`, `μ.herglotzTransform w` expands as the convergent power series
`μ(Circle) + ∑_{n ≥ 1} (2 ∫ conj(ζ)^n dμ(ζ)) w^n`. -/
theorem hasSum_herglotzTransform (μ : Measure Circle) [IsFiniteMeasure μ]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      (if n = 0 then ((μ.real Set.univ : ℝ) : ℂ)
        else (2 : ℂ) * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ) * w ^ n)
      (μ.herglotzTransform w) := by
  refine (MeasureTheory.Measure.hasSum_herglotzTransform μ hw).congr_fun fun n ↦ ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [hn, ↓reduceIte]
    have hfun : (fun ζ : Circle ↦ (ζ : ℂ) ^ (-(n : ℤ))) =
        fun ζ : Circle ↦ (starRingEnd ℂ (ζ : ℂ)) ^ n := funext fun ζ ↦ by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
    rw [hfun]

/-- If `F : ℂ → ℂ` is represented on `Metric.ball 0 1` by
`F w = μ.herglotzTransform w + (F 0).im * I` for a finite Borel measure `μ` on `Circle`, then
`(F 0).re = μ.real Set.univ` and for every `1 ≤ n`,
`iteratedDeriv n F 0 / n! = 2 ∫ conj(ζ)^n dμ(ζ)`. -/
theorem re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add {F : ℂ → ℂ}
    (μ : Measure Circle) [IsFiniteMeasure μ]
    (hrep : ∀ w ∈ ball (0 : ℂ) 1, F w = μ.herglotzTransform w + (F 0).im * I) :
    (F 0).re = μ.real Set.univ ∧
      ∀ n : ℕ, 1 ≤ n → iteratedDeriv n F 0 / (n.factorial : ℂ) =
        2 * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ := by
  have h0_eq : (F 0).re = μ.real Set.univ := by
    simpa [Measure.herglotzTransform_zero] using congrArg re (hrep 0 (mem_ball_self one_pos))
  have hsum_F : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦
      (if n = 0 then F 0 else (2 : ℂ) * ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ) * w ^ n)
      (F w) := fun w hw ↦ by
    have htot := (hasSum_herglotzTransform μ hw).add (hasSum_ite_eq (0 : ℕ) (((F 0).im : ℂ) * I))
    rw [(hrep w hw).symm] at htot
    refine htot.congr_fun fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp only [ite_true, pow_zero, mul_one, ← h0_eq]; exact (re_add_im (F 0)).symm
    · simp [hn]
  refine ⟨h0_eq, fun n hn ↦ ?_⟩
  rw [taylor_coeff_eq_of_hasSum_on_ball hsum_F n]
  simp [Nat.one_le_iff_ne_zero.mp hn]

end HerglotzMoments

/-! ### Carathéodory's sharp coefficient inequality and Harnack–Riesz estimates -/

section BoundsAndDistortion

/-- **Carathéodory's sharp coefficient inequality.** For every `F` in the Carathéodory class on
`Metric.ball 0 1` and every `1 ≤ n`, `‖F^{(n)}(0) / n!‖ ≤ 2 * (F 0).re`. -/
theorem IsCaratheodoryOnDisc.norm_iteratedDeriv_zero_div_factorial_le {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ≤ 2 * (F 0).re := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF.1 hF.2
  obtain ⟨h0_eq, hmom⟩ := re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add μ hrep
  rw [hmom n hn, h0_eq, norm_mul, norm_ofNat]
  gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [Circle.norm_coe])

/-- **Carathéodory's sharp coefficient bound on `𝒫`.** Every normalized Carathéodory function `F`
satisfies `‖F^{(n)}(0) / n!‖ ≤ 2` for all `1 ≤ n`. -/
theorem IsNormalizedCaratheodory.norm_iteratedDeriv_zero_div_factorial_le {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) {n : ℕ} (hn : 1 ≤ n) :
    ‖iteratedDeriv n F 0 / (n.factorial : ℂ)‖ ≤ 2 := by
  simpa [hF.2] using hF.1.norm_iteratedDeriv_zero_div_factorial_le hn

private lemma cayley_norm_upper_bound {u : ℂ} {r : ℝ} (hu : ‖u‖ ≤ r) (hr : r < 1) :
    ‖(1 + u) / (1 - u)‖ ≤ (1 + r) / (1 - r) := by
  have h0u : 0 ≤ ‖u‖ := norm_nonneg u
  have h1r_pos : 0 < 1 - r := by linarith
  have h1u_pos : 0 < 1 - ‖u‖ := by linarith
  have hadd : ‖1 + u‖ ≤ 1 + ‖u‖ := by simpa using norm_add_le (1 : ℂ) u
  have hsub : 1 - ‖u‖ ≤ ‖1 - u‖ := by simpa using norm_sub_norm_le (1 : ℂ) u
  rw [norm_div]
  calc ‖1 + u‖ / ‖1 - u‖
      ≤ (1 + ‖u‖) / (1 - ‖u‖) := div_le_div₀ (by linarith) hadd h1u_pos hsub
    _ ≤ (1 + r) / (1 - r) := by rw [div_le_div_iff₀ h1u_pos h1r_pos]; nlinarith

private lemma normalized_of_re_zero_pos {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hc0 : 0 < (F 0).re) :
    IsNormalizedCaratheodory (fun z ↦ (F z - (F 0).im * I) / ((F 0).re : ℂ)) := by
  refine ⟨⟨(hF.1.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
  · rw [div_ofReal_re]
    exact div_nonneg (by simpa using hF.2 z hz) hc0.le
  · dsimp only
    rw [show F 0 - ((F 0).im : ℂ) * I = ((F 0).re : ℂ) by linear_combination -(re_add_im (F 0)),
      div_self (ofReal_ne_zero.mpr hc0.ne')]

private lemma eq_im_zero_mul_I_of_re_zero_eq_zero {F : ℂ → ℂ} (hF : IsCaratheodoryOnDisc F)
    (hc0 : (F 0).re = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    F z = ((F 0).im : ℂ) * I := by
  rcases hF.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
  · linarith [hpos 0 (mem_ball_self one_pos)]
  · have hb0 : (F 0).im = b := by simpa using congrArg im (hb 0 (mem_ball_self one_pos))
    rw [hb z hz, hb0]

/-- **Harnack–Riesz modulus bound for real-normalized Carathéodory functions.** When
`(F 0).im = 0`, every `F` in `IsCaratheodoryOnDisc` satisfies
`‖F z‖ ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖))` on `Metric.ball 0 1`. -/
theorem IsCaratheodoryOnDisc.norm_le_re_zero_mul_one_add_div_one_sub {F : ℂ → ℂ}
    (hF : IsCaratheodoryOnDisc F) (him : (F 0).im = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (F 0).re * ((1 + ‖z‖) / (1 - ‖z‖)) := by
  rcases (re_zero_nonneg_of_disc hF).eq_or_lt with hc0 | hc0
  · rw [eq_im_zero_mul_I_of_re_zero_eq_zero hF hc0.symm hz, ← hc0, him]; simp
  · obtain ⟨_, _, hω_norm, hG_eq⟩ := (normalized_of_re_zero_pos hF hc0).cayleySchwarzMap_spec
    have hup := cayley_norm_upper_bound (hω_norm z hz) (mem_ball_zero_iff.mp hz)
    have hG_z : (F z - (F 0).im * I) / ((F 0).re : ℂ) = F z / ((F 0).re : ℂ) := by simp [him]
    rw [← hG_eq z hz, hG_z, norm_div, norm_real, Real.norm_of_nonneg hc0.le,
      div_le_iff₀ hc0] at hup
    linarith

/-- **Harnack–Riesz modulus bound on `𝒫`.** Every normalized Carathéodory function `F` satisfies
`‖F z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖)` on `Metric.ball 0 1`. -/
theorem IsNormalizedCaratheodory.norm_le_one_add_div_one_sub {F : ℂ → ℂ}
    (hF : IsNormalizedCaratheodory F) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖F z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
  have him : (F 0).im = 0 := by simp [hF.2]
  simpa [hF.2] using hF.1.norm_le_re_zero_mul_one_add_div_one_sub him hz

end BoundsAndDistortion

end Complex
