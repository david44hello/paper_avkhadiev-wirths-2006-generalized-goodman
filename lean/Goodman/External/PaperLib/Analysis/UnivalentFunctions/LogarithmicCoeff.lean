-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/UnivalentFunctions/LogarithmicCoeff.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.PaperLib.Analysis.UnivalentFunctions.Subordination
import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import Goodman.External.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import Goodman.External.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import Goodman.External.PaperLib.Analysis.Complex.PositiveRealPart
public import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Goodman.External.TauCeti.Analysis.Analytic.OfScalars
public import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Analytic Convex Classes, Ma–Minda Realization, and Logarithmic Coefficients -/

public section

open Filter Metric Set Topology
open scoped Interval Real

namespace Complex

/-! ### Private holomorphic logarithm helper on a disc -/

private lemma exists_holomorphic_log_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = Complex.log (g 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (L z) = g z := by
  obtain ⟨H, hH⟩ := ((hg.deriv isOpen_ball).div hg hne).isExactOn_ball
  let L : ℂ → ℂ := fun z ↦ H z - H 0 + Complex.log (g 0)
  have hL : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt L (deriv g z / g z) z :=
    fun z hz ↦ ((hH z hz).sub_const (H 0)).add_const (Complex.log (g 0))
  have hL0 : L 0 = Complex.log (g 0) := by simp [L]
  let k : ℂ → ℂ := fun z ↦ g z * Complex.exp (-L z)
  have hk : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt k 0 z := fun z hz ↦
    (((hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).mul
      (hL z hz).neg.cexp).congr_deriv (by have := hne z hz; field_simp [this]; ring)
  have hk0 : k 0 = 1 := by
    have hg0 := hne 0 (mem_ball_self hr)
    simp only [k, hL0, Complex.exp_neg, Complex.exp_log hg0, mul_inv_cancel₀ hg0]
  refine ⟨L, fun z hz ↦ (hL z hz).differentiableAt.differentiableWithinAt, hL0, hL, fun z hz ↦ ?_⟩
  have hkz : g z * Complex.exp (-L z) = 1 := (isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun w hw ↦ (hk w hw).differentiableAt.differentiableWithinAt)
    (fun w hw ↦ (hk w hw).deriv) hz (mem_ball_self hr)).trans hk0
  rw [← one_mul (Complex.exp (L z)), ← hkz, mul_assoc, ← Complex.exp_add, neg_add_cancel,
    Complex.exp_zero, mul_one]

/-! ### Pillar 3: Logarithmic and inverse logarithmic coefficients $\gamma_n, \Gamma_n$ -/

section LogarithmicCoeff

/-- The `n`-th logarithmic coefficient $\gamma_n(f)$: the `n`-th Taylor coefficient at `0` of
`z ↦ (1 / 2) * Complex.log (dslope f 0 z)`. -/
noncomputable def logCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ :=
  iteratedDeriv n (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 / (n.factorial : ℂ)

/-- Definitional formula for `Complex.logCoeff`. -/
theorem logCoeff_def (f : ℂ → ℂ) (n : ℕ) :
    logCoeff f n =
      iteratedDeriv n (fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) 0 / (n.factorial : ℂ) := by
  rw [logCoeff]

private lemma exists_holomorphic_half_log_dslope_on_ball {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DifferentiableOn ℂ g (Metric.ball 0 r)) (hg0 : g 0 = 0) (hg' : deriv g 0 = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) r, z ≠ 0 → g z ≠ 0) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 r) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, Complex.exp (2 * L z) = dslope g 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ logCoeff g n * z ^ n) (L z) := by
  have h0 : Metric.ball (0 : ℂ) r ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self hr)
  have hq_ne : ∀ z ∈ Metric.ball (0 : ℂ) r, dslope g 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [dslope_same, hg']
    · rw [dslope_of_ne _ hz0, slope_def_field, hg0, sub_zero, sub_zero]
      exact div_ne_zero (hne z hz hz0) hz0
  obtain ⟨H, hH, hH0, _, hH_exp⟩ := exists_holomorphic_log_on_ball hr
    ((_root_.Complex.differentiableOn_dslope h0).mpr hg) hq_ne
  rw [dslope_same, hg', Complex.log_one] at hH0
  let L : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * H z
  have hL_diff : DifferentiableOn ℂ L (Metric.ball 0 r) :=
    (differentiableOn_const (1 / 2 : ℂ)).mul hH
  have hL_ev : L =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (1 / 2 : ℂ) * Complex.log (dslope g 0 z) := by
    have him : ∀ᶠ z in 𝓝 (0 : ℂ), (H z).im ∈ Ioo (-Real.pi) Real.pi :=
      (Complex.continuous_im.continuousAt.comp (hH.differentiableAt h0).continuousAt).eventually
        (isOpen_Ioo.mem_nhds ⟨by simp [hH0, Real.pi_pos], by simp [hH0, Real.pi_pos]⟩)
    filter_upwards [h0, him] with z hz hI
    dsimp only [L]; rw [← hH_exp z hz, Complex.log_exp hI.1 hI.2.le]
  refine ⟨L, hL_diff, by simp [L, hH0],
    fun z hz ↦ by rw [show 2 * L z = H z by dsimp [L]; ring, hH_exp z hz],
    fun z hz ↦ (Complex.hasSum_taylorSeries_on_ball hL_diff hz).congr_fun fun n ↦ ?_⟩
  rw [logCoeff_def, ← hL_ev.iteratedDeriv_eq n]; simp only [sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

/-- **Global holomorphic half-logarithm for schlicht functions.** Every `f ∈ Complex.IsSchlicht`
has a holomorphic `L` on `Metric.ball (0 : ℂ) 1` with `L 0 = 0`, `exp (2 * L z) = dslope f 0 z`,
and convergent power series `L z = ∑' n, logCoeff f n * z ^ n`. -/
theorem IsSchlicht.exists_holomorphic_half_log_dslope {f : ℂ → ℂ} (hf : IsSchlicht f) :
    ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (Metric.ball 0 1) ∧ L 0 = 0 ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, Complex.exp (2 * L z) = dslope f 0 z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ logCoeff f n * z ^ n) (L z) :=
  exists_holomorphic_half_log_dslope_on_ball one_pos hf.differentiableOn hf.map_zero hf.deriv_zero
    fun _ hz hz0 hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) (hfz.trans hf.map_zero.symm))

end LogarithmicCoeff

end Complex
