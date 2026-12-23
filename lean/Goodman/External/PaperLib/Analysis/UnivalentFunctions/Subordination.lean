-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/UnivalentFunctions/Subordination.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.PaperLib.Analysis.Complex.PositiveRealPart
public import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
import Goodman.External.TauCeti.Analysis.Complex.Conformal.Inverse.Function
public import Goodman.External.TauCeti.Analysis.Complex.Conformal.Moebius
public import Goodman.External.TauCeti.Analysis.Complex.Conformal.PseudoHyperbolic

/-! # Normalized Analytic Functions, Lindelöf Subordination, and Carathéodory Fekete–Szegö Bounds -/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal

namespace Complex

/-! ### Normalized analytic class $\mathcal{A}$ -/

section NormalizedAnalytic

/-- The normalized analytic class $\mathcal{A}$ on `Metric.ball (0 : ℂ) 1`: functions complex
differentiable on $B(0, 1)$ with $f(0) = 0$ and $f'(0) = 1$. -/
def IsNormalizedAnalytic (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional characterization of `Complex.IsNormalizedAnalytic`. -/
@[simp, grind =]
theorem isNormalizedAnalytic_iff {f : ℂ → ℂ} :
    IsNormalizedAnalytic f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 :=
  Iff.rfl

/-- Every function in `Complex.IsNormalizedAnalytic` vanishes at `0`. -/
theorem IsNormalizedAnalytic.map_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) : f 0 = 0 := hf.2.1

/-- For `IsNormalizedAnalytic f`, every `z : ℂ` satisfies `f z = z * dslope f 0 z`. -/
theorem IsNormalizedAnalytic.eq_mul_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (z : ℂ) :
    f z = z * dslope f 0 z := by
  have h := sub_smul_dslope f 0 z
  rw [sub_zero, smul_eq_mul, hf.map_zero, sub_zero] at h
  exact h.symm

/-- A function belongs to the normalized schlicht class `Complex.IsSchlicht` if and only if it
belongs to `Complex.IsNormalizedAnalytic` and is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem isSchlicht_iff_isNormalizedAnalytic_and_injOn {f : ℂ → ℂ} :
    IsSchlicht f ↔ IsNormalizedAnalytic f ∧ Set.InjOn f (Metric.ball 0 1) := by
  rw [isSchlicht_iff, isNormalizedAnalytic_iff]
  tauto

/-- Every normalized schlicht function belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsSchlicht.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsSchlicht f) :
    IsNormalizedAnalytic f :=
  (isSchlicht_iff_isNormalizedAnalytic_and_injOn.mp hf).1

end NormalizedAnalytic

/-! ### Schwarz class $\Omega$ and Lindelöf subordination $f \prec g$ -/

section SchwarzAndSubordination

/-- The Schwarz class $\Omega$ on `Metric.ball (0 : ℂ) 1`: holomorphic self-maps of
`Metric.ball (0 : ℂ) 1` fixing the origin. -/
def IsSchwarzMap (ω : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ ω (Metric.ball 0 1) ∧ Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) ∧
    ω 0 = 0

/-- Every Schwarz map is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.differentiableOn {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    DifferentiableOn ℂ ω (Metric.ball 0 1) := hω.1

/-- Every Schwarz map sends `Metric.ball (0 : ℂ) 1` into itself. -/
theorem IsSchwarzMap.mapsTo {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) :
    Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := hω.2.1

/-- Every Schwarz map fixes the origin. -/
theorem IsSchwarzMap.map_zero {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) : ω 0 = 0 := hω.2.2

/-- Schwarz lemma bound: every Schwarz map satisfies `‖ω z‖ ≤ ‖z‖` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.norm_le_norm {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖ω z‖ ≤ ‖z‖ :=
  norm_le_norm_of_mapsTo_ball hω.differentiableOn (hω.mapsTo.mono_right ball_subset_closedBall)
    hω.map_zero (mem_ball_zero_iff.mp hz)

/-- Schwarz lemma bound for the difference quotient: every Schwarz map satisfies
`‖dslope ω 0 z‖ ≤ 1` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchwarzMap.norm_dslope_le_one {ω : ℂ → ℂ} (hω : IsSchwarzMap ω) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ‖dslope ω 0 z‖ ≤ 1 := by
  have hmaps : Set.MapsTo ω (Metric.ball 0 1) (Metric.closedBall (ω 0) 1) := by
    rw [hω.map_zero]
    exact hω.mapsTo.mono_right ball_subset_closedBall
  simpa using norm_dslope_le_div_of_mapsTo_ball hω.differentiableOn hmaps hz

/-- Lindelöf subordination $f \prec g$ on `Metric.ball (0 : ℂ) 1`: there exists a Schwarz map
`ω` such that `f z = g (ω z)` for all `z ∈ Metric.ball (0 : ℂ) 1`. -/
def IsSubordinate (f g : ℂ → ℂ) : Prop :=
  ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ Set.EqOn f (g ∘ ω) (Metric.ball 0 1)

/-- Definitional characterization of `Complex.IsSubordinate`. -/
@[simp, grind =]
theorem isSubordinate_iff {f g : ℂ → ℂ} :
    IsSubordinate f g ↔ ∃ ω : ℂ → ℂ, IsSchwarzMap ω ∧ Set.EqOn f (g ∘ ω) (Metric.ball 0 1) :=
  Iff.rfl

/-- **Univalent subordination criterion.** If `f` and `g` are holomorphic on
`Metric.ball (0 : ℂ) 1`, `g` is injective on `Metric.ball (0 : ℂ) 1`, `f 0 = g 0`, and
`f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1`, then `IsSubordinate f g`. -/
theorem isSubordinate_of_injOn {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hinj : Set.InjOn g (Metric.ball 0 1))
    (h0 : f 0 = g 0) (hsub : f '' Metric.ball 0 1 ⊆ g '' Metric.ball 0 1) :
    IsSubordinate f g := by
  refine ⟨Function.invFunOn g (Metric.ball 0 1) ∘ f, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact (hg.invFunOn isOpen_ball hinj).comp hf fun z hz ↦ hsub ⟨z, hz, rfl⟩
  · intro z hz
    exact Function.invFunOn_mem (hsub ⟨z, hz, rfl⟩)
  · rw [Function.comp_apply, h0]
    exact hinj.leftInvOn_invFunOn (mem_ball_self one_pos)
  · intro z hz
    rw [Function.comp_apply, Function.comp_apply]
    exact (Function.invFunOn_eq (hsub ⟨z, hz, rfl⟩)).symm

end SchwarzAndSubordination

/-! ### Probability-measure Herglotz representation, circle moments, and Fekete–Szegö bounds -/

section HerglotzAndFeketeSzego

/-- **Probability-measure Herglotz representation on $\mathcal{P}$.** Every normalized Carathéodory
function `p` agrees on `Metric.ball (0 : ℂ) 1` with `μ.herglotzTransform` for some probability
measure `μ` on `Circle`. -/
theorem exists_isProbabilityMeasure_herglotzTransform_eq {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) :
    ∃ μ : Measure Circle, IsProbabilityMeasure μ ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := by
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff] at hp
  obtain ⟨⟨hdiff, hre⟩, hp0⟩ := hp
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hdiff hre
  have him0 : (p 0).im = 0 := by rw [hp0, one_im]
  have hrep' : ∀ z ∈ Metric.ball (0 : ℂ) 1, p z = μ.herglotzTransform z := fun z hz ↦ by
    simpa [him0] using hrep z hz
  have hmass_real : μ.real Set.univ = 1 := by
    have h0 := congrArg re (hrep' 0 (mem_ball_self one_pos))
    simpa [hp0, Measure.herglotzTransform_zero] using h0.symm
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    rw [← ENNReal.ofReal_one, ← hmass_real, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
  exact ⟨μ, hprob, hrep'⟩

/-- The `n`-th trigonometric (conjugate) moment `∫ ζ : Circle, (conj ζ) ^ n ∂μ` of a measure `μ`
on the unit circle. -/
noncomputable def circleMoment (μ : Measure Circle) (n : ℕ) : ℂ :=
  ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ

/-- Definitional formula for `Complex.circleMoment`. -/
theorem circleMoment_def (μ : Measure Circle) (n : ℕ) :
    circleMoment μ n = ∫ ζ : Circle, (starRingEnd ℂ (ζ : ℂ)) ^ n ∂μ := by
  rw [circleMoment]

/-- For every finite measure `μ` on `Circle` and every `1 ≤ n`, the `n`-th Taylor coefficient of
`μ.herglotzTransform` at `0` equals `2 * circleMoment μ n`. -/
theorem iteratedDeriv_herglotzTransform_zero_div_factorial (μ : Measure Circle) [IsFiniteMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) :
    iteratedDeriv n μ.herglotzTransform 0 / (n.factorial : ℂ) = 2 * circleMoment μ n := by
  have hrep : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      μ.herglotzTransform w = μ.herglotzTransform w + (μ.herglotzTransform 0).im * I :=
    fun _ _ ↦ by simp [Measure.herglotzTransform_zero]
  have hmom := (re_zero_and_taylorCoeff_eq_of_eq_herglotzTransform_add μ hrep).2 n hn
  rwa [← circleMoment_def] at hmom

end HerglotzAndFeketeSzego

end Complex
