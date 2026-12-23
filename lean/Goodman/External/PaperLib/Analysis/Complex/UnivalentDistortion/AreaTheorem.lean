-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/Complex/UnivalentDistortion/AreaTheorem.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Normalized Univalent Maps, Koebe Rotations, and Gronwall's Area Theorem -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Normalized schlicht functions, Koebe rotations, and exterior schlicht expansions -/

/-- Normalized univalent (*schlicht*) class $\mathcal{S}$ on `Metric.ball (0 : ℂ) 1`: holomorphic
and injective on $B(0, 1)$ with $f(0) = 0$ and $f'(0) = 1$. -/
def IsSchlicht (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1

/-- Definitional characterization of `Complex.IsSchlicht`. -/
@[simp, grind =] theorem isSchlicht_iff {f : ℂ → ℂ} :
    IsSchlicht f ↔ DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.InjOn f (Metric.ball 0 1) ∧ f 0 = 0 ∧ deriv f 0 = 1 := by rfl

/-- Every normalized schlicht function is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.differentiableOn {f : ℂ → ℂ} (hf : IsSchlicht f) :
    DifferentiableOn ℂ f (Metric.ball 0 1) := hf.1

/-- Every normalized schlicht function is injective on `Metric.ball (0 : ℂ) 1`. -/
theorem IsSchlicht.injOn {f : ℂ → ℂ} (hf : IsSchlicht f) : Set.InjOn f (Metric.ball 0 1) := hf.2.1

/-- Every normalized schlicht function vanishes at `0`. -/
theorem IsSchlicht.map_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : f 0 = 0 := hf.2.2.1

/-- Every normalized schlicht function has derivative `1` at `0`. -/
theorem IsSchlicht.deriv_zero {f : ℂ → ℂ} (hf : IsSchlicht f) : deriv f 0 = 1 := hf.2.2.2

end Complex
