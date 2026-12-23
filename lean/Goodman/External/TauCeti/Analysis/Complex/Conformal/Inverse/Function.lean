/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Complex/Conformal/Inverse/Function.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Goodman.External.TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
public import Goodman.External.TauCeti.Analysis.Complex.Conformal.LocalDegree

/-! # Holomorphic inverse functions -/

public section

namespace TauCeti

open Complex Filter Function Set
open scoped Topology

/--
The inverse of a holomorphic injection on an open set is holomorphic on its image.

The inverse is `Function.invFunOn f U`, which chooses the unique preimage lying in `U`. No global
injectivity of `f` outside `U` is required.
-/
theorem _root_.DifferentiableOn.invFunOn {f : ℂ → ℂ} {U : Set ℂ} (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) (hinj : InjOn f U) :
    DifferentiableOn ℂ (Function.invFunOn f U) (f '' U) := by
  rintro _ ⟨z, hz, rfl⟩
  have hfz : AnalyticAt ℂ f z := hf.analyticAt (hU.mem_nhds hz)
  have hderiv : deriv f z ≠ 0 := deriv_ne_zero_of_injOn hf hU hinj hz
  have hleft : (Function.invFunOn f U ∘ f) =ᶠ[𝓝 z] id := by
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hinj.leftInvOn_invFunOn hw
  have hcomp : AnalyticAt ℂ (Function.invFunOn f U ∘ f) z :=
    analyticAt_id.congr hleft.symm
  exact ((analyticAt_comp_iff_of_deriv_ne_zero hfz hderiv).mp hcomp).differentiableAt
    |>.differentiableWithinAt

/-- **The derivative of the holomorphic inverse.** At `f z₀`, the inverse `Function.invFunOn f U`
of a holomorphic injection `f` of the open set `U` has derivative `(deriv f z₀)⁻¹`, by
`HasDerivAt.of_local_left_inverse` applied to the right-inverse relation
`f (invFunOn f U w) = w` on the open image `f '' U`. -/
theorem hasDerivAt_invFunOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : InjOn f U) {z₀ : ℂ}
    (hz₀ : z₀ ∈ U) :
    HasDerivAt (Function.invFunOn f U) (deriv f z₀)⁻¹ (f z₀) := by
  have hΩ : IsOpen (f '' U) := isOpen_image_of_differentiableOn_of_injOn hU hf hinj
  have hp : f z₀ ∈ f '' U := mem_image_of_mem f hz₀
  have hgcont : ContinuousAt (Function.invFunOn f U) (f z₀) :=
    ((DifferentiableOn.invFunOn hf hU hinj).differentiableAt
      (hΩ.mem_nhds hp)).continuousAt
  have hgz : Function.invFunOn f U (f z₀) = z₀ := hinj.leftInvOn_invFunOn hz₀
  have hfz : HasDerivAt f (deriv f z₀) (Function.invFunOn f U (f z₀)) := by
    rw [hgz]; exact (hf.differentiableAt (hU.mem_nhds hz₀)).hasDerivAt
  have hd0 : deriv f z₀ ≠ 0 := deriv_ne_zero_of_injOn hf hU hinj hz₀
  have hfg : ∀ᶠ y in 𝓝 (f z₀), f (Function.invFunOn f U y) = y :=
    Filter.eventually_of_mem (hΩ.mem_nhds hp) fun w hw => Function.invFunOn_eq hw
  exact HasDerivAt.of_local_left_inverse hgcont hfz hd0 hfg

end TauCeti
