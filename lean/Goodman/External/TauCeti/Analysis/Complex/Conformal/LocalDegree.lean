/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Complex/Conformal/LocalDegree.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.Planar.RiemannMapping

/-! # The open-mapping degree -/

public section

open Complex Metric Filter Topology

namespace TauCeti

/-- **The derivative of a holomorphic injection of an open set vanishes nowhere on it.** -/
theorem deriv_ne_zero_of_injOn {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU : IsOpen U) (hinj : Set.InjOn f U) {z : ℂ}
    (hz : z ∈ U) :
    deriv f z ≠ 0 :=
  Goodman.Planar.deriv_ne_zero_of_injOn hU hf hinj z hz

end TauCeti
