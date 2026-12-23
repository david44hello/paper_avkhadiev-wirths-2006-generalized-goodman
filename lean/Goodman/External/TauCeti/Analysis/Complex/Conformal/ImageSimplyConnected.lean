/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Complex/Conformal/ImageSimplyConnected.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-! # Images of open simply connected sets under injective holomorphic maps -/

public section

namespace TauCeti

open Complex Set Filter Topology

variable {Ω : Set ℂ} {g : ℂ → ℂ}

/-- **The image of an open set under an injective holomorphic map is open.** No connectivity
hypothesis on `Ω` is needed. -/
theorem isOpen_image_of_differentiableOn_of_injOn (hΩo : IsOpen Ω)
    (hgd : DifferentiableOn ℂ g Ω) (hgi : InjOn g Ω) : IsOpen (g '' Ω) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hz, rfl⟩
  have hΩz : Ω ∈ 𝓝 z := hΩo.mem_nhds hz
  rcases (hgd.analyticAt hΩz).eventually_constant_or_nhds_le_map_nhds with hconst | hle
  · -- `g` cannot be constant near `z`: injectivity would make `z` an isolated point of `ℂ`.
    obtain ⟨w, ⟨hgw, hw⟩, hwz⟩ := ((hconst.and hΩz).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {z}ᶜ)) |>.exists
    exact absurd (hgi hw hz hgw) hwz
  · exact hle (image_mem_map hΩz)

end TauCeti
