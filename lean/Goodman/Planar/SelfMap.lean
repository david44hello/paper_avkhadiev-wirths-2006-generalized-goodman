-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.NoHoles

@[expose] public section

/-! # Univalent self-maps of the unit disk that fix the origin -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- `w` is a univalent map of the unit disk into itself with `w 0 = 0` and derivative `c` at `0`. -/
structure IsSelfMap (c : ℝ) (w : ℂ → ℂ) : Prop where
  differentiableOn : DifferentiableOn ℂ w (ball 0 1)
  injOn : InjOn w (ball 0 1)
  mapsTo : MapsTo w (ball 0 1) (ball 0 1)
  map_zero : w 0 = 0
  deriv_zero : deriv w 0 = (c : ℂ)

end Goodman.Planar
