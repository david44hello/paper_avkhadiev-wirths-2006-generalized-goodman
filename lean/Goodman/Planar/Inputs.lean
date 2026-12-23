-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.MarxStrohhacker
public import Goodman.Planar.MilinProof
public import Goodman.Planar.SimplyConnected
public import Goodman.PlaneDegree.AreaTheorem

@[expose] public section

/-! # The four classical theorems that the paper uses, all proved -/

noncomputable section

namespace Goodman

/-- **Robertson's inequality** for odd schlicht functions. -/
theorem robertson : Robertson := Planar.robertson

/-- **The case of equality** in Bieberbach's bound for the second coefficient. -/
theorem bieberbachSecondRigidity : BieberbachSecondRigidity :=
  Planar.bieberbachSecondRigidity PlaneDegree.area_theorem

/-- **The theorem of Marx and Strohhäcker** for convex univalent functions. -/
theorem marxStrohhacker : MarxStrohhacker := Planar.marxStrohhacker

/-- **The planar Riemann mapping theorem.** -/
theorem planarRiemannMapping : PlanarRiemannMapping := Planar.planarRiemannMapping

end Goodman
