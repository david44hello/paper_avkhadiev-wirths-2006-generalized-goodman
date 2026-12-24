-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Paper.Geometry
public import Goodman.ChartInvariance

@[expose] public section

/-! # The conformal radius and the pole parameter are well defined -/

noncomputable section
open Set
namespace Goodman

/-- A proper simply connected plane domain is a target domain on the sphere. -/
theorem IsSource.isTarget_planeDomain {Ω : Set ℂ} (hΩ : IsSource Ω) : IsTarget (planeDomain Ω) := by
  obtain ⟨hopen, hs, hne⟩ := hΩ
  obtain ⟨a, ha⟩ := (ne_univ_iff_exists_notMem Ω).1 hne
  have hemb := OnePoint.isOpenEmbedding_coe (X := ℂ)
  refine ⟨hemb.isOpenMap _ hopen, ?_, OnePoint.infty, (a : Sphere), ?_, ?_,
    (OnePoint.coe_ne_infty a).symm⟩
  · have := hs.simplyConnectedSpace
    exact (hemb.isEmbedding.homeomorphImage Ω).symm.toHomotopyEquiv.simplyConnectedSpace
  · rintro ⟨z, -, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · rintro ⟨z, hz, h⟩
    exact ha (OnePoint.coe_injective h ▸ hz)

/-- The conformal radius and the pole parameter are well defined: every target has a centered
chart at each of its finite points, every such chart gives the same two numbers, the radius is
positive, and the pole parameter lies strictly between `0` and `1` if the target contains infinity.
A source domain is a target, too, so its radius has the same meaning. -/
theorem radius_poleParam_wellDefined :
    (∀ U : Set Sphere, IsTarget U → ∀ w : ℂ, (w : Sphere) ∈ U →
      Nonempty (CenteredChart U w) ∧ ∀ c : CenteredChart U w,
        radius U w = ‖deriv (finitePart ∘ c.forward) 0‖ ∧ 0 < radius U w ∧
        (OnePoint.infty ∈ U → poleParam U w = ‖c.inverse OnePoint.infty‖ ∧
          0 < poleParam U w ∧ poleParam U w < 1)) ∧
    ∀ Ω : Set ℂ, IsSource Ω → IsTarget (planeDomain Ω) :=
  ⟨fun U hU w hw => ⟨riemannMapping_of_planarRiemannMapping planarRiemannMapping U hU w hw,
    fun c => ⟨c.radius_eq, c.radius_pos, fun hi =>
      ⟨c.poleParam_eq hi, (c.poleParam_mem_Ioo hi).1, (c.poleParam_mem_Ioo hi).2⟩⟩⟩,
    fun _ hΩ => hΩ.isTarget_planeDomain⟩

end Goodman
