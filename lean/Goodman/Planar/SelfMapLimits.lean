-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.SelfMap

@[expose] public section

/-! # Comparison and limits of univalent self-maps -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- The derivative at the origin of a univalent self-map is at most one. -/
theorem IsSelfMap.le_one {c : ℝ} {w : ℂ → ℂ} (hw : IsSelfMap c w) : c ≤ 1 := by
  have h1 := Complex.norm_deriv_le_one_of_mapsTo_ball hw.differentiableOn
    (by rw [hw.map_zero]; exact hw.mapsTo.mono_right ball_subset_closedBall) one_pos
  rw [hw.deriv_zero, Complex.norm_real] at h1
  exact (le_abs_self c).trans h1

/-- A univalent self-map with derivative one is the identity of the disk. -/
theorem IsSelfMap.eqOn_id {w : ℂ → ℂ} (hw : IsSelfMap 1 w) : EqOn w id (ball 0 1) := by
  have h1 := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div hw.differentiableOn
    (by rw [hw.map_zero]; exact hw.mapsTo.mono_right ball_subset_closedBall)
    (mem_ball_self one_pos) (by simp [dslope_same, hw.deriv_zero])
  intro z hz
  rw [h1 hz]
  simp [dslope_same, hw.deriv_zero, hw.map_zero]

/-- The composition of univalent self-maps. -/
theorem IsSelfMap.comp {c d : ℝ} {v w : ℂ → ℂ} (hv : IsSelfMap c v) (hw : IsSelfMap d w) :
    IsSelfMap (c * d) (v ∘ w) := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  refine ⟨hv.differentiableOn.comp hw.differentiableOn hw.mapsTo,
    hv.injOn.comp hw.injOn hw.mapsTo, hv.mapsTo.comp hw.mapsTo,
    by rw [Function.comp_apply, hw.map_zero, hv.map_zero], ?_⟩
  have h1 : HasDerivAt v (c : ℂ) (w 0) := by
    rw [hw.map_zero, ← hv.deriv_zero]
    exact (hv.differentiableOn.differentiableAt h0).hasDerivAt
  have h2 : HasDerivAt w (d : ℂ) 0 := by
    rw [← hw.deriv_zero]
    exact (hw.differentiableOn.differentiableAt h0).hasDerivAt
  rw [(h1.comp 0 h2).deriv, Complex.ofReal_mul]

/-- If the image of `w` lies in the image of `k`, then `w` factors through `k`. -/
theorem IsSelfMap.exists_factor {c d : ℝ} {k w : ℂ → ℂ} (hk : IsSelfMap c k) (hw : IsSelfMap d w)
    (hc : 0 < c) (himg : w '' ball 0 1 ⊆ k '' ball 0 1) :
    ∃ η, IsSelfMap (d / c) η ∧ EqOn w (k ∘ η) (ball 0 1) := by
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hVo : IsOpen (k '' ball 0 1) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have h1 : HasStrictDerivAt k (deriv k u) u :=
      (hk.differentiableOn.analyticAt (isOpen_ball.mem_nhds hu)).hasStrictDerivAt
    rw [← h1.map_nhds_eq (deriv_ne_zero_of_injOn isOpen_ball hk.differentiableOn hk.injOn u hu)]
    exact image_mem_map (isOpen_ball.mem_nhds hu)
  obtain ⟨hgd, hgk, hkg, hgm⟩ :=
    differentiableOn_invFunOn_of_bijOn isOpen_ball hVo hk.differentiableOn hk.injOn.bijOn_image
  set g : ℂ → ℂ := Function.invFunOn k (ball 0 1)
  have hwV : MapsTo w (ball 0 1) (k '' ball 0 1) := fun z hz => himg ⟨z, hz, rfl⟩
  have hη0 : g (w 0) = 0 := by
    rw [hw.map_zero]
    have h1 := hgk 0 (mem_ball_self one_pos)
    rwa [hk.map_zero] at h1
  have hηd : DifferentiableOn ℂ (g ∘ w) (ball 0 1) := hgd.comp hw.differentiableOn hwV
  have heq : EqOn w (k ∘ (g ∘ w)) (ball 0 1) := fun z hz => (hkg _ (hwV hz)).symm
  refine ⟨g ∘ w, ⟨hηd, fun x hx y hy h => hw.injOn hx hy ?_, fun z hz => hgm _ (hwV hz), hη0,
    ?_⟩, heq⟩
  · rw [heq hx, heq hy]
    exact congrArg k h
  · have h1 : HasDerivAt k (c : ℂ) ((g ∘ w) 0) := by
      rw [Function.comp_apply, hη0, ← hk.deriv_zero]
      exact (hk.differentiableOn.differentiableAt h0).hasDerivAt
    have h2 := h1.comp 0 (hηd.differentiableAt h0).hasDerivAt
    have h3 : HasDerivAt w (d : ℂ) 0 := by
      rw [← hw.deriv_zero]
      exact (hw.differentiableOn.differentiableAt h0).hasDerivAt
    have h4 := h2.unique (h3.congr_of_eventuallyEq
      (heq.symm.eventuallyEq_of_mem h0))
    rw [Complex.ofReal_div, eq_div_iff (Complex.ofReal_ne_zero.2 hc.ne'), mul_comm]
    exact h4

/-- A sequence of univalent self-maps with derivatives tending to `c > 0` has a subsequence that
converges to a univalent self-map with derivative `c`. -/
theorem exists_subseq_tendsto {c : ℝ} (hc : 0 < c) {a : ℕ → ℝ} {w : ℕ → ℂ → ℂ}
    (hw : ∀ n, IsSelfMap (a n) (w n)) (ha : Tendsto a atTop (𝓝 c)) :
    ∃ (φ : ℕ → ℕ) (g : ℂ → ℂ), StrictMono φ ∧ IsSelfMap c g ∧
      TendstoLocallyUniformlyOn (fun n => w (φ n)) g atTop (ball 0 1) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  obtain ⟨φ, g, hφ, hgd, hgb, hlim⟩ := montel_subseq isOpen_ball zero_le_one w
    (fun n => (hw n).differentiableOn)
    (fun n z hz => (mem_ball_zero_iff.1 ((hw n).mapsTo hz)).le)
  have hg0 : g 0 = 0 := by
    have h1 := hlim.tendsto_at h0
    simp only [(hw _).map_zero] at h1
    exact (tendsto_nhds_unique h1 tendsto_const_nhds)
  have hg1 : deriv g 0 = (c : ℂ) := by
    have h1 := (hlim.deriv (Eventually.of_forall fun n => (hw (φ n)).differentiableOn)
      isOpen_ball).tendsto_at h0
    simp only [Function.comp_apply, (hw _).deriv_zero] at h1
    exact tendsto_nhds_unique h1
      ((Complex.continuous_ofReal.tendsto c).comp (ha.comp hφ.tendsto_atTop))
  have hnc : ∃ z₁ ∈ ball (0 : ℂ) 1, ∃ z₂ ∈ ball (0 : ℂ) 1, g z₁ ≠ g z₂ := by
    by_contra h
    push Not at h
    have h1 : g =ᶠ[𝓝 0] fun _ => g 0 := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using h z hz 0 h0
    rw [h1.deriv_eq, deriv_const] at hg1
    exact hc.ne' (Complex.ofReal_eq_zero.1 hg1.symm)
  refine ⟨φ, g, hφ, ⟨hgd, hurwitz_injOn isOpen_ball (convex_ball 0 1).isPreconnected _ g
    (fun n => (hw (φ n)).differentiableOn) (fun n => (hw (φ n)).injOn) hlim hnc, ?_, hg0, hg1⟩,
    hlim⟩
  intro z hz
  rw [mem_ball_zero_iff]
  refine lt_of_le_of_ne (hgb z hz) fun h => ?_
  have hmax : IsMaxOn (norm ∘ g) (ball 0 1) z := fun u hu => by
    simp only [Function.comp_apply, mem_setOf_eq, h]
    exact hgb u hu
  have h1 := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn (convex_ball (0 : ℂ) 1).isPreconnected
    isOpen_ball hgd hz hmax h0
  simp [hg0, h] at h1

/-- An image that lies in the images of all maps of a sequence lies in the image of a limit map. -/
theorem exists_limit_superordinate {c d : ℝ} (hc : 0 < c) (hd : 0 < d) {a : ℕ → ℝ}
    {k : ℕ → ℂ → ℂ} {w : ℂ → ℂ} (hw : IsSelfMap d w) (hk : ∀ n, IsSelfMap (a n) (k n))
    (ha0 : ∀ n, 0 < a n) (ha : Tendsto a atTop (𝓝 c))
    (himg : ∀ n, w '' ball 0 1 ⊆ k n '' ball 0 1) :
    ∃ g, IsSelfMap c g ∧ w '' ball 0 1 ⊆ g '' ball 0 1 := by
  have hfac : ∀ n, ∃ η, IsSelfMap (d / a n) η ∧ EqOn w (k n ∘ η) (ball 0 1) := fun n =>
    (hk n).exists_factor hw (ha0 n) (himg n)
  choose η hη hwη using hfac
  obtain ⟨φ₁, g, hφ₁, hg, hlim₁⟩ := exists_subseq_tendsto hc hk ha
  obtain ⟨φ₂, θ, hφ₂, hθ, hlim₂⟩ := exists_subseq_tendsto (c := d / c) (div_pos hd hc)
    (a := fun n => d / a (φ₁ n)) (w := fun n => η (φ₁ n)) (fun n => hη (φ₁ n))
    (tendsto_const_nhds.div (ha.comp hφ₁.tendsto_atTop) hc.ne')
  refine ⟨g, hg, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨θ z, hθ.mapsTo hz, ?_⟩
  have hθz : θ z ∈ ball (0 : ℂ) 1 := hθ.mapsTo hz
  have hlim₃ : TendstoLocallyUniformlyOn (fun n => k (φ₁ (φ₂ n))) g atTop (ball 0 1) := by
    intro u hu x hx
    obtain ⟨t, ht, h1⟩ := hlim₁ u hu x hx
    exact ⟨t, ht, hφ₂.tendsto_atTop.eventually h1⟩
  have h1 : Tendsto (fun n => η (φ₁ (φ₂ n)) z) atTop (𝓝[ball 0 1] (θ z)) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim₂.tendsto_at hz,
      Eventually.of_forall fun n => (hη _).mapsTo hz⟩
  have h2 := hlim₃.tendsto_comp
    (hg.differentiableOn.continuousOn.continuousWithinAt hθz) hθz h1
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr fun n => ?_)
  exact hwη _ hz

end Goodman.Planar
