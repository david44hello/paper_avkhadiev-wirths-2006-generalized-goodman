-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.Gap
public import Goodman.Planar.SelfMapLimits

@[expose] public section

/-! # Small steps from a univalent self-map to the identity -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- A domain in the disk without holes that contains the origin is the image of a univalent
self-map with positive derivative. -/
theorem exists_isSelfMap_image_eq {W : Set ℂ} (hW : HasNoHoles W) (h0 : (0 : ℂ) ∈ W)
    (hsub : W ⊆ ball 0 1) : ∃ (c : ℝ) (k : ℂ → ℂ), 0 < c ∧ IsSelfMap c k ∧ k '' ball 0 1 = W := by
  have hne : W ≠ univ := by
    intro h
    have h2 : (2 : ℂ) ∈ ball (0 : ℂ) 1 := hsub (h ▸ mem_univ _)
    rw [mem_ball_zero_iff] at h2
    norm_num at h2
  obtain ⟨φ, ψ, hφ, hψ, -, hbψ, hψφ, hφψ, hφ0, hre, him⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_hasNoHoles hW) hne h0
  have hψ0 : ψ 0 = 0 := by
    have h1 := hψφ 0 h0
    rwa [hφ0] at h1
  have hφd : HasDerivAt φ (deriv φ 0) (ψ 0) := by
    rw [hψ0]
    exact (hφ.differentiableAt (hW.1.mem_nhds h0)).hasDerivAt
  have hψd : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have hprod : deriv φ 0 * deriv ψ 0 = 1 := by
    have h1 : (φ ∘ ψ) =ᶠ[𝓝 0] id := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using hφψ z hz
    have h2 := (hφd.comp 0 hψd).congr_of_eventuallyEq h1.symm
    exact h2.unique (hasDerivAt_id 0)
  have hreal : deriv φ 0 = ((deriv φ 0).re : ℂ) := Complex.ext (by simp) (by simp [him])
  refine ⟨((deriv φ 0).re)⁻¹, ψ, inv_pos.2 hre,
    ⟨hψ, hbψ.injOn, hbψ.mapsTo.mono_right hsub, hψ0, ?_⟩, hbψ.image_eq⟩
  rw [Complex.ofReal_inv, ← hreal]
  exact eq_inv_of_mul_eq_one_right hprod

/-- A univalent self-map that is not onto has a univalent self-map strictly above it whose
derivative is strictly between. -/
theorem IsSelfMap.exists_strictly_between {c : ℝ} {w : ℂ → ℂ} (hw : IsSelfMap c w) (hc : 0 < c)
    (hc1 : c < 1) : ∃ (d : ℝ) (k : ℂ → ℂ), c < d ∧ d < 1 ∧ IsSelfMap d k ∧
      w '' ball 0 1 ⊆ k '' ball 0 1 := by
  have hns : ∃ a ∈ ball (0 : ℂ) 1, a ∉ w '' ball 0 1 := by
    by_contra h
    push Not at h
    have hid : IsSelfMap 1 id :=
      ⟨differentiableOn_id, injOn_id _, mapsTo_id _, rfl, by simp⟩
    obtain ⟨η, hη, -⟩ := hw.exists_factor hid hc (by rw [image_id]; exact fun a ha => h a ha)
    have h1 := hη.le_one
    rw [div_le_one hc] at h1
    linarith
  obtain ⟨W, hWo, hWc, hWcc, hwW, hWb, ⟨a, haW, ha⟩, ⟨b, hb, hbW⟩⟩ := exists_between hw hns
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h0W : (0 : ℂ) ∈ W := hwW ⟨0, h0, hw.map_zero⟩
  obtain ⟨d, k, hd, hk, hkW⟩ := exists_isSelfMap_image_eq
    (hasNoHoles_of_isConnected_compl hWo hWc (isBounded_ball.subset hWb) hWcc) h0W hWb
  have himg : w '' ball 0 1 ⊆ k '' ball 0 1 := by rwa [hkW]
  obtain ⟨η, hη, hwη⟩ := hk.exists_factor hw hd himg
  have hcd : c ≤ d := (div_le_one hd).1 hη.le_one
  refine ⟨d, k, lt_of_le_of_ne hcd ?_, lt_of_le_of_ne hk.le_one ?_, hk, himg⟩
  · intro h
    rw [h, div_self hd.ne'] at hη
    apply ha
    rw [← hkW] at haW
    obtain ⟨z, hz, rfl⟩ := haW
    exact ⟨z, hz, by rw [hwη hz, Function.comp_apply, hη.eqOn_id hz, id]⟩
  · intro h
    rw [h] at hk
    apply hbW
    rw [← hkW]
    exact ⟨b, hb, hk.eqOn_id hb⟩

/-- Above a univalent self-map with derivative less than one there are univalent self-maps whose
derivative is larger by as little as we like. -/
theorem IsSelfMap.exists_small_step {c : ℝ} {w : ℂ → ℂ} (hw : IsSelfMap c w) (hc : 0 < c)
    (hc1 : c < 1) {ε : ℝ} (hε : 0 < ε) : ∃ (d : ℝ) (k : ℂ → ℂ), c < d ∧ d < c + ε ∧
      IsSelfMap d k ∧ w '' ball 0 1 ⊆ k '' ball 0 1 := by
  set A : Set ℝ := {d | c < d ∧ ∃ k, IsSelfMap d k ∧ w '' ball 0 1 ⊆ k '' ball 0 1} with hA
  have h1A : (1 : ℝ) ∈ A := by
    refine ⟨hc1, id, ⟨differentiableOn_id, injOn_id _, mapsTo_id _, rfl, by simp⟩, ?_⟩
    rw [image_id]
    exact hw.mapsTo.image_subset
  have hbdd : BddBelow A := ⟨c, fun d hd => hd.1.le⟩
  by_cases hm : sInf A < c + ε
  · obtain ⟨d, ⟨hcd, k, hk, himg⟩, hd⟩ := exists_lt_of_csInf_lt ⟨1, h1A⟩ hm
    exact ⟨d, k, hcd, hd, hk, himg⟩
  exfalso
  push Not at hm
  set m : ℝ := sInf A with hmdef
  have hcm : c < m := by linarith
  have hm0 : 0 < m := hc.trans hcm
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sInf ⟨1, h1A⟩ hbdd
  choose hcu k hk himg using huA
  obtain ⟨g, hg, hwg⟩ := exists_limit_superordinate hm0 hc hw hk (fun n => hc.trans (hcu n)) hu himg
  obtain ⟨η, hη, hwη⟩ := hg.exists_factor hw hm0 hwg
  obtain ⟨e, v, he, he1, hv, hηv⟩ := hη.exists_strictly_between (div_pos hc hm0)
    ((div_lt_one hm0).2 hcm)
  have hmem : m * e ∈ A := by
    refine ⟨?_, g ∘ v, hg.comp hv, ?_⟩
    · rw [div_lt_iff₀ hm0] at he
      linarith
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨y, hy, hyz⟩ := hηv ⟨z, hz, rfl⟩
      exact ⟨y, hy, by rw [hwη hz, Function.comp_apply, Function.comp_apply, hyz]⟩
  have h2 : m ≤ m * e := csInf_le hbdd hmem
  nlinarith

/-- **Chain principle.** Let `F c w` be continuous along convergent sequences of univalent
self-maps, and let it lose at most a quadratic amount in a step to a larger image. Then its value
at any univalent self-map is at most its value at the identity. -/
theorem chain_principle (F : ℝ → (ℂ → ℂ) → ℝ) {c₀ : ℝ} (h₀ : 0 < c₀)
    (hcont : ∀ (a : ℕ → ℝ) (w : ℕ → ℂ → ℂ) (c : ℝ) (g : ℂ → ℂ), c₀ ≤ c →
      (∀ n, IsSelfMap (a n) (w n)) → IsSelfMap c g → Tendsto a atTop (𝓝 c) →
      TendstoLocallyUniformlyOn w g atTop (ball 0 1) →
      Tendsto (fun n => F (a n) (w n)) atTop (𝓝 (F c g)))
    (hstep : ∃ M δ : ℝ, 0 ≤ M ∧ 0 < δ ∧ ∀ (c d : ℝ) (w k : ℂ → ℂ), c₀ ≤ c → c < d → d - c ≤ δ →
      IsSelfMap c w → IsSelfMap d k → w '' ball 0 1 ⊆ k '' ball 0 1 →
      F c w ≤ F d k + M * (d - c) ^ 2)
    (hcongr : ∀ k, EqOn k id (ball 0 1) → F 1 k = F 1 id)
    {w : ℂ → ℂ} (hw : IsSelfMap c₀ w) : F c₀ w ≤ F 1 id := by
  have hc₁ : c₀ ≤ 1 := hw.le_one
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set A : Set ℝ := {c | c₀ ≤ c ∧ c ≤ 1 ∧ ∃ k, IsSelfMap c k ∧ F c₀ w ≤ F c k + ε * (c - c₀)}
    with hA
  have h0A : c₀ ∈ A := ⟨le_rfl, hc₁, w, hw, by simp⟩
  have hbdd : BddAbove A := ⟨1, fun c hc => hc.2.1⟩
  set s : ℝ := sSup A with hs
  have hcs : c₀ ≤ s := le_csSup hbdd h0A
  have hs1 : s ≤ 1 := csSup_le ⟨c₀, h0A⟩ fun c hc => hc.2.1
  have hs0 : 0 < s := h₀.trans_le hcs
  obtain ⟨u, -, hu, huA⟩ := exists_seq_tendsto_sSup ⟨c₀, h0A⟩ hbdd
  choose hcu hu1 k hk hFk using huA
  obtain ⟨φ, g, hφ, hg, hlim⟩ := exists_subseq_tendsto hs0 hk hu
  have hFg : F c₀ w ≤ F s g + ε * (s - c₀) := by
    have h1 := hcont (fun n => u (φ n)) (fun n => k (φ n)) s g hcs (fun n => hk (φ n)) hg
      (hu.comp hφ.tendsto_atTop) hlim
    have h2 : Tendsto (fun n => ε * (u (φ n) - c₀)) atTop (𝓝 (ε * (s - c₀))) :=
      ((hu.comp hφ.tendsto_atTop).sub_const c₀).const_mul ε
    exact ge_of_tendsto' (h1.add h2) fun n => hFk (φ n)
  rcases hs1.lt_or_eq with hlt | heq
  · exfalso
    obtain ⟨M, δ, hM, hδ, hst⟩ := hstep
    have hpos : 0 < min δ (ε / (M + 1)) := lt_min hδ (by positivity)
    obtain ⟨d, v, hsd, hd, hv, himg⟩ := hg.exists_small_step hs0 hlt hpos
    have hd1 : d - s < δ := by linarith [min_le_left δ (ε / (M + 1))]
    have hd2 : d - s < ε / (M + 1) := by linarith [min_le_right δ (ε / (M + 1))]
    have h1 := hst s d g v hcs hsd hd1.le hg hv himg
    have h2 : M * (d - s) ^ 2 ≤ ε * (d - s) := by
      have h3 : (d - s) * (M + 1) < ε := (lt_div_iff₀ (by linarith)).1 hd2
      have h4 : 0 < d - s := sub_pos.2 hsd
      nlinarith
    have hmem : d ∈ A := ⟨hcs.trans hsd.le, hv.le_one, v, hv, by nlinarith⟩
    exact absurd (le_csSup hbdd hmem) (not_le.2 hsd)
  · rw [heq] at hg hFg
    rw [hcongr g hg.eqOn_id] at hFg
    nlinarith

end Goodman.Planar
