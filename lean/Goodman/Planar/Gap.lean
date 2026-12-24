-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.SelfMap

@[expose] public section

/-! # A domain strictly between the image of a univalent self-map and the unit disk -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- An open connected bounded set with connected complement has no holes. -/
theorem hasNoHoles_of_isConnected_compl {W : Set ℂ} (hW : IsOpen W) (hWc : IsConnected W)
    (hb : Bornology.IsBounded W) (hc : IsPreconnected Wᶜ) : HasNoHoles W := by
  refine ⟨hW, hWc, fun V hV _ hVb hfr => ?_⟩
  by_contra hsub
  obtain ⟨a, haV, haW⟩ := not_subset.1 hsub
  have hcover : Wᶜ ⊆ V ∪ (closure V)ᶜ := by
    intro x hx
    by_cases h1 : x ∈ V
    · exact Or.inl h1
    · refine Or.inr fun h2 => hx (hfr ?_)
      rw [hV.frontier_eq]
      exact ⟨h2, h1⟩
  have hfar : (Wᶜ ∩ (closure V)ᶜ).Nonempty := by
    by_contra h
    have h1 : Wᶜ ⊆ closure V := fun x hx => by
      by_contra h2
      exact h ⟨x, hx, h2⟩
    have h2 : Bornology.IsBounded (univ : Set ℂ) := by
      rw [← union_compl_self W]
      exact hb.union (hVb.closure.subset h1)
    exact NormedSpace.unbounded_univ ℂ ℂ h2
  obtain ⟨x, -, hx1, hx2⟩ :=
    hc V (closure V)ᶜ hV isClosed_closure.isOpen_compl hcover ⟨a, haW, haV⟩ hfar
  exact hx2 (subset_closure hx1)

/-- The points whose modulus lies in a connected set of nonnegative numbers form a connected
set. -/
private theorem isPreconnected_norm_mem {I : Set ℝ} (hI : IsPreconnected I)
    (h0 : ∀ t ∈ I, 0 ≤ t) : IsPreconnected {z : ℂ | ‖z‖ ∈ I} := by
  have h1 : {z : ℂ | ‖z‖ ∈ I} =
      (fun q : ℝ × ℝ => (q.1 : ℂ) * Complex.exp (q.2 * Complex.I)) '' (I ×ˢ univ) := by
    ext z
    constructor
    · intro hz
      exact ⟨(‖z‖, Complex.arg z), ⟨hz, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I z⟩
    · rintro ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
      simp only [mem_setOf_eq, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
      rwa [Real.norm_of_nonneg (h0 t ht)]
  rw [h1]
  exact (hI.prod isPreconnected_univ).image _ (by fun_prop)

/-- A univalent self-map sends open sets to open sets. -/
theorem IsSelfMap.isOpen_image {w : ℂ → ℂ} {c : ℝ} (hw : IsSelfMap c w) {T : Set ℂ}
    (hT : IsOpen T) (hsub : T ⊆ ball 0 1) : IsOpen (w '' T) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨u, hu, rfl⟩
  have h1 : HasStrictDerivAt w (deriv w u) u :=
    (hw.differentiableOn.analyticAt (isOpen_ball.mem_nhds (hsub hu))).hasStrictDerivAt
  rw [← h1.map_nhds_eq (deriv_ne_zero_of_injOn isOpen_ball hw.differentiableOn hw.injOn u
    (hsub hu))]
  exact image_mem_map (hT.mem_nhds hu)

/-- A closed piece of the complement of a nonempty set touches the closure of the set, if the rest
of the complement is closed too. -/
private theorem inter_closure_nonempty {S A B : Set ℂ} (hS : S.Nonempty) (hA : IsClosed A)
    (hB : IsClosed B) (hdisj : Disjoint A B) (hunion : A ∪ B = Sᶜ) (hne : A.Nonempty) :
    (A ∩ closure S).Nonempty := by
  by_contra h
  have h1 : Aᶜ = closure S ∪ B := by
    ext x
    constructor
    · intro hx
      by_cases h2 : x ∈ S
      · exact Or.inl (subset_closure h2)
      · have h3 : x ∈ A ∪ B := by rw [hunion]; exact h2
        exact Or.inr (h3.resolve_left hx)
    · rintro (hx | hx) hxA
      · exact h ⟨x, hxA, hx⟩
      · exact disjoint_left.1 hdisj hxA hx
  have h2 : IsClopen A := ⟨hA, by
    rw [← isClosed_compl_iff, h1]
    exact isClosed_closure.union hB⟩
  rcases isClopen_iff.1 h2 with h3 | h3
  · exact hne.ne_empty h3
  · obtain ⟨x, hx⟩ := hS
    have h4 : x ∈ A ∪ B := Or.inl (h3 ▸ mem_univ x)
    rw [hunion] at h4
    exact h4 hx

/-- The omitted set of an injective continuous open image of the disk does not split into a compact
nonempty part inside the disk and a closed part that contains the outside of the disk. -/
theorem no_compact_piece {w : ℂ → ℂ} {c : ℝ} (hw : IsSelfMap c w)
    {P Q : Set ℂ} (hP : IsClosed P) (hQ : IsCompact Q) (hdisj : Disjoint P Q)
    (hunion : P ∪ Q = (w '' ball 0 1)ᶜ) (hout : (ball (0 : ℂ) 1)ᶜ ⊆ P) : Q = ∅ := by
  by_contra hQne
  have hQn : Q.Nonempty := nonempty_iff_ne_empty.2 hQne
  set S : Set ℂ := w '' ball 0 1 with hS
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hSn : S.Nonempty := ⟨w 0, 0, h0, rfl⟩
  have hSb : S ⊆ ball 0 1 := hw.mapsTo.image_subset
  have hPn : P.Nonempty := ⟨2, hout (by simp)⟩
  obtain ⟨q, hqQ, hqS⟩ := inter_closure_nonempty hSn hQ.isClosed hP hdisj.symm
    (by rw [union_comm]; exact hunion) hQn
  obtain ⟨p, hpP, hpS⟩ := inter_closure_nonempty hSn hP hQ.isClosed hdisj hunion hPn
  obtain ⟨N₁, N₂, hN₁, hN₂, hPN, hQN, hNN⟩ := normal_separation hP hQ.isClosed hdisj
  have hK : IsCompact (closedBall (0 : ℂ) 1 ∩ (N₁ ∪ N₂)ᶜ) :=
    (isCompact_closedBall _ _).inter_right (hN₁.union hN₂).isClosed_compl
  have hKS : closedBall (0 : ℂ) 1 ∩ (N₁ ∪ N₂)ᶜ ⊆ S := by
    rintro x ⟨-, hx⟩
    by_contra hxS
    have h1 : x ∈ P ∪ Q := by rw [hunion]; exact hxS
    exact hx (h1.imp (fun h => hPN h) fun h => hQN h)
  let ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hρ1 : ∀ n, ρ n < 1 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [ρ]
    linarith
  have hρmono : Monotone ρ := by
    intro m n hmn
    have h1 : (m : ℝ) ≤ n := Nat.cast_le.2 hmn
    have h2 : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    simp only [ρ]
    linarith
  have hcov : closedBall (0 : ℂ) 1 ∩ (N₁ ∪ N₂)ᶜ ⊆ ⋃ n, w '' ball 0 (ρ n) := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := hKS hx
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hz1)
    refine mem_iUnion.2 ⟨n, z, ?_, rfl⟩
    rw [mem_ball_zero_iff]
    have h1 : 1 / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    simp only [ρ]
    linarith
  obtain ⟨n, hn⟩ := hK.elim_directed_cover (fun n => w '' ball 0 (ρ n))
    (fun n => hw.isOpen_image isOpen_ball (ball_subset_ball (hρ1 n).le)) hcov
    (directed_of_isDirected_le fun m n hmn => image_mono (ball_subset_ball (hρmono hmn)))
  set r : ℝ := max (ρ n) 0 with hr
  have hr0 : 0 ≤ r := le_max_right _ _
  have hr1 : r < 1 := max_lt (hρ1 n) one_pos
  have hKr : closedBall (0 : ℂ) 1 ∩ (N₁ ∪ N₂)ᶜ ⊆ w '' ball 0 r :=
    hn.trans (image_mono (ball_subset_ball (le_max_left _ _)))
  have hring : ∀ z : ℂ, ‖z‖ ∈ Ioo r 1 → z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.2 hz.2
  have hA : IsPreconnected (w '' {z : ℂ | ‖z‖ ∈ Ioo r 1}) :=
    (isPreconnected_norm_mem isPreconnected_Ioo fun t ht => hr0.trans ht.1.le).image w
      (hw.differentiableOn.continuousOn.mono hring)
  have hAN : w '' {z : ℂ | ‖z‖ ∈ Ioo r 1} ⊆ N₁ ∪ N₂ := by
    rintro _ ⟨z, hz, rfl⟩
    by_contra h
    obtain ⟨y, hy, hyz⟩ := hKr ⟨ball_subset_closedBall (hw.mapsTo (hring z hz)), h⟩
    have h1 := hw.injOn (ball_subset_ball hr1.le hy) (hring z hz) hyz
    rw [h1, mem_ball_zero_iff] at hy
    exact absurd hy (not_lt.2 hz.1.le)
  have hhit : ∀ N : Set ℂ, IsOpen N → ∀ x ∈ N, x ∈ closure S → x ∉ S →
      (w '' {z : ℂ | ‖z‖ ∈ Ioo r 1} ∩ N).Nonempty := by
    intro N hN x hxN hxS hx
    have hsub : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
    have hC : IsClosed (w '' closedBall 0 r) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hw.differentiableOn.continuousOn.mono hsub)).isClosed
    have hxC : x ∉ w '' closedBall 0 r := fun h => hx (image_mono hsub h)
    obtain ⟨_, ⟨hyN, hyC⟩, z, hz, rfl⟩ :=
      mem_closure_iff.1 hxS _ (hN.inter hC.isOpen_compl) ⟨hxN, hxC⟩
    refine ⟨w z, ⟨z, ⟨?_, mem_ball_zero_iff.1 hz⟩, rfl⟩, hyN⟩
    by_contra h
    exact hyC ⟨z, mem_closedBall_zero_iff.2 (not_lt.1 h), rfl⟩
  have hnot : ∀ x ∈ P ∪ Q, x ∉ S := fun x hx => by rw [hunion] at hx; exact hx
  obtain ⟨x, -, hx1, hx2⟩ := hA N₁ N₂ hN₁ hN₂ hAN
    (hhit N₁ hN₁ p (hPN hpP) hpS (hnot p (Or.inl hpP)))
    (hhit N₂ hN₂ q (hQN hqQ) hqS (hnot q (Or.inr hqQ)))
  exact disjoint_left.1 hNN hx1 hx2

/-- If a univalent self-map is not onto, then there is a domain with connected complement strictly
between its image and the disk. -/
theorem exists_between {w : ℂ → ℂ} {c : ℝ} (hw : IsSelfMap c w)
    (hns : ∃ a ∈ ball (0 : ℂ) 1, a ∉ w '' ball 0 1) :
    ∃ W : Set ℂ, IsOpen W ∧ IsConnected W ∧ IsPreconnected Wᶜ ∧ w '' ball 0 1 ⊆ W ∧
      W ⊆ ball 0 1 ∧ (∃ a ∈ W, a ∉ w '' ball 0 1) ∧ ∃ b ∈ ball (0 : ℂ) 1, b ∉ W := by
  set S : Set ℂ := w '' ball 0 1 with hS
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hSo : IsOpen S := hw.isOpen_image isOpen_ball Subset.rfl
  have hSb : S ⊆ ball 0 1 := hw.mapsTo.image_subset
  have h0S : (0 : ℂ) ∈ S := ⟨0, h0, hw.map_zero⟩
  have hSc : IsPreconnected S :=
    (convex_ball (0 : ℂ) 1).isPreconnected.image w hw.differentiableOn.continuousOn
  obtain ⟨a, ha1, haS⟩ := hns
  rw [mem_ball_zero_iff] at ha1
  obtain ⟨s, has, hs1⟩ := _root_.exists_between ha1
  have hs0 : 0 < s := (norm_nonneg a).trans_lt has
  set E : Set ℂ := Sᶜ ∩ {z | s ≤ ‖z‖} with hE
  have hEc : IsClosed E := hSo.isClosed_compl.inter (isClosed_le continuous_const continuous_norm)
  have hout : ∀ z : ℂ, 1 ≤ ‖z‖ → z ∈ E := fun z hz =>
    ⟨fun h => absurd (mem_ball_zero_iff.1 (hSb h)) (not_lt.2 hz), hs1.le.trans hz⟩
  have h2E : (2 : ℂ) ∈ E := hout 2 (by simp)
  set C : Set ℂ := connectedComponentIn E 2 with hC
  have hCE : C ⊆ E := connectedComponentIn_subset _ _
  have h2C : (2 : ℂ) ∈ C := mem_connectedComponentIn h2E
  have hCp : IsPreconnected C := isPreconnected_connectedComponentIn
  have hCmax : ∀ T : Set ℂ, IsPreconnected T → (2 : ℂ) ∈ T → T ⊆ E → T ⊆ C :=
    fun T h1 h2 h3 => h1.subset_connectedComponentIn h2 h3
  have hCc : IsClosed C := isClosed_of_closure_subset
    (hCmax _ hCp.closure (subset_closure h2C) (closure_minimal hCE hEc))
  have hDC : ∀ z : ℂ, 1 ≤ ‖z‖ → z ∈ C := fun z hz =>
    hCmax _ (isPreconnected_norm_mem (I := Ici 1) isPreconnected_Ici
      fun t ht => zero_le_one.trans ht) (by simp) (fun u hu => hout u hu) hz
  have hU : IsPreconnected (S ∪ ball 0 s) :=
    hSc.union 0 h0S (mem_ball_self hs0) (convex_ball (0 : ℂ) s).isPreconnected
  have hUE : (S ∪ ball 0 s)ᶜ ⊆ E := by
    intro x hx
    rw [compl_union] at hx
    exact ⟨hx.1, not_lt.1 fun h => hx.2 (mem_ball_zero_iff.2 h)⟩
  have hUW : S ∪ ball 0 s ⊆ Cᶜ := by
    rintro x (hx | hx) hxC
    · exact (hCE hxC).1 hx
    · exact absurd (mem_ball_zero_iff.1 hx) (not_lt.2 (hCE hxC).2)
  have hWp : IsPreconnected Cᶜ := by
    refine isPreconnected_of_forall 0 fun y hy => ?_
    set V : Set ℂ := connectedComponentIn Cᶜ y with hV
    have hyV : y ∈ V := mem_connectedComponentIn hy
    have hVW : V ⊆ Cᶜ := connectedComponentIn_subset _ _
    have hVp : IsPreconnected V := isPreconnected_connectedComponentIn
    by_cases hVU : (V ∩ (S ∪ ball 0 s)).Nonempty
    · obtain ⟨x, hxV, hxU⟩ := hVU
      exact ⟨V ∪ (S ∪ ball 0 s), union_subset hVW hUW, Or.inr (Or.inl h0S), Or.inl hyV,
        hVp.union x hxV hxU hU⟩
    exfalso
    have hVE : V ⊆ E := fun x hx => hUE fun h => hVU ⟨x, hx, h⟩
    have hVo : IsOpen V := hCc.isOpen_compl.connectedComponentIn
    have hVnc : ¬IsClosed V := by
      intro h
      rcases isClopen_iff.1 ⟨h, hVo⟩ with h1 | h1
      · rw [h1] at hyV
        exact hyV
      · exact hVW (h1 ▸ mem_univ (2 : ℂ)) h2C
    obtain ⟨p, hpc, hpV⟩ : ∃ p ∈ closure V, p ∉ V := by
      by_contra h
      push Not at h
      exact hVnc (isClosed_of_closure_subset h)
    have hpC : p ∈ C := by
      by_contra hpW
      have h1 : IsPreconnected (insert p V) :=
        hVp.subset_closure (subset_insert _ _) (insert_subset hpc subset_closure)
      exact hpV (h1.subset_connectedComponentIn (Or.inr hyV) (insert_subset hpW hVW)
        (mem_insert _ _))
    have h1 := hCmax _ (hCp.union p hpC hpc hVp.closure) (Or.inl h2C)
      (union_subset hCE (closure_minimal hVE hEc))
    exact hVW hyV (h1 (Or.inr (subset_closure hyV)))
  refine ⟨Cᶜ, hCc.isOpen_compl, ⟨⟨0, hUW (Or.inl h0S)⟩, hWp⟩, by rwa [compl_compl],
    subset_union_left.trans hUW, fun x hx => ?_, ⟨a, hUW (Or.inr (mem_ball_zero_iff.2 has)), haS⟩,
    ?_⟩
  · rw [mem_ball_zero_iff]
    by_contra h
    exact hx (hDC x (not_lt.1 h))
  by_contra hb
  push Not at hb
  have hC1 : ∀ x ∈ C, 1 ≤ ‖x‖ := fun x hx => by
    by_contra h
    exact hb x (mem_ball_zero_iff.2 (not_le.1 h)) hx
  obtain ⟨s', hss', hs'1⟩ := _root_.exists_between hs1
  have hX : IsCompact (E ∩ closedBall 0 2) := (isCompact_closedBall _ _).inter_left hEc
  set X : Set ℂ := E ∩ closedBall 0 2 with hXdef
  have : CompactSpace X := isCompact_iff_compactSpace.1 hX
  have h2X : (2 : ℂ) ∈ X := ⟨h2E, by simp⟩
  let x₂ : X := ⟨2, h2X⟩
  have hTc : IsCompact {x : X | ‖(x : ℂ)‖ ≤ s'} :=
    (isClosed_le (continuous_norm.comp continuous_subtype_val) continuous_const).isCompact
  have : Nonempty {Z : Set X // IsClopen Z ∧ x₂ ∈ Z} := ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
  obtain ⟨⟨G, hG, hxG⟩, hGT⟩ := hTc.elim_directed_family_closed
    (fun Z : {Z : Set X // IsClopen Z ∧ x₂ ∈ Z} => (Z : Set X)) (fun Z => Z.2.1.1)
    (by
      rw [← connectedComponent_eq_iInter_isClopen, disjoint_left]
      intro x hx1 hx2
      have h1 : IsPreconnected ((↑) '' connectedComponent x₂ : Set ℂ) :=
        isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn
      have h2 := hCmax _ h1 ⟨x₂, mem_connectedComponent, rfl⟩
        (by rintro _ ⟨u, -, rfl⟩; exact u.2.1) ⟨x, hx2, rfl⟩
      have h3 : ‖(x : ℂ)‖ ≤ s' := hx1
      linarith [hC1 _ h2])
    (fun Z₁ Z₂ => ⟨⟨Z₁ ∩ Z₂, Z₁.2.1.inter Z₂.2.1, Z₁.2.2, Z₂.2.2⟩, inter_subset_left,
      inter_subset_right⟩)
  have hGc : IsCompact ((↑) '' G : Set ℂ) := hG.1.isCompact.image continuous_subtype_val
  have hGc' : IsCompact ((↑) '' Gᶜ : Set ℂ) :=
    hG.compl.1.isCompact.image continuous_subtype_val
  have hGs : ∀ x ∈ ((↑) '' G : Set ℂ), s' < ‖x‖ := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra h
    exact disjoint_left.1 hGT (show x ∈ {x : X | ‖(x : ℂ)‖ ≤ s'} from not_lt.1 h) hx
  have hGG : ∀ x ∈ ((↑) '' G : Set ℂ), x ∉ ((↑) '' Gᶜ : Set ℂ) := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    exact hy (Subtype.ext hyx ▸ hx)
  have hXG : ∀ x ∈ X, x ∈ ((↑) '' G : Set ℂ) ∨ x ∈ ((↑) '' Gᶜ : Set ℂ) := by
    intro x hx
    by_cases h : (⟨x, hx⟩ : X) ∈ G
    · exact Or.inl ⟨_, h, rfl⟩
    · exact Or.inr ⟨_, h, rfl⟩
  have hringG : ∀ x : ℂ, ‖x‖ ∈ Icc (1 : ℝ) 2 → x ∈ ((↑) '' G : Set ℂ) := by
    intro x hx
    have hrX : ∀ u : ℂ, ‖u‖ ∈ Icc (1 : ℝ) 2 → u ∈ X := fun u hu =>
      ⟨hout u hu.1, mem_closedBall_zero_iff.2 hu.2⟩
    refine (hXG x (hrX x hx)).resolve_right fun h => ?_
    have h1 := isPreconnected_closed_iff.1 (isPreconnected_norm_mem (I := Icc (1 : ℝ) 2)
      isPreconnected_Icc fun t ht => zero_le_one.trans ht.1) _ _ hGc.isClosed hGc'.isClosed
      (fun u hu => hXG u (hrX u hu)) ⟨2, by simp, ⟨x₂, hxG, rfl⟩⟩ ⟨x, hx, h⟩
    obtain ⟨u, -, hu1, hu2⟩ := h1
    exact hGG u hu1 hu2
  have hempty := no_compact_piece hw
    (P := ((↑) '' G : Set ℂ) ∪ {z : ℂ | 2 ≤ ‖z‖})
    (Q := ((↑) '' Gᶜ : Set ℂ) ∪ (Sᶜ ∩ closedBall 0 s'))
    (hGc.isClosed.union (isClosed_le continuous_const continuous_norm))
    (hGc'.union ((isCompact_closedBall _ _).inter_left hSo.isClosed_compl))
    (by
      rw [disjoint_left]
      rintro x (hx | hx) (hy | hy)
      · exact hGG x hx hy
      · exact absurd (mem_closedBall_zero_iff.1 hy.2) (not_le.2 (hGs x hx))
      · obtain ⟨u, hu, rfl⟩ := hy
        have h1 : ‖(u : ℂ)‖ ≤ 2 := mem_closedBall_zero_iff.1 u.2.2
        have h2 : (2 : ℝ) ≤ ‖(u : ℂ)‖ := hx
        exact hGG _ (hringG u ⟨by linarith, h1⟩) ⟨u, hu, rfl⟩
      · have h1 := mem_closedBall_zero_iff.1 hy.2
        have h2 : (2 : ℝ) ≤ ‖x‖ := hx
        linarith)
    (by
      ext x
      constructor
      · rintro ((⟨u, -, rfl⟩ | hx) | (⟨u, -, rfl⟩ | hx))
        · exact u.2.1.1
        · have h2 : (2 : ℝ) ≤ ‖x‖ := hx
          exact (hout x (by linarith)).1
        · exact u.2.1.1
        · exact hx.1
      · intro hx
        rcases le_or_gt ‖x‖ s' with h1 | h1
        · exact Or.inr (Or.inr ⟨hx, mem_closedBall_zero_iff.2 h1⟩)
        rcases le_or_gt ‖x‖ 2 with h2 | h2
        · rcases hXG x ⟨⟨hx, (hss'.trans h1).le⟩, mem_closedBall_zero_iff.2 h2⟩ with h3 | h3
          · exact Or.inl (Or.inl h3)
          · exact Or.inr (Or.inl h3)
        · exact Or.inl (Or.inr h2.le))
    (by
      intro x hx
      have h1 : 1 ≤ ‖x‖ := not_lt.1 fun h => hx (mem_ball_zero_iff.2 h)
      rcases le_or_gt ‖x‖ 2 with h2 | h2
      · exact Or.inl (hringG x ⟨h1, h2⟩)
      · exact Or.inr h2.le)
  have haQ : a ∈ ((↑) '' Gᶜ : Set ℂ) ∪ (Sᶜ ∩ closedBall 0 s') :=
    Or.inr ⟨haS, mem_closedBall_zero_iff.2 (has.trans hss').le⟩
  rw [hempty] at haQ
  exact haQ

end Goodman.Planar
