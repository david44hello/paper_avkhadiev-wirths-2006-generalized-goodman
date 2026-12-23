-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Defs
public import Goodman.Planar.RiemannMapping

@[expose] public section

/-! # A two point inequality for convex univalent functions -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- In a convex image the direction from a point to the image of a contracted point does not point
outwards. -/
theorem re_two_point_nonneg {s : ℂ → ℂ} (hs : IsS s) (hc : Convex ℝ (s '' disk)) {κ : ℂ}
    (hκ : ‖κ‖ ≤ 1) {z : ℂ} (hz : z ∈ disk) (hz0 : z ≠ 0) :
    0 ≤ ((s z - s (κ * z)) / (z * deriv s z)).re := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hopen : IsOpen disk := isOpen_ball
  have hsd : DifferentiableOn ℂ s disk := hs.1.differentiableOn
  have hd0 : ∀ u ∈ disk, deriv s u ≠ 0 := deriv_ne_zero_of_injOn hopen hsd hs.2.1
  have hVo : IsOpen (s '' disk) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨u, hu, rfl⟩
    have h1 : HasStrictDerivAt s (deriv s u) u := (hs.1 u hu).hasStrictDerivAt
    rw [← h1.map_nhds_eq (hd0 u hu)]
    exact image_mem_map (hopen.mem_nhds hu)
  obtain ⟨hgd, hgs, hsg, hgm⟩ :=
    differentiableOn_invFunOn_of_bijOn hopen hVo hsd hs.2.1.bijOn_image
  set g : ℂ → ℂ := Function.invFunOn s disk with hg
  have hκu : ∀ u ∈ disk, κ * u ∈ disk := by
    intro u hu
    rw [disk, mem_ball_zero_iff] at hu ⊢
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hκ).trans_lt hu
  have hmem : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ u ∈ disk,
      s u + (t : ℂ) * (s (κ * u) - s u) ∈ s '' disk := by
    intro t ht0 ht1 u hu
    have h1 := hc ⟨u, hu, rfl⟩ ⟨κ * u, hκu u hu, rfl⟩ (sub_nonneg.2 ht1) ht0 (by ring)
    convert h1 using 1
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hbound : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      ‖g (s z + (t : ℂ) * (s (κ * z) - s z))‖ ≤ ‖z‖ := by
    intro t ht0 ht1
    have hinner : DifferentiableOn ℂ (fun u => s u + (t : ℂ) * (s (κ * u) - s u)) disk := by
      refine hsd.add (DifferentiableOn.const_mul ?_ _)
      exact (hsd.comp (differentiableOn_id.const_mul κ) hκu).sub hsd
    have hω : DifferentiableOn ℂ (fun u => g (s u + (t : ℂ) * (s (κ * u) - s u))) disk :=
      hgd.comp hinner (hmem t ht0 ht1)
    have hmaps : MapsTo (fun u => g (s u + (t : ℂ) * (s (κ * u) - s u))) (ball 0 1) (ball 0 1) :=
      fun u hu => hgm _ (hmem t ht0 ht1 u hu)
    have hzero : g (s 0 + (t : ℂ) * (s (κ * 0) - s 0)) = 0 := by
      rw [mul_zero, sub_self, mul_zero, add_zero, hgs 0 h0]
    exact Complex.norm_le_norm_of_mapsTo_ball hω (hmaps.mono_right ball_subset_closedBall) hzero
      (mem_ball_zero_iff.1 hz)
  set v : ℂ := (s (κ * z) - s z) / deriv s z with hv
  have hgderiv : HasDerivAt g (deriv s z)⁻¹ (s z) := by
    have h1 : HasDerivAt g (deriv g (s z)) (s z) :=
      (hgd.differentiableAt (hVo.mem_nhds ⟨z, hz, rfl⟩)).hasDerivAt
    have h2 : (g ∘ s) =ᶠ[𝓝 z] id := by
      filter_upwards [hopen.mem_nhds hz] with u hu using hgs u hu
    have h3 := ((h1.comp z (hsd.differentiableAt (hopen.mem_nhds hz)).hasDerivAt
      ).congr_of_eventuallyEq h2.symm).unique (hasDerivAt_id z)
    rwa [← eq_inv_of_mul_eq_one_left h3]
  have hf : HasDerivAt (fun t : ℝ => g (s z + (t : ℂ) * (s (κ * z) - s z))) v 0 := by
    have h1 : HasDerivAt (fun t : ℝ => s z + (t : ℂ) * (s (κ * z) - s z))
        (s (κ * z) - s z) 0 := by
      have h2 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
        (s (κ * z) - s z)).const_add (s z)
      simpa using h2
    have h3 : HasDerivAt g (deriv s z)⁻¹ (s z + ((0 : ℝ) : ℂ) * (s (κ * z) - s z)) := by
      simpa using hgderiv
    have h4 := h3.comp_of_eq (0 : ℝ) h1 rfl
    rw [hv, div_eq_inv_mul]
    exact h4
  have hN : HasDerivAt (fun t : ℝ => ‖g (s z + (t : ℂ) * (s (κ * z) - s z))‖ ^ 2)
      (2 * inner ℝ z v) 0 := by
    have h1 := hf.norm_sq
    simpa [hgs z hz] using h1
  have hle : 2 * inner ℝ z v ≤ 0 := by
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hN).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun t (ht : t ∈ Ioi (0 : ℝ)) => ne_of_gt ht))
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
    rw [slope_def_field]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by linarith [ht.1])
    have h2 := pow_le_pow_left₀ (norm_nonneg _) (hbound t ht.1.le ht.2.le) 2
    simpa [hgs z hz] using h2
  have hinner : inner ℝ z v = (starRingEnd ℂ z * v).re := by
    rw [Complex.inner, mul_comm]
  have hz2 : 0 < Complex.normSq z := Complex.normSq_pos.2 hz0
  have hform : (s z - s (κ * z)) / (z * deriv s z) =
      (((Complex.normSq z)⁻¹ : ℝ) : ℂ) * -(starRingEnd ℂ z * v) := by
    have h1 : z⁻¹ = starRingEnd ℂ z * (((Complex.normSq z)⁻¹ : ℝ) : ℂ) := Complex.inv_def z
    calc _ = z⁻¹ * -v := by rw [hv]; field_simp [hd0 z hz]; ring
      _ = _ := by rw [h1]; ring
  rw [hform, Complex.re_ofReal_mul, Complex.neg_re, ← hinner]
  exact mul_nonneg (inv_nonneg.2 hz2.le) (by linarith)

/-- The two point inequality for points in order of their modulus. -/
theorem re_two_point_le {s : ℂ → ℂ} (hs : IsS s) (hc : Convex ℝ (s '' disk)) {z ζ : ℂ}
    (hz : z ∈ disk) (hle : ‖ζ‖ ≤ ‖z‖) (hne : ζ ≠ z) :
    ((z + ζ) / (z - ζ)).re ≤ (2 * z * deriv s z / (s z - s ζ)).re := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hopen : IsOpen disk := isOpen_ball
  have hsd : DifferentiableOn ℂ s disk := hs.1.differentiableOn
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hle
    exact hne (norm_le_zero_iff.1 hle)
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hzpos : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hp : deriv s z ≠ 0 := deriv_ne_zero_of_injOn hopen hsd hs.2.1 z hz
  set p : ℂ := deriv s z with hpdef
  set O : Set ℂ := ball 0 (1 / ‖z‖) with hO
  have hOopen : IsOpen O := isOpen_ball
  have hOsub : closedBall (0 : ℂ) 1 ⊆ O :=
    closedBall_subset_ball ((one_lt_div hzpos).2 hz1)
  have hOz : ∀ κ ∈ O, κ * z ∈ disk := by
    intro κ hκ
    rw [hO, mem_ball_zero_iff, lt_div_iff₀ hzpos] at hκ
    rw [disk, mem_ball_zero_iff, norm_mul]
    exact hκ
  have h1O : (1 : ℂ) ∈ O := hOsub (by simp)
  set D : ℂ → ℂ := fun κ => dslope s z (κ * z) with hD
  have hDd : DifferentiableOn ℂ D O :=
    ((Complex.differentiableOn_dslope (hopen.mem_nhds hz)).2 hsd).comp
      (differentiableOn_id.mul_const z) hOz
  have hDeq : ∀ κ, s z - s (κ * z) = z * (1 - κ) * D κ := by
    intro κ
    have h1 := sub_smul_dslope s z (κ * z)
    rw [smul_eq_mul] at h1
    linear_combination h1
  have hD1 : D 1 = p := by
    change dslope s z (1 * z) = p
    rw [one_mul, dslope_same]
  have hD0 : ∀ κ ∈ O, D κ ≠ 0 := by
    intro κ hκ h
    rcases eq_or_ne κ 1 with rfl | hκ1
    · exact hp (hD1 ▸ h)
    · have h1 := hDeq κ
      rw [h, mul_zero, sub_eq_zero] at h1
      have h2 := hs.2.1 hz (hOz κ hκ) h1
      exact hκ1 (mul_right_cancel₀ hz0 (by rw [one_mul]; exact h2.symm))
  set N : ℂ → ℂ := fun κ => 2 * p / D κ - 1 - κ with hN
  have hNd : DifferentiableOn ℂ N O :=
    (((differentiableOn_const _).div hDd hD0).sub (differentiableOn_const _)).sub differentiableOn_id
  have hN1 : N 1 = 0 := by
    simp only [hN, hD1]
    rw [mul_div_assoc, div_self hp]
    ring
  set G : ℂ → ℂ := fun κ => -dslope N 1 κ with hG
  have hGd : DifferentiableOn ℂ G O :=
    ((Complex.differentiableOn_dslope (hOopen.mem_nhds h1O)).2 hNd).neg
  have hGeq : ∀ κ ∈ O, κ ≠ 1 →
      G κ = 2 * z * p / (s z - s (κ * z)) - (1 + κ) / (1 - κ) := by
    intro κ hκ hκ1
    have h1 : (1 : ℂ) - κ ≠ 0 := sub_ne_zero.2 hκ1.symm
    have h2 : κ - 1 ≠ 0 := sub_ne_zero.2 hκ1
    have h3 := hD0 κ hκ
    simp only [hG]
    rw [dslope_of_ne _ hκ1, slope_def_field, hN1, hDeq κ]
    simp only [hN]
    field_simp
    ring
  have hcirc : ∀ κ : ℂ, ‖κ‖ = 1 → κ ≠ 1 → 0 ≤ (G κ).re := by
    intro κ hκ hκ1
    have hκO : κ ∈ O := hOsub (by simp [hκ])
    have h1 : (1 : ℂ) - κ ≠ 0 := sub_ne_zero.2 hκ1.symm
    have hnsq : κ.re * κ.re + κ.im * κ.im = 1 := by
      have h2 := Complex.normSq_eq_norm_sq κ
      rw [hκ, one_pow, Complex.normSq_apply] at h2
      exact h2
    have h2 : ((1 + κ) / (1 - κ)).re = 0 := by
      rw [Complex.div_re, ← add_div, div_eq_zero_iff]
      left
      simp
      nlinarith
    have h3 := re_two_point_nonneg hs hc hκ.le hz hz0
    have h4 : 2 * z * p / (s z - s (κ * z)) =
        ((2 : ℝ) : ℂ) * ((s z - s (κ * z)) / (z * p))⁻¹ := by
      rw [inv_div]
      push_cast
      ring
    rw [hGeq κ hκO hκ1, Complex.sub_re, h2, sub_zero, h4, Complex.re_ofReal_mul, Complex.inv_re]
    exact mul_nonneg two_pos.le (div_nonneg h3 (Complex.normSq_nonneg _))
  have hone : 0 ≤ (G 1).re := by
    have h1 : Tendsto (fun t : ℝ => Complex.exp (t * Complex.I)) (𝓝[≠] 0) (𝓝 1) := by
      have h2 : Continuous fun t : ℝ => Complex.exp (t * Complex.I) := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (G (Complex.exp (t * Complex.I))).re) (𝓝[≠] 0)
        (𝓝 (G 1).re) :=
      (Complex.continuous_re.tendsto _).comp
        (((hGd.differentiableAt (hOopen.mem_nhds h1O)).continuousAt.tendsto).comp h1)
    refine ge_of_tendsto h2 ?_
    have h3 : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ∈ Ioo (-Real.pi) Real.pi :=
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
    filter_upwards [h3, self_mem_nhdsWithin] with t ht ht0
    refine hcirc _ (Complex.norm_exp_ofReal_mul_I t) fun h => ht0 ?_
    have h4 := Complex.log_exp (x := t * Complex.I) (by simpa using ht.1) (by simpa using ht.2.le)
    rw [h, Complex.log_one] at h4
    simpa using h4.symm
  have hall : ∀ κ ∈ closedBall (0 : ℂ) 1, 0 ≤ (G κ).re := by
    intro κ hκ
    have h1 : DiffContOnCl ℂ (fun κ => Complex.exp (-G κ)) (ball 0 1) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact (hGd.mono hOsub).neg.cexp
    have h2 : ‖Complex.exp (-G κ)‖ ≤ 1 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h1 (fun u hu => ?_)
        (by rwa [closure_ball (0 : ℂ) one_ne_zero])
      rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hu
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
      rcases eq_or_ne u 1 with rfl | hu1
      · exact hone
      · exact hcirc u hu hu1
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos] at h2
    exact h2
  have hκ : ζ / z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, norm_div]
    exact (div_le_one hzpos).2 hle
  have hκ1 : ζ / z ≠ 1 := fun h => hne ((div_eq_one_iff_eq hz0).1 h)
  have h1 := hall _ hκ
  rw [hGeq _ (hOsub hκ) hκ1, div_mul_cancel₀ _ hz0, Complex.sub_re, sub_nonneg] at h1
  have h2 : (1 + ζ / z) / (1 - ζ / z) = (z + ζ) / (z - ζ) := by
    have h3 : z - ζ ≠ 0 := sub_ne_zero.2 hne.symm
    have h4 : 1 - ζ / z ≠ 0 := sub_ne_zero.2 hκ1.symm
    field_simp
  rwa [h2] at h1

end Goodman.Planar
