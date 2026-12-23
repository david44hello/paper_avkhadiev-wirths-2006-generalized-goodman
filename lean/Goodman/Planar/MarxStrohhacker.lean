-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.ConvexTwoPoint

@[expose] public section

/-! # The theorem of Marx and Strohhäcker -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- The first coefficient of a function with value one at the origin and nonnegative real part. -/
theorem norm_deriv_le_two_of_re_nonneg {H : ℂ → ℂ} (hH : DifferentiableOn ℂ H (ball 0 1))
    (h0 : H 0 = 1) (hre : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (H z).re) : ‖deriv H 0‖ ≤ 2 := by
  have h00 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hne : ∀ z ∈ ball (0 : ℂ) 1, H z + 1 ≠ 0 := by
    intro z hz h
    have h1 := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at h1
    linarith [hre z hz]
  set Φ : ℂ → ℂ := fun z => (H z - 1) / (H z + 1) with hΦ
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) :=
    (hH.sub (differentiableOn_const _)).div (hH.add (differentiableOn_const _)) hne
  have hΦ0 : Φ 0 = 0 := by simp [hΦ, h0]
  have hmaps : MapsTo Φ (ball 0 1) (closedBall (Φ 0) 1) := by
    intro z hz
    rw [hΦ0, mem_closedBall_zero_iff, norm_div, div_le_one (norm_pos_iff.2 (hne z hz))]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.sub_im, Complex.add_im, Complex.one_re,
      Complex.one_im]
    nlinarith [hre z hz]
  have h1 := Complex.norm_deriv_le_one_of_mapsTo_ball hΦd hmaps one_pos
  have hHd : HasDerivAt H (deriv H 0) 0 :=
    (hH.differentiableAt (ball_mem_nhds _ one_pos)).hasDerivAt
  have h2 : HasDerivAt Φ (deriv H 0 / 2) 0 := by
    have h3 := (hHd.sub_const 1).fun_div (hHd.add_const 1) (hne 0 h00)
    rw [h0] at h3
    refine h3.congr_deriv ?_
    ring
  rw [h2.deriv, norm_div, Complex.norm_ofNat] at h1
  linarith

/-- The difference of the reciprocals of a point and of its image is at most one. -/
theorem norm_inv_sub_inv_le_one {s : ℂ → ℂ} (hs : IsS s) (hc : Convex ℝ (s '' disk)) {ζ : ℂ}
    (hζ : ζ ∈ disk) (hζ0 : ζ ≠ 0) : ‖ζ⁻¹ - (s ζ)⁻¹‖ ≤ 1 := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hopen : IsOpen disk := isOpen_ball
  have hsd : DifferentiableOn ℂ s disk := hs.1.differentiableOn
  have hds : DifferentiableOn ℂ (deriv s) disk := hsd.deriv hopen
  have hζ1 : ‖ζ‖ < 1 := mem_ball_zero_iff.1 hζ
  have hζpos : 0 < ‖ζ‖ := norm_pos_iff.2 hζ0
  have hsζ : s ζ ≠ 0 := fun h => hζ0 (hs.2.1 hζ h0 (h.trans hs.2.2.1.symm))
  have hp : deriv s ζ ≠ 0 := deriv_ne_zero_of_injOn hopen hsd hs.2.1 ζ hζ
  set E : ℂ → ℂ := dslope s ζ with hE
  have hEd : DifferentiableOn ℂ E disk :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds hζ)).2 hsd
  have hEeq : ∀ z, s z - s ζ = (z - ζ) * E z := fun z => (sub_smul_dslope s ζ z).symm
  have hEζ : E ζ = deriv s ζ := dslope_same s ζ
  have hE0 : ∀ z ∈ disk, E z ≠ 0 := by
    intro z hz h
    rcases eq_or_ne z ζ with rfl | hne
    · exact hp (hEζ ▸ h)
    · have h1 := hEeq z
      rw [h, mul_zero, sub_eq_zero] at h1
      exact hne (hs.2.1 hz hζ h1)
  set P : ℂ → ℂ := fun z => 2 * z * deriv s z / E z - (z + ζ) with hP
  have hPd : DifferentiableOn ℂ P disk :=
    ((((differentiableOn_const _).mul differentiableOn_id).mul hds).div hEd hE0).sub
      (differentiableOn_id.add (differentiableOn_const _))
  have hPζ : P ζ = 0 := by
    simp only [hP]
    rw [hEζ, mul_div_assoc, div_self hp]
    ring
  set H : ℂ → ℂ := dslope P ζ with hH
  have hHd : DifferentiableOn ℂ H disk :=
    (Complex.differentiableOn_dslope (hopen.mem_nhds hζ)).2 hPd
  have hHeq : ∀ z ∈ disk, z ≠ ζ →
      H z = 2 * z * deriv s z / (s z - s ζ) - (z + ζ) / (z - ζ) := by
    intro z hz hne
    have h1 : z - ζ ≠ 0 := sub_ne_zero.2 hne
    have h2 := hE0 z hz
    rw [hH, dslope_of_ne _ hne, slope_def_field, hPζ, hEeq z]
    simp only [hP]
    field_simp
    ring
  have hout : ∀ z ∈ disk, ‖ζ‖ ≤ ‖z‖ → z ≠ ζ → 0 ≤ (H z).re := by
    intro z hz hle hne
    rw [hHeq z hz hne, Complex.sub_re, sub_nonneg]
    exact re_two_point_le hs hc hz hle hne.symm
  have hat : 0 ≤ (H ζ).re := by
    have h1 : Tendsto (fun t : ℝ => (1 + (t : ℂ)) * ζ) (𝓝[>] 0) (𝓝 ζ) := by
      have h2 : Continuous fun t : ℝ => (1 + (t : ℂ)) * ζ := by fun_prop
      simpa using (h2.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun t : ℝ => (H ((1 + (t : ℂ)) * ζ)).re) (𝓝[>] 0) (𝓝 (H ζ).re) :=
      (Complex.continuous_re.tendsto _).comp
        ((hHd.differentiableAt (hopen.mem_nhds hζ)).continuousAt.tendsto.comp h1)
    refine ge_of_tendsto h2 ?_
    filter_upwards [h1.eventually (hopen.mem_nhds hζ), self_mem_nhdsWithin] with t ht ht0
    have ht0' : (0 : ℝ) < t := ht0
    refine hout _ ht ?_ fun h => ?_
    · have h3 : ‖(1 + (t : ℂ))‖ = 1 + t := by
        rw [show (1 + (t : ℂ)) = ((1 + t : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]
      rw [norm_mul, h3]
      nlinarith
    · have h3 : (t : ℂ) * ζ = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact ht0'.ne' (Complex.ofReal_eq_zero.1 h4)
      · exact hζ0 h4
  have hge : ∀ z ∈ disk, ‖ζ‖ ≤ ‖z‖ → 0 ≤ (H z).re := by
    intro z hz hle
    rcases eq_or_ne z ζ with rfl | hne
    · exact hat
    · exact hout z hz hle hne
  have hall : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (H z).re := by
    intro z hz
    rcases le_or_gt ‖ζ‖ ‖z‖ with hle | hlt
    · exact hge z hz hle
    have hsub : closedBall (0 : ℂ) ‖ζ‖ ⊆ disk := closedBall_subset_ball hζ1
    have h1 : DiffContOnCl ℂ (fun z => Complex.exp (-H z)) (ball 0 ‖ζ‖) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball (0 : ℂ) hζpos.ne']
      exact (hHd.mono hsub).neg.cexp
    have h2 : ‖Complex.exp (-H z)‖ ≤ 1 := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball h1 (fun u hu => ?_)
        (subset_closure (mem_ball_zero_iff.2 hlt))
      rw [frontier_ball (0 : ℂ) hζpos.ne', mem_sphere_zero_iff_norm] at hu
      rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos]
      exact hge u (hsub (by simp [hu])) hu.ge
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.neg_re, neg_nonpos] at h2
    exact h2
  have hH0 : H 0 = 1 := by
    rw [hHeq 0 h0 hζ0.symm]
    simp only [mul_zero, zero_mul, zero_div, zero_add, zero_sub]
    rw [div_neg, div_self hζ0, neg_neg]
  have hHderiv : HasDerivAt H (2 * (ζ⁻¹ - (s ζ)⁻¹)) 0 := by
    have hev : H =ᶠ[𝓝 0] fun z =>
        z * (2 * deriv s z / (s z - s ζ)) - (z + ζ) / (z - ζ) := by
      filter_upwards [hopen.mem_nhds h0, isOpen_ne.mem_nhds hζ0.symm] with z hz hne
      rw [hHeq z hz hne]
      ring
    have h1 : DifferentiableAt ℂ (fun z => 2 * deriv s z / (s z - s ζ)) 0 := by
      refine (((hds.differentiableAt (hopen.mem_nhds h0)).const_mul 2).div
        ((hsd.differentiableAt (hopen.mem_nhds h0)).sub_const _) ?_)
      rw [hs.2.2.1, zero_sub]
      exact neg_ne_zero.2 hsζ
    have h2 := (hasDerivAt_id' (0 : ℂ)).fun_mul h1.hasDerivAt
    have h3 := ((hasDerivAt_id' (0 : ℂ)).add_const ζ).fun_div ((hasDerivAt_id' (0 : ℂ)).sub_const ζ)
      (by simpa using hζ0)
    refine ((h2.fun_sub h3).congr_of_eventuallyEq hev).congr_deriv ?_
    rw [hs.2.2.1, hs.2.2.2]
    field_simp
    ring
  have h1 := norm_deriv_le_two_of_re_nonneg hHd hH0 hall
  rw [hHderiv.deriv, norm_mul, Complex.norm_ofNat] at h1
  linarith

/-- **The theorem of Marx and Strohhäcker.** -/
theorem marxStrohhacker : MarxStrohhacker := by
  intro s hs hc z hz hz0
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hsz : s z ≠ 0 := fun h => hz0 (hs.2.1 hz h0 (h.trans hs.2.2.1.symm))
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  set u : ℂ := s z / z with hu
  have hu0 : u ≠ 0 := div_ne_zero hsz hz0
  have h1 : u - 1 = u * (z * (z⁻¹ - (s z)⁻¹)) := by
    rw [hu]
    field_simp
  have h2 : ‖u - 1‖ < ‖u‖ := by
    rw [h1, norm_mul, norm_mul]
    have h3 := norm_inv_sub_inv_le_one hs hc hz hz0
    have h4 : ‖z‖ * ‖z⁻¹ - (s z)⁻¹‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) h3).trans_lt hz1
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hu0) h4
  have h3 := (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h2
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply] at h3
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im] at h3
  nlinarith

end Goodman.Planar
