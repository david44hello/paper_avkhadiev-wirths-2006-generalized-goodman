-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Product

@[expose] public section

/-! # An odd schlicht function is the square root transform of a schlicht function -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- Near a point other than zero there is a holomorphic square root. -/
private theorem exists_local_sqrt {w₀ : ℂ} (hw : w₀ ≠ 0) :
    ∃ τ : ℂ → ℂ, DifferentiableAt ℂ τ w₀ ∧ ∀ w, τ w ^ 2 = w := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq w₀ (n := 2) two_pos
  refine ⟨fun w => u * (w / w₀) ^ ((2 : ℕ) : ℂ)⁻¹, ?_, fun w => ?_⟩
  · refine (differentiableAt_const u).mul ?_
    refine (differentiableAt_id.div_const w₀).cpow_const (Or.inl ?_)
    simp [div_self hw]
  · rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero, hu, mul_div_cancel₀ _ hw]

/-- Every odd schlicht function `φ` has a schlicht function `F` with `F (z ^ 2) = φ z ^ 2`. -/
theorem exists_square_descent {φ : ℂ → ℂ} (hφ : IsS φ) (hodd : ∀ z ∈ disk, φ (-z) = -φ z) :
    ∃ F : ℂ → ℂ, IsS F ∧ ∀ z ∈ disk, F (z ^ 2) = φ z ^ 2 := by
  obtain ⟨hφa, hφi, hφ0, hφ1⟩ := hφ
  choose σ hσ using fun w : ℂ => IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have h0 : (0 : ℂ) ∈ disk := Metric.mem_ball_self one_pos
  have hopen : IsOpen disk := Metric.isOpen_ball
  have hroot : ∀ {z w : ℂ}, z ^ 2 = w → w ∈ disk → z ∈ disk := by
    intro z w hzw hw
    rw [disk, mem_ball_zero_iff] at hw ⊢
    rw [← hzw, norm_pow] at hw
    exact (sq_lt_one_iff₀ (norm_nonneg z)).1 hw
  have hsq : ∀ {z : ℂ}, z ∈ disk → z ^ 2 ∈ disk := by
    intro z hz
    rw [disk, mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
  set F : ℂ → ℂ := fun w => φ (σ w) ^ 2 with hF
  have hFr : ∀ {z w : ℂ}, z ^ 2 = w → w ∈ disk → F w = φ z ^ 2 := by
    intro z w hzw hw
    have h1 : σ w ^ 2 = z ^ 2 := by rw [hσ, hzw]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · simp only [hF, h]
    · simp only [hF, h, hodd z (hroot hzw hw), neg_sq]
  have hF0 : F 0 = 0 := by rw [hFr (z := 0) (by simp) h0, hφ0]; simp
  have hdiff : ∀ w₀ ∈ disk, w₀ ≠ 0 → DifferentiableAt ℂ F w₀ := by
    intro w₀ hw₀ hne
    obtain ⟨τ, hτ, hτ2⟩ := exists_local_sqrt hne
    have h1 : F =ᶠ[𝓝 w₀] fun w => φ (τ w) ^ 2 := by
      filter_upwards [hopen.mem_nhds hw₀] with w hw using hFr (hτ2 w) hw
    refine DifferentiableAt.congr_of_eventuallyEq ?_ h1
    exact ((hφa _ (hroot (hτ2 w₀) hw₀)).differentiableAt.comp w₀ hτ).pow 2
  have hσ0 : Tendsto σ (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : (fun w => ‖σ w‖) = fun w => √‖w‖ := by
      funext w
      rw [← Real.sqrt_sq (norm_nonneg (σ w)), ← norm_pow, hσ]
    rw [h1]
    have h2 : Continuous fun w : ℂ => √‖w‖ := Real.continuous_sqrt.comp continuous_norm
    simpa using h2.tendsto 0
  have hcont : ContinuousAt F 0 := by
    have h1 : Tendsto (fun w => φ (σ w) ^ 2) (𝓝 0) (𝓝 (φ 0 ^ 2)) :=
      ((hφa 0 h0).continuousAt.tendsto.comp hσ0).pow 2
    rw [ContinuousAt, hF0]
    simpa [hφ0] using h1
  have hFd : DifferentiableOn ℂ F disk := by
    refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (hopen.mem_nhds h0)).1 ⟨fun w hw => ?_, hcont⟩
    exact (hdiff w hw.1 hw.2).differentiableWithinAt
  refine ⟨F, ⟨hFd.analyticOnNhd hopen, fun w₁ hw₁ w₂ hw₂ h => ?_, hF0, ?_⟩,
    fun z hz => hFr rfl (hsq hz)⟩
  · have hz₁ : σ w₁ ∈ disk := hroot (hσ w₁) hw₁
    have hz₂ : σ w₂ ∈ disk := hroot (hσ w₂) hw₂
    have h1 : σ w₁ ^ 2 = σ w₂ ^ 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show φ (σ w₁) ^ 2 = φ (σ w₂) ^ 2 from h) with h | h
      · rw [hφi hz₁ hz₂ h]
      · rw [← hodd _ hz₂] at h
        have hneg : -σ w₂ ∈ disk := by
          rw [disk, mem_ball_zero_iff] at hz₂ ⊢
          rwa [norm_neg]
        rw [hφi hz₁ hneg h, neg_sq]
    rwa [hσ, hσ] at h1
  · have hd := (hFd.differentiableAt (hopen.mem_nhds h0)).hasDerivAt
    have hc1 : ContinuousAt (fun z : ℂ => dslope F 0 (z ^ 2)) 0 := by
      have h1 : ContinuousAt (dslope F 0) ((0 : ℂ) ^ 2) := by
        rw [zero_pow two_ne_zero]
        exact continuousAt_dslope_same.2 hd.differentiableAt
      exact h1.comp (f := fun z : ℂ => z ^ 2) (continuous_pow 2).continuousAt
    have hc2 : ContinuousAt (fun z : ℂ => dslope φ 0 z ^ 2) 0 :=
      (continuousAt_dslope_same.2 (hφa 0 h0).differentiableAt).pow 2
    have heq : ∀ᶠ z in 𝓝[≠] (0 : ℂ), dslope F 0 (z ^ 2) = dslope φ 0 z ^ 2 := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds h0)]
        with z hz hzd
      have hz0 : z ≠ 0 := hz
      rw [dslope_of_ne _ (pow_ne_zero 2 hz0), dslope_of_ne _ hz0, slope_def_field, slope_def_field,
        hF0, hφ0, hFr rfl (hsq hzd)]
      simp only [sub_zero]
      rw [div_pow]
    have h1 := tendsto_nhds_unique (hc1.tendsto.mono_left nhdsWithin_le_nhds)
      ((hc2.tendsto.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.symm))
    simpa [dslope_same, hφ1] using h1

end Goodman.Planar
