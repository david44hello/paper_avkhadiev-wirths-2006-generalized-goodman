-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Product
public import Goodman.CoefficientComposition

@[expose] public section

/-! # The second coefficient of a schlicht function, from the area theorem -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- The statement of Gronwall's area theorem. -/
def AreaTheorem : Prop :=
  ∀ (g : ℂ → ℂ) (b : ℕ → ℂ), DifferentiableOn ℂ g {ζ | 1 < ‖ζ‖} → InjOn g {ζ | 1 < ‖ζ‖} →
    (∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => b n * (ζ ^ n)⁻¹) (g ζ - ζ)) →
    Summable (fun n : ℕ => (n : ℝ) * ‖b n‖ ^ 2) ∧ ∑' n : ℕ, (n : ℝ) * ‖b n‖ ^ 2 ≤ 1

/-- Multiplication by the variable shifts the coefficients. -/
theorem coeff_mul_id {E : ℂ → ℂ} (hE : AnalyticAt ℂ E 0) (n : ℕ) :
    coeff (n + 1) (fun z => z * E z) = coeff n E := by
  rw [coeff_product_convolution (n + 1) (f := fun z => z) analyticAt_id hE,
    Finset.sum_eq_single 1]
  · simp [coeff]
  · intro j _ hj
    have h1 : coeff j (fun z : ℂ => z) = 0 := by
      have h2 := iteratedDeriv_fun_pow_zero (𝕜 := ℂ) (n := j) (m := 1)
      simp only [pow_one] at h2
      rw [coeff, h2]
      simp [hj]
    rw [h1, zero_mul]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

/-- A holomorphic function on the disk is the sum of its Taylor series. -/
private theorem hasSum_coeff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk) {z : ℂ}
    (hz : z ∈ disk) : HasSum (fun n : ℕ => coeff n f * z ^ n) (f z) := by
  have h1 := Complex.hasSum_taylorSeries_on_ball (r := 1) (c := 0) (z := z) hf hz
  refine h1.congr_fun fun n => ?_
  simp only [coeff, smul_eq_mul, sub_zero]
  ring

/-- The square root factor of a schlicht function has the value one at zero and no zeros. -/
private theorem factor_ne_zero {M : ℂ → ℂ} (hM : AnalyticOnNhd ℂ M disk)
    (hodd : IsS (fun z => z * M (z ^ 2))) : M 0 = 1 ∧ ∀ w ∈ disk, M w ≠ 0 := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have h1 : M 0 = 1 := by
    have h2 : DifferentiableAt ℂ (fun z : ℂ => M (z ^ 2)) 0 := by
      have h3 : DifferentiableAt ℂ M ((0 : ℂ) ^ 2) := by
        rw [zero_pow two_ne_zero]
        exact (hM 0 h0).differentiableAt
      exact h3.comp (f := fun z : ℂ => z ^ 2) (0 : ℂ) (differentiableAt_id.pow 2)
    have h4 := ((hasDerivAt_id' (0 : ℂ)).fun_mul h2.hasDerivAt).deriv
    rw [hodd.2.2.2] at h4
    simpa using h4.symm
  refine ⟨h1, fun w hw h => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
  have hzd : z ∈ disk := by
    rw [disk, mem_ball_zero_iff] at hw ⊢
    rw [← hz, norm_pow] at hw
    exact (sq_lt_one_iff₀ (norm_nonneg z)).1 hw
  have h2 := hodd.2.1 hzd h0 (show z * M (z ^ 2) = 0 * M (0 ^ 2) by rw [hz, h]; simp)
  rw [h2, zero_pow two_ne_zero] at hz
  rw [← hz, h1] at h
  exact one_ne_zero h

/-- The second coefficient is minus two times the first coefficient of the reciprocal factor. -/
private theorem coeff_two_eq {F M : ℂ → ℂ} (hM : AnalyticOnNhd ℂ M disk)
    (hfac : ∀ z ∈ disk, F z = z * M z ^ 2) (hM0 : M 0 = 1) :
    coeff 2 F = -2 * coeff 1 (fun w => (M w)⁻¹) := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hd : HasDerivAt M (deriv M 0) 0 := (hM 0 h0).differentiableAt.hasDerivAt
  have h1 : F =ᶠ[𝓝 0] fun z => z * M z ^ 2 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz using hfac z hz
  rw [coeff_congr_of_eventuallyEq h1, coeff_mul_id ((hM 0 h0).fun_pow 2)]
  have h2 := (hd.fun_pow 2).deriv
  have h3 := (hd.fun_inv (by rw [hM0]; exact one_ne_zero)).deriv
  simp only [coeff, iteratedDeriv_one, h2, h3, hM0]
  simp

/-- The coefficients of the reciprocal of the square root factor obey the area theorem. -/
theorem sum_reciprocal_factor_le_one (hA : AreaTheorem) {F M : ℂ → ℂ} (hF : IsS F)
    (hM : AnalyticOnNhd ℂ M disk) (hfac : ∀ z ∈ disk, F z = z * M z ^ 2)
    (hodd : IsS (fun z => z * M (z ^ 2))) (N : ℕ) :
    ∑ n ∈ Finset.range N, (2 * (n : ℝ) + 1) * ‖coeff (n + 1) (fun w => (M w)⁻¹)‖ ^ 2 ≤ 1 := by
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  obtain ⟨hM0, hMne⟩ := factor_ne_zero hM hodd
  set R : ℂ → ℂ := fun w => (M w)⁻¹ with hR
  have hRd : DifferentiableOn ℂ R disk := hM.differentiableOn.fun_inv hMne
  have hinv : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ disk ∧ ζ⁻¹ ^ 2 ∈ disk ∧ ζ ≠ 0 := by
    intro ζ hζ
    have h1 : ‖ζ⁻¹‖ < 1 := by
      rw [norm_inv]
      exact inv_lt_one_of_one_lt₀ hζ
    refine ⟨mem_ball_zero_iff.2 h1, mem_ball_zero_iff.2 ?_, norm_pos_iff.1 (one_pos.trans hζ)⟩
    rw [norm_pow]
    exact (sq_lt_one_iff₀ (norm_nonneg _)).2 h1
  set g : ℂ → ℂ := fun ζ => ζ * R (ζ⁻¹ ^ 2) with hg
  have hgeq : ∀ ζ, g ζ = (ζ⁻¹ * M (ζ⁻¹ ^ 2))⁻¹ := by
    intro ζ
    simp only [hg, hR]
    rw [mul_inv, inv_inv]
  have hgd : DifferentiableOn ℂ g {ζ | 1 < ‖ζ‖} := by
    refine differentiableOn_id.mul (hRd.comp ?_ fun ζ hζ => (hinv hζ).2.1)
    exact (differentiableOn_id.inv fun ζ hζ => (hinv hζ).2.2).pow 2
  have hgi : InjOn g {ζ | 1 < ‖ζ‖} := by
    intro x hx y hy hxy
    rw [hgeq, hgeq] at hxy
    exact inv_injective (hodd.2.1 (hinv hx).1 (hinv hy).1 (inv_injective hxy))
  let i : ℕ → ℕ := fun n => 2 * n + 1
  have hi : Function.Injective i := fun m n h => by
    simp only [i] at h
    omega
  let b : ℕ → ℂ := fun n => if Odd n then coeff ((n + 1) / 2) R else 0
  have hbi : ∀ n, b (i n) = coeff (n + 1) R := by
    intro n
    have h1 : Odd (2 * n + 1) := ⟨n, rfl⟩
    simp only [b, i, h1, if_true]
    congr 1
    omega
  have hb0 : ∀ n, n ∉ range i → b n = 0 := by
    intro n hn
    simp only [b]
    rw [if_neg]
    rintro ⟨m, hm⟩
    exact hn ⟨m, hm.symm⟩
  have hR0 : coeff 0 R = 1 := by simp [coeff, hR, hM0]
  have hsum : ∀ ζ : ℂ, 1 < ‖ζ‖ → HasSum (fun n : ℕ => b n * (ζ ^ n)⁻¹) (g ζ - ζ) := by
    intro ζ hζ
    obtain ⟨-, hζ2, hζ0⟩ := hinv hζ
    rw [← hi.hasSum_iff (fun n hn => by rw [hb0 n hn, zero_mul])]
    have h1 := ((hasSum_nat_add_iff' 1).2 (hasSum_coeff hRd hζ2)).mul_left ζ
    have h2 : ζ * (R (ζ⁻¹ ^ 2) - ∑ n ∈ Finset.range 1, coeff n R * (ζ⁻¹ ^ 2) ^ n) = g ζ - ζ := by
      simp only [Finset.sum_range_one, hR0, pow_zero, mul_one, hg]
      ring
    rw [h2] at h1
    refine h1.congr_fun fun n => ?_
    have h3 : (ζ ^ (2 * n + 1))⁻¹ = ζ * (ζ⁻¹ ^ 2) ^ (n + 1) := by
      rw [← pow_mul, inv_pow, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, pow_succ ζ (2 * n + 1),
        mul_inv, mul_left_comm, mul_inv_cancel₀ hζ0, mul_one]
    simp only [Function.comp_apply, hbi, i, h3]
    ring
  obtain ⟨hs, hle⟩ := hA g b hgd hgi hsum
  refine le_trans ?_ hle
  have h1 := hs.sum_le_tsum ((Finset.range N).map ⟨i, hi⟩) fun n _ => by positivity
  rw [Finset.sum_map] at h1
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_)) h1
  simp only [Function.Embedding.coeFn_mk, hbi]
  simp [i]

/-- Bieberbach's bound for the second coefficient. -/
theorem norm_coeff_two_le_two (hA : AreaTheorem) {F : ℂ → ℂ} (hF : IsS F) : ‖coeff 2 F‖ ≤ 2 := by
  obtain ⟨M, hM, hfac, hodd, -, -⟩ := exists_odd_square_factor hF
  have h1 := sum_reciprocal_factor_le_one hA hF hM hfac hodd 1
  rw [Finset.sum_range_one] at h1
  have h2 : ‖coeff 1 (fun w => (M w)⁻¹)‖ ≤ 1 := by
    refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
    simpa using h1
  rw [coeff_two_eq hM hfac (factor_ne_zero hM hodd).1, norm_mul, norm_neg, Complex.norm_ofNat]
  linarith

/-- The case of equality in Bieberbach's bound. -/
theorem bieberbachSecondRigidity (hA : AreaTheorem) : BieberbachSecondRigidity := by
  intro F hF h2
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  obtain ⟨M, hM, hfac, hodd, -, -⟩ := exists_odd_square_factor hF
  obtain ⟨hM0, hMne⟩ := factor_ne_zero hM hodd
  set R : ℂ → ℂ := fun w => (M w)⁻¹ with hR
  have hRd : DifferentiableOn ℂ R disk := hM.differentiableOn.fun_inv hMne
  have hn1 : ‖coeff 1 R‖ = 1 := by
    rw [coeff_two_eq hM hfac hM0, norm_mul, norm_neg, Complex.norm_ofNat] at h2
    linarith
  have hvan : ∀ k : ℕ, 1 ≤ k → coeff (k + 1) R = 0 := by
    intro k hk
    have h1 := sum_reciprocal_factor_le_one hA hF hM hfac hodd (k + 1)
    have h3 : ∑ n ∈ ({0, k} : Finset ℕ), (2 * (n : ℝ) + 1) * ‖coeff (n + 1) R‖ ^ 2 ≤ 1 := by
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => by positivity) h1
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn
      rw [Finset.mem_range]
      omega
    rw [Finset.sum_pair (by omega)] at h3
    simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, hn1, one_pow] at h3
    have h4 : (2 * (k : ℝ) + 1) * ‖coeff (k + 1) R‖ ^ 2 = 0 :=
      le_antisymm (by linarith) (by positivity)
    have h5 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h4).resolve_left h5))
  have hR0 : coeff 0 R = 1 := by simp [coeff, hR, hM0]
  have hform : ∀ w ∈ disk, R w = 1 + coeff 1 R * w := by
    intro w hw
    have h1 : HasSum (fun n : ℕ => coeff n R * w ^ n)
        (∑ n ∈ Finset.range 2, coeff n R * w ^ n) := by
      refine hasSum_sum_of_ne_finset_zero fun n hn => ?_
      rw [Finset.mem_range] at hn
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [hvan k (by omega), zero_mul]
    rw [(hasSum_coeff hRd hw).unique h1]
    simp [Finset.sum_range_succ, hR0]
  refine ⟨-coeff 1 R, by rw [norm_neg, hn1], fun z hz => ?_⟩
  have h1 : 1 - -coeff 1 R * z = R z := by rw [hform z hz]; ring
  change F z = z / (1 - -coeff 1 R * z) ^ 2
  rw [h1, hfac z hz]
  simp only [hR]
  rw [inv_pow, div_inv_eq_mul]

end Goodman.Planar
