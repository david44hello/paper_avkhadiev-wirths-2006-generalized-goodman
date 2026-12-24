/- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE. -/
module

public import Goodman.PlaneDegree.UnivalentArea

/-!
# The area inequality for a polynomial of a meromorphic univalent function

Let `H(z) = 1/z + h(z)` be injective in the punctured disc, with `h` holomorphic in the disc, and let
`P` be a polynomial. Then `P(H(z)) = ∑ λ_j z^{-j} + k(z)` with `k` holomorphic in the disc, and the area
integral of `|k'|²` is at most the one of the principal part, reflected at the circle `|z| = r`.
-/

@[expose] public section

namespace Goodman.PlaneDegree

open Complex Metric MeasureTheory Set Polynomial
open OAI.Brennan
open ComplexConjugate

/-- The winding number of a constant curve is zero. -/
theorem winding_constant (c : ℂ) (hc : c ≠ 0) (η : C(unitInterval, ℂ)) (hη : ∀ t, η t = c) :
    windingNumber η = 0 := by
  have he : η = ContinuousMap.const unitInterval c := by
    ext t
    exact hη t
  rw [he]
  refine windingNumber_eq_of_logIncrement rfl ?_
  simpa using hasLogIncrement_constant c hc

/-- The winding number of a product of the curves `G - a` is not positive, if none of the curves
winds positively around `0`. -/
theorem winding_multiset (G : C(unitInterval, ℂ)) (hG : G 1 = G 0) (c : ℂ) (hc : c ≠ 0)
    (s : Multiset ℂ) :
    (∀ a ∈ s, (∀ t, G t - a ≠ 0) ∧ windingNumber (G - ContinuousMap.const unitInterval a) ≤ 0) →
    ∀ η : C(unitInterval, ℂ), (∀ t, η t = c * (s.map fun a => G t - a).prod) →
      windingNumber η ≤ 0 := by
  induction s using Multiset.induction_on with
  | empty =>
    intro _ η hη
    exact (winding_constant c hc η fun t => by simpa using hη t).le
  | cons a s ih =>
    intro hs η hη
    have hcont : Continuous fun t => c * (s.map fun a => G t - a).prod :=
      continuous_const.mul
        (continuous_multiset_prod s fun b _ => G.continuous.sub continuous_const)
    have h1 := ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)) ⟨_, hcont⟩ fun _ => rfl
    obtain ⟨h2, h3⟩ := hs a (Multiset.mem_cons_self a s)
    have he : η = (G - ContinuousMap.const unitInterval a) *
        ⟨fun t => c * (s.map fun a => G t - a).prod, hcont⟩ := by
      ext t
      rw [hη t]
      simp only [Multiset.map_cons, Multiset.prod_cons, ContinuousMap.mul_apply,
        ContinuousMap.sub_apply, ContinuousMap.const_apply, ContinuousMap.coe_mk]
      ring
    have h4 : ∀ t, c * (s.map fun a => G t - a).prod ≠ 0 := by
      intro t
      refine mul_ne_zero hc (Multiset.prod_ne_zero ?_)
      intro h0
      obtain ⟨b, hb, hb0⟩ := Multiset.mem_map.1 h0
      exact (hs b (Multiset.mem_cons_of_mem hb)).1 t hb0
    rw [he, windingNumber_mul _ _ (by simp [hG]) (by simp [hG]) h2 h4]
    exact add_nonpos h3 h1

/-- The boundary curve of `P ∘ H` on the circle `|z| = r` winds around no point positively. -/
theorem winding_polynomial_le_zero {h H : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hH : DifferentiableOn ℂ H (ball 0 1 \ {0}))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z)
    (hHd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, deriv H z ≠ 0) (hHi : InjOn H (ball 0 1 \ {0}))
    (P : ℂ[X]) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (ξ : ℂ) (η : C(unitInterval, ℂ))
    (hη : ∀ t, η t = P.eval (H ((r : ℂ) * circleLoop t)) - ξ) (h0 : ∀ t, η t ≠ 0) :
    windingNumber η ≤ 0 := by
  have hmem : ∀ t : unitInterval, (r : ℂ) * circleLoop t ∈ ball (0 : ℂ) 1 \ {0} := by
    intro t
    have he : ‖(r : ℂ) * circleLoop t‖ = r := by simp [abs_of_pos hr]
    refine ⟨by rw [mem_ball_zero_iff, he]; exact hr1, ?_⟩
    exact norm_pos_iff.1 (by rw [he]; exact hr)
  let G : C(unitInterval, ℂ) :=
    ⟨fun t => H ((r : ℂ) * circleLoop t), hH.continuousOn.comp_continuous (by fun_prop) hmem⟩
  have hG : G 1 = G 0 := by simp [G]
  have hsplit : (P - C ξ).Splits := IsAlgClosed.splits _
  have heval : ∀ t, η t = (P - C ξ).leadingCoeff *
      ((P - C ξ).roots.map fun a => G t - a).prod := by
    intro t
    rw [hη t, ← hsplit.eval_eq_prod_roots (G t)]
    simp [G]
  have hQ : P - C ξ ≠ 0 := by
    intro h
    exact h0 0 (by rw [hη 0, ← eval_C (a := ξ) (x := H ((r : ℂ) * circleLoop 0)), ← eval_sub, h,
      eval_zero])
  refine winding_multiset G hG _ (leadingCoeff_ne_zero.2 hQ) _ (fun a ha => ?_) η heval
  have hne : ∀ t, G t - a ≠ 0 := by
    intro t h
    refine h0 t ?_
    have hroot := (mem_roots hQ).1 ha
    rw [IsRoot.def, eval_sub, eval_C] at hroot
    rw [hη t, ← hroot, ← sub_eq_zero.1 h]
    simp [G]
  refine ⟨hne, ?_⟩
  have haH : a ∉ H '' sphere 0 r := by
    rintro ⟨z, hz, hza⟩
    have hz' : ‖z‖ = r := by simpa using hz
    obtain ⟨θ, hθ⟩ : ∃ θ ∈ Icc (0 : ℝ) 1, z = r * exp ((2 * Real.pi * θ : ℝ) * I) := by
      have h1 : z = ‖z‖ * exp (arg z * I) := (norm_mul_exp_arg_mul_I z).symm
      have hpi := Real.pi_pos
      rcases le_or_gt 0 (arg z) with h2 | h2
      · refine ⟨arg z / (2 * Real.pi), ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_le_one (by positivity)]
          linarith [arg_le_pi z]
        · rw [mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0), ← hz']
          exact h1
      · refine ⟨arg z / (2 * Real.pi) + 1, ⟨?_, ?_⟩, ?_⟩
        · have := neg_pi_lt_arg z
          have h3 : -1 ≤ arg z / (2 * Real.pi) := by
            rw [le_div_iff₀ (by positivity)]
            linarith
          linarith
        · have : arg z / (2 * Real.pi) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2.le (by positivity)
          linarith
        · have h4 : ((2 * Real.pi * (arg z / (2 * Real.pi) + 1) : ℝ) : ℂ) * I =
              arg z * I + 2 * Real.pi * I := by
            rw [mul_add, mul_div_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
            push_cast
            ring
          rw [h4, exp_add, exp_two_pi_mul_I, mul_one, ← hz']
          exact h1
    refine hne ⟨θ, hθ.1⟩ (sub_eq_zero.2 ?_)
    rw [← hza]
    exact congrArg H hθ.2.symm
  exact meromorphic_boundary_winding_le_zero hh hH hdef hHd hHi hr hr1 a haH

/-- The area inequality for `P ∘ H`. -/
theorem polynomial_area {h H : ℂ → ℂ} (hh : DifferentiableOn ℂ h (ball 0 1))
    (hH : DifferentiableOn ℂ H (ball 0 1 \ {0}))
    (hdef : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 → H z = z⁻¹ + h z)
    (hHd : ∀ z ∈ ball (0 : ℂ) 1 \ {0}, deriv H z ≠ 0) (hHi : InjOn H (ball 0 1 \ {0}))
    (P : ℂ[X]) (M : ℕ) (lam : ℕ → ℂ) (k : ℂ → ℂ) (hk : DifferentiableOn ℂ k (ball 0 1))
    (hP : ∀ z ∈ ball (0 : ℂ) 1, z ≠ 0 →
      P.eval (H z) = (∑ j ∈ Finset.range M, lam j * z⁻¹ ^ j) + k z)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∫ z in closedBall (0 : ℂ) r, ‖deriv k z‖ ^ 2 ≤
      ∫ z in closedBall (0 : ℂ) r,
        ‖∑ j ∈ Finset.range M, (j : ℂ) * (conj (lam j) / (r : ℂ) ^ (2 * j)) * z ^ (j - 1)‖ ^ 2 := by
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  set K : Set ℂ := closedBall 0 r with hKdef
  have hKU : K ⊆ ball 0 1 := closedBall_subset_ball hr1
  let q : ℂ → ℂ := fun w => ∑ j ∈ Finset.range M, lam j / (r : ℂ) ^ (2 * j) * w ^ j
  let q' : ℂ → ℂ := fun w =>
    ∑ j ∈ Finset.range M, lam j / (r : ℂ) ^ (2 * j) * ((j : ℂ) * w ^ (j - 1))
  have hq : ∀ w, HasDerivAt q (q' w) w := by
    intro w
    refine HasDerivAt.fun_sum fun j _ => ?_
    exact (hasDerivAt_pow j w).const_mul _
  let x : ℂ → ℂ := fun z => q (conj z) + k z
  have hxD : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt x
      (((ContinuousLinearMap.toSpanSingleton ℂ (q' (conj z))).restrictScalars ℝ).comp
        (conjCLE : ℂ →L[ℝ] ℂ) +
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv k z)).restrictScalars ℝ) z := by
    intro z hz
    have h1 : HasFDerivAt q ((ContinuousLinearMap.toSpanSingleton ℂ (q' (conj z))).restrictScalars ℝ)
        (conj z) := (hq (conj z)).hasFDerivAt.restrictScalars ℝ
    have h2 : HasFDerivAt (fun z : ℂ => conj z) (conjCLE : ℂ →L[ℝ] ℂ) z := conjCLE.hasFDerivAt
    have h3 := ((hk z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ
    exact (HasFDerivAt.comp z h1 h2).add h3
  have hx (z) (hz : z ∈ ball (0 : ℂ) 1) : ContDiffAt ℝ 2 x z := by
    have h1 : ContDiff ℝ 2 fun z : ℂ => q (conj z) := by
      have h2 : ContDiff ℂ 2 q := by
        refine ContDiff.sum fun j _ => ?_
        exact contDiff_const.mul (contDiff_id.pow j)
      exact (h2.restrict_scalars ℝ).comp conjCLE.contDiff
    exact h1.contDiffAt.add ((hk.analyticOnNhd isOpen_ball z hz).contDiffAt.restrict_scalars ℝ)
  obtain ⟨X, hXc, hX⟩ := smooth_extension_near_compact (isCompact_closedBall 0 r)
    isOpen_ball hKU hx
  have hXval (z) (hz : z ∈ K) : X z = x z := (hX z hz).self_of_nhds
  have hb (z) (hz : ‖z‖ = r) : X z = P.eval (H z) := by
    have hzK : z ∈ K := by rw [hKdef, mem_closedBall_zero_iff, hz]
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [hz]; exact hr)
    rw [hXval z hzK, hP z (hKU hzK) hz0]
    change q (conj z) + k z = _
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : z * conj z = (r : ℂ) ^ 2 := by
      rw [mul_conj, normSq_eq_norm_sq, hz]
      push_cast
      rfl
    have h2 : z⁻¹ = conj z / (r : ℂ) ^ 2 := by
      rw [← h1]
      have : conj z ≠ 0 := (_root_.map_ne_zero _).2 hz0
      field_simp
    rw [h2, div_pow, pow_mul]
    ring
  have hw (ξ) (hξ : ξ ∉ X '' sphere 0 r) :
      windingNumber (⟨fun t => X ((r : ℂ) * circleLoop t) - ξ, by fun_prop⟩) ≤ 0 := by
    have hn : ∀ t : unitInterval, ‖(r : ℂ) * circleLoop t‖ = r := by
      intro t
      simp [abs_of_pos hr]
    refine winding_polynomial_le_zero hh hH hdef hHd hHi P hr hr1 ξ _ (fun t => ?_) (fun t => ?_)
    · change X ((r : ℂ) * circleLoop t) - ξ = _
      rw [hb _ (hn t)]
    · change X ((r : ℂ) * circleLoop t) - ξ ≠ 0
      intro h
      exact hξ ⟨_, by simpa using hn t, sub_eq_zero.1 h⟩
  have hi := integral_jacobian_nonpos_of_boundary_winding (hXc.of_le (by norm_num)) hr hw
  have hdet (z) (hz : z ∈ K) : LinearMap.det (fderiv ℝ X z).toLinearMap =
      ‖deriv k z‖ ^ 2 - ‖q' (conj z)‖ ^ 2 := by
    rw [(hX z hz).fderiv_eq, (hxD z (hKU hz)).fderiv, determinant_complex_real,
      ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
      ContinuousLinearEquiv.coe_coe, conjCLE_apply, smul_eq_mul, map_one, one_mul, conj_I,
      normSq_apply, add_re, add_im, mul_re, mul_im, neg_re, neg_im, I_re, I_im]
    ring
  have hnorm (z : ℂ) : ‖q' (conj z)‖ =
      ‖∑ j ∈ Finset.range M, (j : ℂ) * (conj (lam j) / (r : ℂ) ^ (2 * j)) * z ^ (j - 1)‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_mul, map_div₀, map_pow, conj_ofReal, map_natCast, conj_conj]
    ring
  have hq'c : Continuous fun z : ℂ => q' (conj z) := by
    refine Continuous.comp (g := q') ?_ continuous_conj
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_const.mul (continuous_pow _))
  have hint1 : IntegrableOn (fun z => ‖deriv k z‖ ^ 2) K :=
    (((hk.deriv isOpen_ball).continuousOn.mono hKU).norm.pow 2).integrableOn_compact
      (isCompact_closedBall 0 r)
  have hint2 : IntegrableOn (fun z => ‖q' (conj z)‖ ^ 2) K :=
    (hq'c.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall 0 r)
  rw [setIntegral_congr_fun measurableSet_closedBall hdet, integral_sub hint1 hint2] at hi
  simp only [hnorm] at hi
  exact sub_nonpos.1 hi

end Goodman.PlaneDegree
