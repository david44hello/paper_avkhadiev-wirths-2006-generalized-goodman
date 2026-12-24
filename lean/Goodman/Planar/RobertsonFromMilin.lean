-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.SquareDescent

@[expose] public section

/-! # Robertson's inequality from Milin's inequality -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- Milin's inequality for the half logarithm `L` of `F z / z`, for all schlicht `F`. -/
def MilinInequality : Prop :=
  ∀ F : ℂ → ℂ, IsS F → ∃ L : ℂ → ℂ, DifferentiableOn ℂ L disk ∧ L 0 = 0 ∧
    (∀ z ∈ disk, Complex.exp (2 * L z) = dslope F 0 z) ∧
    ∀ r : ℕ, ∑ k ∈ Finset.Icc 1 r,
      ((r + 1 - k : ℕ) : ℝ) * ((k : ℝ) * ‖coeff k L‖ ^ 2 - 1 / (k : ℝ)) ≤ 0

/-- The second Lebedev-Milin inequality. -/
def LebedevMilinInequality : Prop :=
  ∀ α β : ℕ → ℂ, β 0 = 1 →
    (∀ p : ℕ, ((p + 1 : ℕ) : ℂ) * β (p + 1) =
      ∑ k ∈ Finset.Icc 1 (p + 1), (k : ℂ) * α k * β (p + 1 - k)) →
    ∀ r : ℕ, ∑ m ∈ Finset.range (r + 1), ‖β m‖ ^ 2 ≤
      ((r + 1 : ℕ) : ℝ) * Real.exp ((1 / ((r + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 r,
          ((r + 1 - k : ℕ) : ℝ) * ((k : ℝ) * ‖α k‖ ^ 2 - 1 / (k : ℝ)))

-- The origin belongs to the unit disk.
private lemma zero_mem_disk : (0 : ℂ) ∈ disk := by
  simp [disk]

-- The unit disk is open.
private lemma disk_isOpen : IsOpen disk := by
  exact isOpen_ball

-- The exponential of a holomorphic function is analytic on the disk.
private lemma exp_analytic_on_disk {L : ℂ → ℂ}
    (hL : DifferentiableOn ℂ L disk) :
    AnalyticOnNhd ℂ (fun z => Complex.exp (L z)) disk := by
  have hLa : AnalyticOnNhd ℂ L disk := hL.analyticOnNhd disk_isOpen
  intro z hz
  have hLz : AnalyticAt ℂ L z := hLa z hz
  first
  | exact hLz.cexp
  | exact (Complex.analyticAt_exp (L z)).comp hLz
  | exact Complex.analyticAt_exp.comp hLz
  | fun_prop

-- Equal germs have equal Taylor coefficients.
private lemma coeff_eq_of_eventuallyEq (n : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) :
    coeff n f = coeff n g := by
  unfold coeff
  exact congrArg (fun a : ℂ => a / (n.factorial : ℂ)) (h.iteratedDeriv_eq n)

-- Differentiation shifts Taylor coefficients and multiplies by the new index.
private lemma coeff_deriv (n : ℕ) (f : ℂ → ℂ) :
    coeff n (deriv f) = ((n + 1 : ℕ) : ℂ) * coeff (n + 1) f := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero n
  have hfac : (n.factorial : ℂ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero n
  simp only [coeff, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
  field_simp [hn, hfac] <;> ring

/-- An odd schlicht function is `z * exp (L (z ^ 2))` with the half logarithm `L` of the schlicht
function that belongs to it. -/
theorem eq_mul_exp_of_square_descent {φ F L : ℂ → ℂ} (hφ : IsS φ) (hF : IsS F)
    (hsq : ∀ z ∈ disk, F (z ^ 2) = φ z ^ 2) (hL : DifferentiableOn ℂ L disk) (hL0 : L 0 = 0)
    (hexp : ∀ z ∈ disk, Complex.exp (2 * L z) = dslope F 0 z) :
    ∀ z ∈ disk, φ z = z * Complex.exp (L (z ^ 2)) := by
  set χ : ℂ → ℂ := fun z => z * Complex.exp (L (z ^ 2)) with hχ
  have h0 : (0 : ℂ) ∈ disk := mem_ball_self one_pos
  have hopen : IsOpen disk := isOpen_ball
  have hsqm : ∀ {z : ℂ}, z ∈ disk → z ^ 2 ∈ disk := by
    intro z hz
    rw [disk, mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
  have hed : DifferentiableOn ℂ (fun z => Complex.exp (L (z ^ 2))) disk :=
    (hL.comp (differentiableOn_id.pow 2) fun z hz => hsqm hz).cexp
  have hχd : DifferentiableOn ℂ χ disk := differentiableOn_id.mul hed
  have hχsq : ∀ z ∈ disk, χ z ^ 2 = φ z ^ 2 := by
    intro z hz
    have h1 := sub_smul_dslope F 0 (z ^ 2)
    rw [hF.2.2.1, sub_zero, sub_zero, smul_eq_mul, ← hexp _ (hsqm hz)] at h1
    rw [← hsq z hz, ← h1, hχ, two_mul, Complex.exp_add]
    ring
  have hχ1 : HasDerivAt χ 1 0 := by
    have h1 := (hasDerivAt_id' (0 : ℂ)).fun_mul
      (hed.differentiableAt (hopen.mem_nhds h0)).hasDerivAt
    refine h1.congr_deriv ?_
    simp [hL0]
  have hφ1 : HasDerivAt φ 1 0 := by
    rw [← hφ.2.2.2]
    exact (hφ.1 0 h0).differentiableAt.hasDerivAt
  have hsum : HasDerivAt (fun z => φ z + χ z) 2 0 :=
    (hφ1.fun_add hχ1).congr_deriv one_add_one_eq_two
  have hsum0 : φ 0 + χ 0 = 0 := by simp [hφ.2.2.1, hχ]
  have hev : φ =ᶠ[𝓝 0] χ := by
    have h1 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), φ z + χ z ≠ 0 := hsum.eventually_ne two_ne_zero
    filter_upwards [eventually_nhdsWithin_iff.1 h1, hopen.mem_nhds h0] with z hz hzd
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [hφ.2.2.1, hχ]
    · have h2 : (φ z - χ z) * (φ z + χ z) = 0 := by linear_combination -hχsq z hzd
      exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right (hz hz0))
  exact hφ.1.eqOn_of_preconnected_of_eventuallyEq (hχd.analyticOnNhd hopen)
    (convex_ball (0 : ℂ) 1).isPreconnected h0 hev

/-- The recursion for the coefficients of an exponential. -/
theorem coeff_exp_recursion {L : ℂ → ℂ} (hL : DifferentiableOn ℂ L disk) (p : ℕ) :
    ((p + 1 : ℕ) : ℂ) * coeff (p + 1) (fun z => Complex.exp (L z)) =
      ∑ k ∈ Finset.Icc 1 (p + 1),
        (k : ℂ) * coeff k L * coeff (p + 1 - k) (fun z => Complex.exp (L z)) := by
  have hLa : AnalyticOnNhd ℂ L disk := hL.analyticOnNhd disk_isOpen
  have hEa : AnalyticOnNhd ℂ (fun z => Complex.exp (L z)) disk :=
    exp_analytic_on_disk hL
  have hderiv :
      deriv (fun z => Complex.exp (L z)) =ᶠ[𝓝 (0 : ℂ)]
        (fun z => deriv L z * Complex.exp (L z)) := by
    filter_upwards [disk_isOpen.mem_nhds zero_mem_disk] with z hz
    have hLz : DifferentiableAt ℂ L z :=
      (hL z hz).differentiableAt (disk_isOpen.mem_nhds hz)
    have hd :
        deriv (fun w => Complex.exp (L w)) z =
          Complex.exp (L z) * deriv L z := by
      simpa only [Function.comp_def] using
        ((Complex.hasDerivAt_exp (L z)).comp z hLz.hasDerivAt).deriv
    exact hd.trans (mul_comm _ _)
  calc
    ((p + 1 : ℕ) : ℂ) * coeff (p + 1) (fun z => Complex.exp (L z)) =
        coeff p (deriv (fun z => Complex.exp (L z))) :=
      (coeff_deriv p (fun z => Complex.exp (L z))).symm
    _ = coeff p (fun z => deriv L z * Complex.exp (L z)) :=
      coeff_eq_of_eventuallyEq p hderiv
    _ = ∑ j ∈ Finset.range (p + 1),
        coeff j (deriv L) * coeff (p - j) (fun z => Complex.exp (L z)) :=
      coeff_product_convolution p (hLa 0 zero_mem_disk).deriv
        (hEa 0 zero_mem_disk)
    _ = ∑ k ∈ Finset.Icc 1 (p + 1),
        (k : ℂ) * coeff k L *
          coeff (p + 1 - k) (fun z => Complex.exp (L z)) := by
      refine Finset.sum_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        apply Finset.mem_Icc.mpr
        constructor <;> omega
      · intro i hi j hj hij
        omega
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        refine ⟨k - 1, ?_, ?_⟩
        · apply Finset.mem_range.mpr
          omega
        · omega
      · intro j hj
        have hsub : p + 1 - (j + 1) = p - j := by
          omega
        rw [coeff_deriv j L, hsub]

/-- **Robertson's inequality** from Milin's inequality and the Lebedev-Milin inequality. -/
theorem robertson_of_milin (hLM : LebedevMilinInequality) (hM : MilinInequality) :
    Robertson := by
  intro φ hφ hodd k hk
  obtain ⟨F, hF, hsq⟩ := exists_square_descent hφ hodd
  obtain ⟨L, hL, hL0, hexp, hmilin⟩ := hM F hF
  have hEa : AnalyticOnNhd ℂ (fun z => Complex.exp (L z)) disk :=
    exp_analytic_on_disk hL
  have heq : ∀ z ∈ disk, φ z = z * Complex.exp (L (z ^ 2)) :=
    eq_mul_exp_of_square_descent hφ hF hsq hL hL0 hexp
  have hnear :
      φ =ᶠ[𝓝 (0 : ℂ)] (fun z => z * Complex.exp (L (z ^ 2))) := by
    filter_upwards [disk_isOpen.mem_nhds zero_mem_disk] with z hz
    exact heq z hz
  have hcoeff (j : ℕ) :
      coeff (2 * j + 1) φ = coeff j (fun z => Complex.exp (L z)) := by
    calc
      coeff (2 * j + 1) φ =
          coeff (2 * j + 1) (fun z => z * Complex.exp (L (z ^ 2))) :=
        coeff_eq_of_eventuallyEq (2 * j + 1) hnear
      _ = coeff j (fun z => Complex.exp (L z)) :=
        coeff_odd_square_pullback j hEa
  have hbeta0 : coeff 0 (fun z => Complex.exp (L z)) = 1 := by
    simp [coeff, hL0]
  have hbound := hLM (fun j => coeff j L)
    (fun j => coeff j (fun z => Complex.exp (L z))) hbeta0
    (fun p => coeff_exp_recursion hL p) (k - 1)
  have hsum := hmilin (k - 1)
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  simp only [hsub] at hbound hsum
  calc
    (∑ j ∈ Finset.range k, ‖coeff (2 * j + 1) φ‖ ^ 2) =
        ∑ j ∈ Finset.range k, ‖coeff j (fun z => Complex.exp (L z))‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hcoeff j]
    _ ≤ _ := hbound
    _ ≤ (k : ℝ) := by
      calc
        _ ≤ (k : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsum))
            (by positivity)
        _ = _ := mul_one _

end Goodman.Planar
