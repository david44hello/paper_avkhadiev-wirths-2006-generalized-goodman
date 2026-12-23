-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.Planar.Chain
public import Goodman.Planar.RobertsonFromMilin
public import Goodman.Planar.SecondCoefficient
public import Goodman.CoefficientComposition
public import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.SubordinationStep
public import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.LoewnerMilin.LebedevMilin

@[expose] public section

/-! # Milin's inequality for all schlicht functions, by small steps of growing domains -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- The class of the source file and the class `IsS` agree. -/
theorem isSchlicht_iff_isS {f : ℂ → ℂ} : Complex.IsSchlicht f ↔ IsS f := by
  rw [Complex.isSchlicht_iff]
  exact ⟨fun h => ⟨h.1.analyticOnNhd isOpen_ball, h.2⟩, fun h => ⟨h.1.differentiableOn, h.2⟩⟩

/-- The logarithmic coefficients are the coefficients of a half logarithm. -/
theorem coeff_eq_logCoeff {f L : ℂ → ℂ}
    (hs : ∀ z ∈ ball (0 : ℂ) 1, HasSum (fun n : ℕ => Complex.logCoeff f n * z ^ n) (L z)) (k : ℕ) :
    coeff k L = Complex.logCoeff f k := by
  have hp : HasFPowerSeriesAt L (FormalMultilinearSeries.ofScalars ℂ (Complex.logCoeff f)) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
    simpa [FormalMultilinearSeries.coeff_ofScalars, mul_comm] using hs z hz
  have h1 := congrArg (fun p => p.coeff k) (hp.eq_formalMultilinearSeries
    hp.analyticAt.hasFPowerSeriesAt)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at h1
  rw [h1, coeff]

/-- Taylor coefficients converge along locally uniformly convergent sequences. -/
theorem tendsto_coeff {w : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hw : ∀ n, DifferentiableOn ℂ (w n) (ball 0 1))
    (hlim : TendstoLocallyUniformlyOn w g atTop (ball 0 1)) (k : ℕ) :
    Tendsto (fun n => coeff k (w n)) atTop (𝓝 (coeff k g)) := by
  have key : ∀ (k : ℕ) (w : ℕ → ℂ → ℂ) (g : ℂ → ℂ),
      (∀ n, DifferentiableOn ℂ (w n) (ball 0 1)) →
      TendstoLocallyUniformlyOn w g atTop (ball 0 1) →
      Tendsto (fun n => iteratedDeriv k (w n) 0) atTop (𝓝 (iteratedDeriv k g 0)) := by
    intro k
    induction k with
    | zero =>
      intro w g _ hlim
      simpa using hlim.tendsto_at (mem_ball_self one_pos)
    | succ k ih =>
      intro w g hw hlim
      simp only [iteratedDeriv_succ']
      exact ih _ _ (fun n => (hw n).deriv isOpen_ball)
        (hlim.deriv (Eventually.of_forall hw) isOpen_ball)
  exact (key k w g hw hlim).div_const _

/-- Logarithmic coefficients depend only on the values near the origin. -/
theorem logCoeff_congr {f g : ℂ → ℂ} (h : f =ᶠ[𝓝 0] g) (k : ℕ) :
    Complex.logCoeff f k = Complex.logCoeff g k := by
  have h1 : dslope f 0 =ᶠ[𝓝 (0 : ℂ)] dslope g 0 := by
    filter_upwards [h] with z hz
    rcases eq_or_ne z 0 with rfl | hz0
    · simp [dslope_same, h.deriv_eq]
    · simp [dslope_of_ne _ hz0, slope_def_field, hz, h.self_of_nhds]
  have h2 : (fun z => (1 / 2 : ℂ) * Complex.log (dslope f 0 z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z => (1 / 2 : ℂ) * Complex.log (dslope g 0 z) :=
    h1.mono fun z hz => by simp only [hz]
  rw [Complex.logCoeff_def, Complex.logCoeff_def, h2.iteratedDeriv_eq k]

/-- The recursion between Taylor coefficients and logarithmic coefficients of a schlicht
function. -/
theorem logCoeff_recursion {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (p : ℕ) :
    ((p + 1 : ℕ) : ℂ) * coeff (p + 2) f =
      ∑ k ∈ Finset.Icc 1 (p + 1),
        (k : ℂ) * (2 * Complex.logCoeff f k) * coeff (p + 2 - k) f := by
  obtain ⟨L, hL, -, hexp, hsum⟩ := hf.exists_holomorphic_half_log_dslope
  have h0 : ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := ball_mem_nhds _ one_pos
  have hLa : AnalyticAt ℂ L 0 := hL.analyticAt h0
  have hL2 : DifferentiableOn ℂ (fun z => 2 * L z) disk := hL.const_mul 2
  have hEa : AnalyticAt ℂ (fun z => Complex.exp (2 * L z)) 0 := (hL2.analyticAt h0).cexp
  have hfE : f =ᶠ[𝓝 0] fun z => z * Complex.exp (2 * L z) := by
    filter_upwards [h0] with z hz
    rw [hexp z hz]
    simpa [hf.map_zero] using (sub_smul_dslope f 0 z).symm
  have hshift : ∀ n : ℕ, coeff (n + 1) f = coeff n (fun z => Complex.exp (2 * L z)) := by
    intro n
    rw [coeff_congr_of_eventuallyEq hfE, coeff_mul_id hEa]
  have h2 : ∀ k : ℕ, coeff k (fun z => 2 * L z) = 2 * Complex.logCoeff f k := by
    intro k
    rw [coeff_fun_const_mul, coeff_eq_logCoeff hsum]
  have h3 := coeff_exp_recursion hL2 p
  rw [← hshift (p + 1)] at h3
  rw [h3]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Icc.1 hk
  rw [h2 k, ← hshift, show p + 1 - k + 1 = p + 2 - k by omega]

/-- Each logarithmic coefficient is given by the Taylor coefficients and by the earlier ones. -/
theorem logCoeff_succ_eq {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (p : ℕ) :
    Complex.logCoeff f (p + 1) = (((p + 1 : ℕ) : ℂ) * coeff (p + 2) f -
      ∑ k ∈ Finset.Icc 1 p, (k : ℂ) * (2 * Complex.logCoeff f k) * coeff (p + 2 - k) f) /
        (2 * ((p + 1 : ℕ) : ℂ)) := by
  have h1 : coeff 1 f = 1 := by simp [coeff, hf.deriv_zero]
  have h2 := logCoeff_recursion hf p
  rw [Finset.sum_Icc_succ_top (by omega), show p + 2 - (p + 1) = 1 by omega, h1] at h2
  have h3 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [h2, eq_div_iff (mul_ne_zero two_ne_zero h3)]
  ring

/-- Logarithmic coefficients converge if all Taylor coefficients converge. -/
theorem tendsto_logCoeff {w : ℕ → ℂ → ℂ} {g : ℂ → ℂ} (hw : ∀ n, Complex.IsSchlicht (w n))
    (hg : Complex.IsSchlicht g)
    (hlim : ∀ k, Tendsto (fun n => coeff k (w n)) atTop (𝓝 (coeff k g))) (k : ℕ) :
    Tendsto (fun n => Complex.logCoeff (w n) k) atTop (𝓝 (Complex.logCoeff g k)) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    cases k with
    | zero =>
      have h0 : ∀ f, Complex.IsSchlicht f → Complex.logCoeff f 0 = 0 := by
        intro f hf
        rw [Complex.logCoeff_def]
        simp [dslope_same, hf.deriv_zero]
      simp only [h0 _ (hw _), h0 _ hg]
      exact tendsto_const_nhds
    | succ p =>
      simp only [logCoeff_succ_eq (hw _), logCoeff_succ_eq hg]
      refine Tendsto.div_const (((hlim _).const_mul _).sub (tendsto_finsetSum _ fun k hk => ?_)) _
      have hk' := Finset.mem_Icc.1 hk
      exact (((ih k (by omega)).const_mul 2).const_mul _).mul (hlim _)

/-- The energy of the identity is at most zero. -/
theorem energy_id_nonpos (r : ℕ) {t : ℝ} (ht : 0 ≤ t) : Complex.deBrangesEnergy r id t ≤ 0 := by
  have h0 : ∀ k : ℕ, Complex.logCoeff id k = 0 := by
    intro k
    have h1 : (fun z : ℂ => (1 / 2 : ℂ) * Complex.log (dslope id 0 z)) = fun _ => 0 := by
      funext z
      rcases eq_or_ne z 0 with rfl | hz
      · simp [dslope_same]
      · simp [dslope_of_ne _ hz, slope_def_field, hz]
    rw [Complex.logCoeff_def, h1]
    simp
  rw [Complex.deBrangesEnergy_def]
  refine Finset.sum_nonpos fun k _ => ?_
  rw [h0 k]
  have h2 : 0 ≤ Real.deBrangesWeight r k t := Real.deBrangesWeight_nonneg r k ht
  have h3 : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
  simp only [norm_zero]
  nlinarith

/-- Milin's inequality for a bounded schlicht function. -/
theorem energy_nonpos_of_bounded {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) {T : ℝ} (hT : 0 ≤ T)
    (hb : ∀ z ∈ ball (0 : ℂ) 1, ‖f z‖ < Real.exp T) (r : ℕ) :
    Complex.deBrangesEnergy r f 0 ≤ 0 := by
  obtain ⟨M, hM0, hM⟩ := Complex.exists_subordination_step_deBrangesEnergy_bound r
  set c₀ : ℝ := Real.exp (-T) with hc₀
  have h₀ : 0 < c₀ := Real.exp_pos _
  have hw : IsSelfMap c₀ (fun z => (c₀ : ℂ) * f z) := by
    refine ⟨hf.differentiableOn.const_mul _, fun x hx y hy h => hf.injOn hx hy
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h₀.ne') h), fun z hz => ?_, by simp [hf.map_zero],
      ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
      calc c₀ * ‖f z‖ < c₀ * Real.exp T := mul_lt_mul_of_pos_left (hb z hz) h₀
        _ = 1 := by rw [hc₀, ← Real.exp_add]; simp
    · rw [deriv_const_mul _ (hf.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)),
        hf.deriv_zero, mul_one]
  have hsch : ∀ {c : ℝ} {k : ℂ → ℂ}, IsSelfMap c k →
      Complex.IsSchlicht (fun z => (c : ℂ)⁻¹ * k z) := by
    intro c k hk
    have hc : (c : ℂ) ≠ 0 := by
      rw [← hk.deriv_zero]
      exact deriv_ne_zero_of_injOn isOpen_ball hk.differentiableOn hk.injOn 0
        (mem_ball_self one_pos)
    refine Complex.isSchlicht_iff.2 ⟨hk.differentiableOn.const_mul _, fun x hx y hy h =>
      hk.injOn hx hy (mul_left_cancel₀ (inv_ne_zero hc) h), by simp [hk.map_zero], ?_⟩
    rw [deriv_const_mul _ (hk.differentiableOn.differentiableAt (ball_mem_nhds _ one_pos)),
      hk.deriv_zero, inv_mul_cancel₀ hc]
  have key := chain_principle
    (fun c k => Complex.deBrangesEnergy r (fun z => (c : ℂ)⁻¹ * k z) (T + Real.log c)) h₀
    ?_ ?_ ?_ hw
  · have h1 : (fun z => (c₀ : ℂ)⁻¹ * ((c₀ : ℂ) * f z)) = f := by
      funext z
      rw [inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 h₀.ne')]
    have h2 : T + Real.log c₀ = 0 := by rw [hc₀, Real.log_exp]; ring
    have h3 : (fun z => ((1 : ℝ) : ℂ)⁻¹ * id z) = (id : ℂ → ℂ) := by funext z; simp
    simp only [h1, h2, h3, Real.log_one, add_zero] at key
    exact key.trans (energy_id_nonpos r hT)
  · intro a w c g hc hw hg ha hlim
    have hc0 : 0 < c := h₀.trans_le hc
    have hcoeff : ∀ k, Tendsto (fun n => coeff k (fun z => (a n : ℂ)⁻¹ * w n z)) atTop
        (𝓝 (coeff k (fun z => (c : ℂ)⁻¹ * g z))) := by
      intro k
      simp only [coeff_fun_const_mul]
      refine Tendsto.mul ?_ (tendsto_coeff (fun n => (hw n).differentiableOn) hlim k)
      exact ((Complex.continuous_ofReal.tendsto c).comp ha).inv₀ (Complex.ofReal_ne_zero.2 hc0.ne')
    have hlog := tendsto_logCoeff (fun n => hsch (hw n)) (hsch hg) hcoeff
    simp only [Complex.deBrangesEnergy_def]
    refine tendsto_finsetSum _ fun k hk => ?_
    have hk' := Finset.mem_Icc.1 hk
    refine Tendsto.mul ((((hlog k).norm.pow 2).const_mul _).sub_const _) ?_
    have h1 : Tendsto (fun n => T + Real.log (a n)) atTop (𝓝 (T + Real.log c)) :=
      tendsto_const_nhds.add ((Real.continuousAt_log hc0.ne').tendsto.comp ha)
    exact (Real.hasDerivAt_deBrangesWeight hk'.1 hk'.2 _).continuousAt.tendsto.comp h1
  · refine ⟨M / c₀ ^ 2, c₀ / 10, by positivity, by positivity, ?_⟩
    intro c d w k hc hcd hδ hw hk himg
    have hc0 : 0 < c := h₀.trans_le hc
    have hd0 : 0 < d := hc0.trans hcd
    have hlogc : 0 ≤ T + Real.log c := by
      have h1 := Real.log_le_log h₀ hc
      rw [hc₀, Real.log_exp] at h1
      linarith
    have hlt : Real.log c < Real.log d := Real.log_lt_log hc0 hcd
    have hle : Real.log d - Real.log c ≤ (d - c) / c₀ := by
      rw [← Real.log_div hd0.ne' hc0.ne']
      calc Real.log (d / c) ≤ d / c - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = (d - c) / c := by field_simp
        _ ≤ (d - c) / c₀ := div_le_div_of_nonneg_left (by linarith) h₀ hc
    have hscale : ∀ {e : ℝ} {v : ℂ → ℂ}, 0 < e →
        (fun z => Complex.exp ((T + Real.log e : ℝ) : ℂ) * ((e : ℂ)⁻¹ * v z)) =
          fun z => (Real.exp T : ℂ) * v z := by
      intro e v he
      funext z
      rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log he, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.2 he.ne']
    have h1 := hM (g₁ := fun z => (c : ℂ)⁻¹ * w z) (g₂ := fun z => (d : ℂ)⁻¹ * k z)
      (t₁ := T + Real.log c) (t₂ := T + Real.log d) (hsch hw) (hsch hk) hlogc (by linarith)
      (by
        have h2 : (d - c) / c₀ ≤ 1 / 10 := by
          rw [div_le_iff₀ h₀]
          linarith
        linarith)
      (by
        rw [hscale hc0, hscale hd0]
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨y, hy, hyz⟩ := himg ⟨z, hz, rfl⟩
        exact ⟨y, hy, by simp only [hyz]⟩)
    have h2 : (T + Real.log d - (T + Real.log c)) ^ 2 ≤ ((d - c) / c₀) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h3 : M * (T + Real.log d - (T + Real.log c)) ^ 2 ≤ M / c₀ ^ 2 * (d - c) ^ 2 := by
      calc _ ≤ M * ((d - c) / c₀) ^ 2 := mul_le_mul_of_nonneg_left h2 hM0
        _ = _ := by rw [div_pow]; ring
    linarith
  · intro k hk
    have h1 : (fun z => ((1 : ℝ) : ℂ)⁻¹ * k z) =ᶠ[𝓝 0] fun z => ((1 : ℝ) : ℂ)⁻¹ * id z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz
      rw [hk hz]
    simp only [Complex.deBrangesEnergy_def, logCoeff_congr h1]

/-- **Milin's inequality** for all schlicht functions. -/
theorem milin_inequality {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) (r : ℕ) :
    ∑ k ∈ Finset.Icc 1 r, ((r + 1 - k : ℕ) : ℝ) *
      ((k : ℝ) * ‖Complex.logCoeff f k‖ ^ 2 - 1 / (k : ℝ)) ≤ 0 := by
  let ρ : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hρ0 : ∀ n, 0 < ρ n := fun n => by
    have h1 : 1 / ((n : ℝ) + 2) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    simp only [ρ]
    linarith
  have hρ1 : ∀ n, ρ n < 1 := fun n => by
    have h1 : 0 < 1 / ((n : ℝ) + 2) := by positivity
    simp only [ρ]
    linarith
  have hρl : Tendsto ρ atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa [ρ] using tendsto_const_nhds.sub h1
  have hneg : ∀ n, ∑ k ∈ Finset.Icc 1 r, ((r + 1 - k : ℕ) : ℝ) *
      ((k : ℝ) * ((ρ n) ^ k * ‖Complex.logCoeff f k‖) ^ 2 - 1 / (k : ℝ)) ≤ 0 := by
    intro n
    have hsub : closedBall (0 : ℂ) (ρ n) ⊆ ball 0 1 := closedBall_subset_ball (hρ1 n)
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) (ρ n)).exists_bound_of_continuousOn
      (hf.differentiableOn.continuousOn.mono hsub)
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (mem_closedBall_self (hρ0 n).le))
    have h1 := energy_nonpos_of_bounded (Complex.isSchlicht_radialDilation hf (hρ0 n) (hρ1 n))
      (T := C / ρ n) (div_nonneg hC0 (hρ0 n).le) (fun z hz => by
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
        have h2 : (ρ n : ℂ) * z ∈ closedBall (0 : ℂ) (ρ n) := by
          rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (hρ0 n).le]
          exact mul_le_of_le_one_right (hρ0 n).le hz1.le
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hρ0 n).le]
        calc (ρ n)⁻¹ * ‖f ((ρ n : ℂ) * z)‖ ≤ (ρ n)⁻¹ * C :=
              mul_le_mul_of_nonneg_left (hC _ h2) (inv_nonneg.2 (hρ0 n).le)
          _ = C / ρ n := by rw [div_eq_inv_mul]
          _ < Real.exp (C / ρ n) := by linarith [Real.add_one_le_exp (C / ρ n)]) r
    rw [Complex.deBrangesEnergy_def] at h1
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)) h1
    have hk' := Finset.mem_Icc.1 hk
    rw [Real.deBrangesWeight_zero hk'.1 hk'.2, Complex.logCoeff_radialDilation hf (hρ0 n) (hρ1 n),
      norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ0 n).le, mul_comm]
  have hcont : Continuous fun x : ℝ => ∑ k ∈ Finset.Icc 1 r, ((r + 1 - k : ℕ) : ℝ) *
      ((k : ℝ) * (x ^ k * ‖Complex.logCoeff f k‖) ^ 2 - 1 / (k : ℝ)) := by fun_prop
  have hl := le_of_tendsto' ((hcont.tendsto 1).comp hρl) hneg
  simpa only [one_pow, one_mul] using hl

/-- Milin's inequality in the form that is needed for Robertson's inequality. -/
theorem milinInequality : MilinInequality := by
  intro F hF
  have hF' : Complex.IsSchlicht F := isSchlicht_iff_isS.2 hF
  obtain ⟨L, hL, hL0, hexp, hsum⟩ := hF'.exists_holomorphic_half_log_dslope
  refine ⟨L, hL, hL0, hexp, fun r => ?_⟩
  simp only [coeff_eq_logCoeff hsum]
  exact milin_inequality hF' r

/-- **Robertson's inequality**, without any hypothesis. -/
theorem robertson : Robertson :=
  robertson_of_milin (fun α β h0 hrec r => Complex.lebedev_milin_exp_inequality α β h0 hrec r)
    milinInequality

end Goodman.Planar
