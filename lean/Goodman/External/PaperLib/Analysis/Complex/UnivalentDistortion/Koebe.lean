-- Taken from https://github.com/google-deepmind/formal-papers, commit bad099820035dac0f20e8ee86ef297a3174c1c3e,
-- file PaperLib/Analysis/Complex/UnivalentDistortion/Koebe.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
import Goodman.External.TauCeti.Analysis.Complex.Conformal.LocalDegree
import Goodman.External.TauCeti.Analysis.Complex.Conformal.Moebius
public import Goodman.External.TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-! # Extremality of Koebe Rotations, Odd Square-Root Lift, and Möbius Renormalization -/

public section

open Filter Metric Set
open scoped Topology

namespace Complex

/-! ### Extremality of Koebe rotations, odd square-root lift, and Möbius renormalization -/

/-- Unit-disc Möbius renormalization of $f : \mathbb{C} \to \mathbb{C}$ at $z_0 \in \mathbb{C}$:
$F_{z_0}(w) = \frac{f((w + z_0) / (1 + \overline{z_0} w)) - f(z_0)}{(1 - |z_0|^2) f'(z_0)}$. -/
noncomputable def moebiusRenorm (f : ℂ → ℂ) (z₀ w : ℂ) : ℂ :=
  (f ((w + z₀) / (1 + starRingEnd ℂ z₀ * w)) - f z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀)

/-- Pointwise evaluation formula for `Complex.moebiusRenorm f z₀ w`. -/
@[simp, grind =] theorem moebiusRenorm_apply (f : ℂ → ℂ) (z₀ w : ℂ) : moebiusRenorm f z₀ w =
    (f ((w + z₀) / (1 + starRingEnd ℂ z₀ * w)) - f z₀) / ((1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀) := by
  rfl

/-- Every unit-disc Möbius renormalization vanishes at the origin. -/
theorem moebiusRenorm_zero_right (f : ℂ → ℂ) (z₀ : ℂ) : moebiusRenorm f z₀ 0 = 0 := by
  simp

private lemma moebiusRenorm_core {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    IsSchlicht (moebiusRenorm f z₀) ∧
      iteratedDeriv 2 (moebiusRenorm f z₀) 0 / 2 =
        (1 / 2 : ℂ) * (1 - (‖z₀‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z₀ / deriv f z₀) -
          starRingEnd ℂ z₀ := by
  let φ : ℂ → ℂ := fun w ↦ (w + z₀) / (1 + starRingEnd ℂ z₀ * w)
  have hz_norm : ‖-z₀‖ < 1 := by simpa [mem_ball_zero_iff] using hz₀
  have hφ_eq : φ = fun w : ℂ ↦ (w - (-z₀)) / (1 - starRingEnd ℂ (-z₀) * w) := by
    ext w; simp [φ, sub_neg_eq_add]
  have hmaps : MapsTo φ (Metric.ball 0 1) (Metric.ball 0 1) := by
    rw [hφ_eq]; exact TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_norm
  have hinj : InjOn φ (Metric.ball 0 1) := by
    rw [hφ_eq]; exact (TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_norm).injOn
  have hφ0 : φ 0 = z₀ := by simp [φ]
  have hconj_mul : starRingEnd ℂ z₀ * z₀ = (‖z₀‖ : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
  have hd_φ : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt φ ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) w := by
    intro w hw
    have hd := TauCeti.hasDerivAt_unitDiscMoebiusFormula (-z₀) w
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hw).le hz_norm)
    rw [← hφ_eq] at hd; exact hd.congr_deriv (by simp [hconj_mul])
  have h1_sub_ne : (1 : ℂ) - (‖z₀‖ : ℂ) ^ 2 ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast
      (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hz₀) two_ne_zero).ne')
  have hdfz₀_ne : deriv f z₀ ≠ 0 :=
    TauCeti.deriv_ne_zero_of_injOn hf.differentiableOn isOpen_ball hf.injOn hz₀
  let C : ℂ := (1 - (‖z₀‖ : ℂ) ^ 2) * deriv f z₀
  have hC_ne : C ≠ 0 := mul_ne_zero h1_sub_ne hdfz₀_ne
  have hd_F : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (moebiusRenorm f z₀)
        ((deriv f ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C) w := by
    intro w hw
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hw))).hasDerivAt
    exact ((hdf.comp w (hd_φ w hw)).sub_const (f z₀)).div_const C
  have hF_sch : IsSchlicht (moebiusRenorm f z₀) := by
    refine isSchlicht_iff.mpr ⟨fun w hw ↦ (hd_F w hw).differentiableAt.differentiableWithinAt, ?_,
      moebiusRenorm_zero_right f z₀, ?_⟩
    · intro w₁ hw₁ w₂ hw₂ heq
      have h1 := div_left_inj' hC_ne |>.mp (by simpa only [moebiusRenorm_apply] using heq)
      exact hinj hw₁ hw₂ (hf.injOn (hmaps hw₁) (hmaps hw₂) (by linear_combination h1))
    · rw [(hd_F 0 (mem_ball_self one_pos)).deriv]
      simp only [Function.comp_apply, hφ0, mul_zero, add_zero, one_pow, div_one]
      dsimp [C]; field_simp [h1_sub_ne, hdfz₀_ne]
  refine ⟨hF_sch, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hev : deriv (moebiusRenorm f z₀) =ᶠ[𝓝 0]
      fun w ↦ (deriv f ∘ φ) w *
        ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw using (hd_F w hw).deriv
  have han_f : AnalyticAt ℂ f z₀ := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds hz₀)
  have hdf2 : HasDerivAt (deriv f ∘ φ)
      (deriv (deriv f) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have h1 : HasDerivAt (deriv f) (deriv (deriv f) (φ 0)) (φ 0) := by
      rw [hφ0]; exact han_f.deriv.differentiableAt.hasDerivAt
    have h2 := h1.comp 0 (hd_φ 0 (mem_ball_self one_pos))
    rw [hφ0] at h2; exact h2.congr_deriv (by simp)
  have hd_phi2 : HasDerivAt (fun w : ℂ ↦ (1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2)
      (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) 0 := by
    have plin : HasDerivAt (fun w : ℂ ↦ 1 + starRingEnd ℂ z₀ * w) (starRingEnd ℂ z₀) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (starRingEnd ℂ z₀)).const_add 1
    have p2 : HasDerivAt (fun w : ℂ ↦ (1 + starRingEnd ℂ z₀ * w) ^ 2)
        (2 * (1 + starRingEnd ℂ z₀ * 0) ^ 1 * starRingEnd ℂ z₀) 0 := plin.pow 2
    exact ((hasDerivAt_const (0 : ℂ) ((1 : ℂ) - (‖z₀‖ : ℂ) ^ 2)).div p2
      (by norm_num)).congr_deriv (by ring)
  have hprod : HasDerivAt
      (fun w ↦ (deriv f ∘ φ) w * ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * w) ^ 2) / C)
      (((deriv (deriv f) z₀ * (1 - (‖z₀‖ : ℂ) ^ 2)) *
          ((1 - (‖z₀‖ : ℂ) ^ 2) / (1 + starRingEnd ℂ z₀ * 0) ^ 2) +
        (deriv f ∘ φ) 0 * (-2 * starRingEnd ℂ z₀ * (1 - (‖z₀‖ : ℂ) ^ 2))) / C) 0 :=
    (hdf2.mul hd_phi2).div_const C
  rw [hev.deriv_eq, hprod.deriv, iteratedDeriv_succ, iteratedDeriv_one]
  simp only [Function.comp_apply, hφ0, mul_zero, add_zero, one_pow, div_one]
  dsimp [C]; field_simp [h1_sub_ne, hdfz₀_ne]; ring

/-- **Möbius renormalization in $\mathcal{S}$:** `moebiusRenorm f z₀` belongs to $\mathcal{S}$
for $f \in \mathcal{S}$ and $z_0 \in B(0, 1)$. -/
theorem isSchlicht_moebiusRenorm {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) : IsSchlicht (moebiusRenorm f z₀) :=
  (moebiusRenorm_core hf hz₀).1

/-- Second Taylor coefficient of the Möbius renormalization `moebiusRenorm f z₀`:
$F_{z_0}''(0) / 2 = \frac{1}{2} (1 - |z_0|^2) \frac{f''(z_0)}{f'(z_0)} - \overline{z_0}$. -/
theorem iteratedDeriv_two_moebiusRenorm_zero_div_two {f : ℂ → ℂ} (hf : IsSchlicht f)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv 2 (moebiusRenorm f z₀) 0 / 2 =
      (1 / 2 : ℂ) * (1 - (‖z₀‖ : ℂ) ^ 2) * (iteratedDeriv 2 f z₀ / deriv f z₀) -
        starRingEnd ℂ z₀ := (moebiusRenorm_core hf hz₀).2

end Complex
