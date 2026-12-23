-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Goodman.PlanarUniformization
public import Goodman.Planar.RiemannMapping

@[expose] public section

/-! # The planar Riemann mapping theorem for simply connected domains -/

noncomputable section
open Set Filter Metric
open scoped Topology

namespace Goodman.Planar

/-- A continuous logarithm of a holomorphic function without zeros is holomorphic. -/
theorem differentiableOn_of_exp_eq {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ}
    (hf : ContinuousOn f U) (hg : DifferentiableOn ℂ g U)
    (he : ∀ z ∈ U, Complex.exp (f z) = g z) : DifferentiableOn ℂ f U := by
  intro z₀ hz₀
  have hcont : ContinuousAt f z₀ := hf.continuousAt (hU.mem_nhds hz₀)
  have hgd : DifferentiableAt ℂ g z₀ := hg.differentiableAt (hU.mem_nhds hz₀)
  have hg0 : g z₀ ≠ 0 := by rw [← he z₀ hz₀]; exact Complex.exp_ne_zero _
  have him : ∀ᶠ z in 𝓝 z₀, (f z - f z₀).im ∈ Ioo (-Real.pi) Real.pi := by
    have h1 : ContinuousAt (fun z => (f z - f z₀).im) z₀ :=
      Complex.continuous_im.continuousAt.comp (hcont.sub continuousAt_const)
    exact h1.eventually (isOpen_Ioo.mem_nhds (by simp [Real.pi_pos]))
  have hev : f =ᶠ[𝓝 z₀] fun z => f z₀ + Complex.log (g z / g z₀) := by
    filter_upwards [him, hU.mem_nhds hz₀] with z hz hzU
    rw [← he z hzU, ← he z₀ hz₀, ← Complex.exp_sub, Complex.log_exp hz.1 hz.2.le]
    ring
  have hlog : DifferentiableAt ℂ (fun z => f z₀ + Complex.log (g z / g z₀)) z₀ := by
    refine (differentiableAt_const _).add ((hgd.div_const _).clog ?_)
    rw [div_self hg0]
    exact Complex.one_mem_slitPlane
  exact (hlog.congr_of_eventuallyEq hev).differentiableWithinAt

/-- A simply connected open set has holomorphic square roots. -/
theorem isAnalyticallySimplyConnected_of_isSimplyConnected {U : Set ℂ} (hU : IsOpen U)
    (hs : IsSimplyConnected U) : IsAnalyticallySimplyConnected U := by
  refine ⟨hU, hs.isPathConnected.isConnected, fun g hg hg0 => ?_⟩
  obtain ⟨f, hf, he⟩ := Complex.exists_continuousOn_eqOn_exp_comp hs hU hg.continuousOn
    (by rintro ⟨z, hz, h⟩; exact hg0 z hz h)
  have hfd := differentiableOn_of_exp_eq hU hf hg fun z hz => he hz
  refine ⟨fun z => Complex.exp (f z / 2), (hfd.div_const 2).cexp, fun z hz => ?_⟩
  rw [← Complex.exp_nat_mul, ← he hz]
  simp only [Function.comp_apply]
  congr 1
  push_cast
  ring

/-- **The planar Riemann mapping theorem.** -/
theorem planarRiemannMapping : PlanarRiemannMapping := by
  intro U hU hs hne
  obtain ⟨z₀, hz₀⟩ := hs.nonempty
  obtain ⟨φ, ψ, hφ, hψ, hbφ, hbψ, hψφ, hφψ, -, -, -⟩ :=
    riemann_mapping_of_hasSqrt (isAnalyticallySimplyConnected_of_isSimplyConnected hU hs) hne hz₀
  exact ⟨ψ, hψ.analyticOnNhd isOpen_ball, φ, hφ.analyticOnNhd hU, hbψ.mapsTo, hbφ.mapsTo,
    fun w hw => hφψ w hw, fun z hz => hψφ z hz⟩

end Goodman.Planar
