/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Complex/Poisson/Series.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecificLimits.Normed

/-! # Geometric series for the Herglotz–Riesz and Poisson kernels -/

public section

noncomputable section

namespace TauCeti

open Complex

/-- **Geometric series of the Herglotz–Riesz kernel.** If `‖w - c‖ < ‖z - c‖`, then
`herglotzRieszKernel c w z = 1 + 2 * ∑ n ≥ 1, ((w - c) / (z - c)) ^ n`. -/
theorem hasSum_herglotzRieszKernel {c w z : ℂ} (h : ‖w - c‖ < ‖z - c‖) :
    HasSum (fun n : ℕ ↦ 2 * ((w - c) / (z - c)) ^ (n + 1))
      (herglotzRieszKernel c w z - 1) := by
  set q := (w - c) / (z - c) with hq
  have hz : z - c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hq1 : ‖q‖ < 1 := by
    rwa [hq, norm_div, div_lt_one (norm_pos_iff.mpr hz)]
  have h1q : 1 - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hq1.ne (by rw [← h0, norm_one])
  convert ((hasSum_geometric_of_norm_lt_one hq1).mul_left (2 * q)) using 1
  · funext n
    ring
  · rw [herglotzRieszKernel_def]
    have hw : w - c = q * (z - c) := by rw [hq, div_mul_cancel₀ _ hz]
    rw [hw]
    field_simp
    ring

end TauCeti
