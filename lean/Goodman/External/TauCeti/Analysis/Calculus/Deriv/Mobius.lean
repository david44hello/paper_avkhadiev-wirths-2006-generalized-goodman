/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/Calculus/Deriv/Mobius.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib

/-! # Derivatives of fractional-linear maps -/

public section

open Filter
open scoped Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {k l m n z : 𝕜}

/-- The derivative of the fractional-linear map `w ↦ (k w + l) / (m w + n)` at a point `z` with
`m z + n ≠ 0` is `(k n - l m) / (m z + n) ^ 2`. -/
theorem hasDerivAt_mul_add_div_mul_add (hz : m * z + n ≠ 0) :
    HasDerivAt (fun w ↦ (k * w + l) / (m * w + n)) ((k * n - l * m) / (m * z + n) ^ 2) z := by
  refine ((((hasDerivAt_id z).const_mul k).add_const l).div
    (((hasDerivAt_id z).const_mul m).add_const n) hz).congr_deriv ?_
  simp only [id]
  field_simp
  ring

end TauCeti
