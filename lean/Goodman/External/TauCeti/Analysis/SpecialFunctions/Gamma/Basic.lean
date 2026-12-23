/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/Analysis/SpecialFunctions/Gamma/Basic.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
public import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Measurability, reciprocal bounds, and ratio asymptotics of the Gamma function -/

public section

open Filter Asymptotics Topology
open scoped Nat

namespace Real

/-- The ascending Pochhammer symbol is given by the ratio of real `Γ` values; this is the real
counterpart of `Complex.Gamma_add_nat_div_Gamma_eq`. -/
theorem Gamma_add_nat_div_Gamma_eq {n : ℕ} (x : ℝ) (hx : ∀ k : ℕ, x ≠ -k) :
    Gamma (x + n) / Gamma x = (ascPochhammer ℝ n).eval x := by
  induction n with
  | zero => simp [Gamma_ne_zero hx]
  | succ n ih =>
    have hxn : x + n ≠ 0 := fun h => hx n (by linarith)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ← ih, Nat.cast_succ, ← add_assoc, Gamma_add_one hxn]
    ring

end Real

