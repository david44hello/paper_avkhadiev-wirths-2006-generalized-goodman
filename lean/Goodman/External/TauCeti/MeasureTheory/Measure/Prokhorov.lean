/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from https://github.com/TauCetiProject/TauCeti, commit 8da081f38942c3b2b4930ac863f772106d6ef9d8,
-- file TauCeti/MeasureTheory/Measure/Prokhorov.lean. Shortened to the declarations needed here, and adapted to Lean 4.35.0.
module

public import Mathlib
import Goodman.External.TauCeti.Topology.Compactness.Compact

/-! # Prokhorov compactness lemmas for sequences of measures -/

public section

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal Topology

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α]
  [T2Space α] [BorelSpace α]

/-- **Prokhorov's theorem for finite measures.** A tight set of finite measures with uniformly
bounded total mass has compact closure in the topology of weak convergence.

This is the finite-measure counterpart of Mathlib's `isCompact_closure_of_isTightMeasureSet`
for probability measures. -/
theorem isCompact_closure_of_isTightMeasureSet_of_mass_le {S : Set (FiniteMeasure α)} {C : ℝ≥0}
    (hTight : IsTightMeasureSet {(μ : Measure α) | μ ∈ S}) (hmass : ∀ μ ∈ S, μ.mass ≤ C) :
    IsCompact (closure S) := by
  -- Choose a positive sequence decreasing to zero; these values are the tail tolerances in
  -- Prokhorov's compact set criterion.
  obtain ⟨u, -, hu_pos, hu_lim⟩ :
      ∃ u : ℕ → ℝ≥0, StrictAnti u ∧ (∀ n, 0 < u n) ∧ Tendsto u atTop (𝓝 0) :=
    exists_seq_strictAnti_tendsto 0
  have hchoose : ∀ j, ∃ K : Set α, IsCompact K ∧ ∀ μ ∈ S, (μ : Measure α) Kᶜ ≤ u j := fun j => by
    obtain ⟨K, hK, htail⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp hTight
      (u j : ENNReal) (by exact_mod_cast hu_pos j)
    exact ⟨K, hK, fun μ hμ => htail μ ⟨μ, hμ, rfl⟩⟩
  choose K hK_comp hK_tail using hchoose
  -- Accumulating the compact sets supplied by tightness gives the monotone exhaustion that
  -- Mathlib's Prokhorov criterion expects.
  refine (isCompact_setOfPred_finiteMeasure_mass_le_compl_isCompact_le (E := α) C hu_lim
    (isCompact_accumulate hK_comp) (Or.inr Set.monotone_accumulate)).closure_of_subset
    fun μ hμ => ⟨hmass μ hμ, fun j => ENNReal.coe_le_coe.mp ?_⟩
  simpa using (measure_mono (compl_subset_compl.mpr
    (Set.subset_accumulate (s := K) (x := j)))).trans (hK_tail j μ hμ)

/-- **Prokhorov's theorem along an ultrafilter.** A family of Borel measures on a Hausdorff space
that frequently lies, along a filter `l`, in a tight set `S` with uniformly bounded mass has a weak
cluster limit along an ultrafilter `U ≤ l`, along which the family eventually lies in `S`.

The limit is a finite measure with the same mass bound, and the integrals of every bounded
continuous function converge along `U`; no first-countability assumption on `FiniteMeasure α` is
needed. The members of the family outside `S` are unconstrained and may have infinite mass. -/
lemma exists_ultrafilter_tendsto_integral_of_isTightMeasureSet {ι : Type*} (σ : ι → Measure α)
    (l : Filter ι) {S : Set (Measure α)} (C : ℝ≥0) (hmass : ∀ μ ∈ S, μ univ ≤ C)
    (hTight : IsTightMeasureSet S) (hσ : ∃ᶠ i in l, σ i ∈ S) :
    ∃ (μ₀ : Measure α) (U : Ultrafilter ι), ↑U ≤ l ∧ (∀ᶠ i in U, σ i ∈ S) ∧
      IsFiniteMeasure μ₀ ∧ μ₀ univ ≤ C ∧ ∀ g : BoundedContinuousFunction α ℝ,
        Tendsto (fun i => ∫ x, g x ∂σ i) U (𝓝 (∫ x, g x ∂μ₀)) := by
  -- The members of `S` are finite measures, and their closure in `FiniteMeasure α` is compact.
  let Sf : Set (FiniteMeasure α) := {μ | (μ : Measure α) ∈ S}
  have hSf_mass : Sf ⊆ {μ | μ.mass ≤ C} := fun μ hμ => by
    rw [mem_ofPred_eq, ← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass]
    exact hmass _ hμ
  have hcompact : IsCompact (closure Sf) := isCompact_closure_of_isTightMeasureSet_of_mass_le
    (hTight.subset (by rintro - ⟨μ, hμ, rfl⟩; exact hμ)) hSf_mass
  -- Index by the subtype of the `i` with `σ i ∈ S`; the filter `l` restricts to it because these
  -- indices are frequent in `l`.
  let s : Set ι := {i | σ i ∈ S}
  have : (comap ((↑) : s → ι) l).NeBot :=
    comap_neBot_iff_frequently.2 (by rwa [Subtype.range_coe])
  let σf : s → FiniteMeasure α := fun i => ⟨σ i, ⟨(hmass _ i.property).trans_lt ENNReal.coe_lt_top⟩⟩
  -- Along an ultrafilter below the restricted filter, `σf` converges weakly in the compact set.
  obtain ⟨U, hUle⟩ := Ultrafilter.exists_le (comap ((↑) : s → ι) l)
  obtain ⟨μf, hμf, hUtend⟩ := hcompact.exists_tendsto_of_eventually_mem (U := U) (u := σf)
    (.of_forall fun i => subset_closure i.property)
  refine ⟨μf, U.map (↑), map_le_iff_le_comap.2 hUle, ?_, inferInstance, ?_, fun g => ?_⟩
  · rw [Ultrafilter.coe_map]
    exact eventually_map.2 (.of_forall fun i => i.property)
  · rw [← FiniteMeasure.ennreal_mass, ENNReal.coe_le_coe]
    exact closure_minimal hSf_mass (isClosed_le FiniteMeasure.continuous_mass continuous_const) hμf
  · rw [Ultrafilter.coe_map, tendsto_map'_iff]
    simpa only [σf, Function.comp_def, FiniteMeasure.toMeasure_mk] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hUtend g

end TauCeti
