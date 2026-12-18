-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedPatchRestriction
public import TiltedIsing.Impl.RG.SelectedPatchEntropy
import Mathlib.Tactic

/-! # Positive weights of realizable patch records

See the proof of Lemma 5.3 [`lem:entropy-patch`]. Records are the interior and crossing records.
Unrealizable records have zero weight; realizable records carry exactly
the product of their internal dimer weights, counting each black vertex
once. Removed crossing edges have weight at most one.
-/

public section
open Classical MeasureTheory
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- Internal weight of an orientation record, counting black endpoints
only (the proof of Lemma 5.3 [`lem:entropy-patch`]). `none` means no internal edge at that vertex. -/
@[expose] noncomputable def selectedPatchInteriorWeight (L : ℕ)
    (w : LiquidHoneycombWeights) (a : entropySquare L → Option (Fin 3)) : ℝ :=
  ∏ v : entropySquare L, if v.val.2 = true then
    (a v).elim 1 (planeOrientationWeight w) else 1

/-- A pair of actual interior and crossing records is realizable if a
complete plane matching induces it, on the entire finite record carrier. -/
@[expose] def SelectedPatchRecordRealizable (L : ℕ)
    (z : (entropySquare L → Option (Fin 3)) × (entropyBoundary L → Option (Fin 3))) : Prop :=
  ∃ T : Dimers.PlaneHoneycombMatching,
    entropyInteriorRecord L T = z.1 ∧ entropyBoundaryRecord L T = z.2

/-- The finite filling weight at a boundary record: actual internal
edge products on realizable fillings, zero on incompatible records. -/
@[expose] noncomputable def selectedPatchRecordWeight (L : ℕ)
    (w : LiquidHoneycombWeights)
    (z : (entropySquare L → Option (Fin 3)) × (entropyBoundary L → Option (Fin 3))) : ℝ :=
  if SelectedPatchRecordRealizable L z then selectedPatchInteriorWeight L w z.1 else 0

theorem selectedPatchOrientationWeight_pos (w : LiquidHoneycombWeights) (i : Fin 3) :
    0 < planeOrientationWeight w i := by
  fin_cases i <;> simp [planeOrientationWeight, w.a_pos, w.b_pos, w.c_pos]

theorem selectedPatchOrientationWeight_le_one (w : LiquidHoneycombWeights) (i : Fin 3) :
    planeOrientationWeight w i ≤ 1 := by
  have ha : w.a ≤ 1 := (le_max_left w.a (max w.b w.c)).trans_eq w.max_eq_one
  have hb : w.b ≤ 1 := (le_trans (le_max_left w.b w.c) (le_max_right w.a (max w.b w.c))).trans_eq w.max_eq_one
  have hc : w.c ≤ 1 := (le_trans (le_max_right w.b w.c) (le_max_right w.a (max w.b w.c))).trans_eq w.max_eq_one
  fin_cases i
  · simpa [planeOrientationWeight] using hc
  · simpa [planeOrientationWeight] using hb
  · simpa [planeOrientationWeight] using ha

theorem selectedPatchInteriorWeight_pos (L : ℕ) (w : LiquidHoneycombWeights)
    (a : entropySquare L → Option (Fin 3)) : 0 < selectedPatchInteriorWeight L w a := by
  apply Finset.prod_pos
  intro v _
  split_ifs
  · cases a v with
    | none => exact zero_lt_one
    | some i => exact selectedPatchOrientationWeight_pos w i
  · exact zero_lt_one

theorem selectedPatchRecordWeight_nonneg (L : ℕ) (w : LiquidHoneycombWeights) :
    ∀ z, 0 ≤ selectedPatchRecordWeight L w z := by
  intro z
  unfold selectedPatchRecordWeight
  split_ifs
  · exact (selectedPatchInteriorWeight_pos L w z.1).le
  · exact le_rfl

theorem selectedPatchRecordWeight_sample (L : ℕ) (w : LiquidHoneycombWeights)
    (T : Dimers.PlaneHoneycombMatching) :
    selectedPatchRecordWeight L w (entropyInteriorRecord L T, entropyBoundaryRecord L T) =
      selectedPatchInteriorWeight L w (entropyInteriorRecord L T) := by
  exact if_pos ⟨T,rfl,rfl⟩

/-- Zero filling weights have zero probability under the actual record
law, without any Gibbs property assumption. -/
theorem selectedPatchRecordWeight_zero_mass (L : ℕ) (w : LiquidHoneycombWeights)
    (μ : Measure Dimers.PlaneHoneycombMatching) :
    ∀ z, selectedPatchRecordWeight L w z = 0 → entropyJointLaw μ L z = 0 := by
  intro z hz
  have hn : ¬SelectedPatchRecordRealizable L z := by
    intro h
    have he : selectedPatchRecordWeight L w z = selectedPatchInteriorWeight L w z.1 := if_pos h
    exact (selectedPatchInteriorWeight_pos L w z.1).ne' (he.symm.trans hz)
  have he : (fun T => (entropyInteriorRecord L T, entropyBoundaryRecord L T)) ⁻¹' {z} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro T hT
    have hh : (entropyInteriorRecord L T, entropyBoundaryRecord L T) = z := hT
    exact hn ⟨T, congrArg Prod.fst hh, congrArg Prod.snd hh⟩
  simp [entropyJointLaw, finiteRecordLaw, he]

/-- Total weight of the realizable interior records at a prescribed
crossing record (the proof of Lemma 5.3 [`lem:entropy-patch`]). The next linkage step identifies
this finite record sum with the actual dimer filling partition sum. -/
@[expose] noncomputable def selectedPatchRecordPartition (L : ℕ)
    (w : LiquidHoneycombWeights) (b : entropyBoundary L → Option (Fin 3)) : ℝ :=
  ∑ a : entropySquare L → Option (Fin 3), selectedPatchRecordWeight L w (a,b)

theorem selectedPatch_joint_marginal (L : ℕ)
    (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ] :
    entropyMarginalRight (entropyJointLaw μ L) =
      finiteRecordLaw μ (entropyBoundaryRecord L) := by
  exact selectedPatch_record_marginalRight μ _ _
    (measurable_entropyInteriorRecord L) (measurable_entropyBoundaryRecord L)

/-- The actual matching-record law selects a boundary cylinder of
positive probability satisfying the variational partition lower bound.
This assertion allows every probability measure on plane matchings. -/
theorem selectedPatch_record_boundary_selection (L : ℕ) (w : LiquidHoneycombWeights)
    (μ : Measure Dimers.PlaneHoneycombMatching) [IsProbabilityMeasure μ] :
    ∃ T : Dimers.PlaneHoneycombMatching,
      0 < μ.real {U | entropyBoundaryRecord L U = entropyBoundaryRecord L T} ∧
      entropyInteriorGivenBoundary μ L +
        (∑ z, entropyJointLaw μ L z * Real.log (selectedPatchRecordWeight L w z)) ≤
      Real.log (selectedPatchRecordPartition L w (entropyBoundaryRecord L T)) := by
  have hp : IsFiniteProbability (entropyJointLaw μ L) := finiteRecordLaw_isProbability μ _
    ((measurable_entropyInteriorRecord L).prodMk (measurable_entropyBoundaryRecord L))
  obtain ⟨b, hb, hbound⟩ := selectedPatch_exists_boundary_of_entropy
    (entropyJointLaw μ L) (selectedPatchRecordWeight L w) hp
    (selectedPatchRecordWeight_nonneg L w) (selectedPatchRecordWeight_zero_mass L w μ)
  rw [selectedPatch_joint_marginal L μ] at hb
  have hex : ∃ T : Dimers.PlaneHoneycombMatching, entropyBoundaryRecord L T = b := by
    by_contra hn
    have he : (entropyBoundaryRecord L) ⁻¹' {b} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro T hT
      exact hn ⟨T,hT⟩
    simpa [finiteRecordLaw, he] using hb
  obtain ⟨T,hT⟩ := hex
  refine ⟨T, ?_, ?_⟩
  · simpa [finiteRecordLaw, Set.preimage, hT] using hb
  · have hc : conditionalShannonEntropy (entropyJointLaw μ L) =
        entropyInteriorGivenBoundary μ L := by
      rw [conditionalShannonEntropy, selectedPatch_joint_marginal L μ]
      rfl
    simpa only [hc, selectedPatchRecordPartition, hT] using hbound

end TiltedIsing.Impl.RG
