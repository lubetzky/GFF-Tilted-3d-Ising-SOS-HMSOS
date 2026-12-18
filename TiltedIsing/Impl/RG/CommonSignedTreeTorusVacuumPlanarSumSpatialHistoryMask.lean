-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusBulkVacuumRows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVCorrectionRetainedRows
import TiltedIsing.Impl.RG.RenormalizedTreeContraction
import Mathlib.Tactic

/-! # Restrict the original correction and shell histories in position -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge

/-- Restrict all occurrences of one complete input word to the
spatial section. Its source multiplicity is retained unchanged. -/
@[expose] noncomputable def vacuumPlanarSpatialRestrict
    (W : Finset Pt) (U : SourceWord → Raw) : SourceWord → Raw :=
  fun w n a x => if ∀ j, x j ∈ W then U w n a x else 0

/-- Multiplying restricted children restricts precisely the complete
labelled configuration. Occurrence slots can coincide in position. -/
theorem vacuumPlanarSpatial_inputProduct_restrict
    {L X : Type*} [DecidableEq X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (K : (i : Fin s) → (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (W : Finset X) (y : Fin N → L × X) :
    jetKernelOneStepInputProduct a
      (fun i α x => if ∀ j, x j ∈ W then K i α x else 0) y =
      if ∀ j, (y j).2 ∈ W then jetKernelOneStepInputProduct a K y else 0 := by
  by_cases hy : ∀ j, (y j).2 ∈ W
  · rw [ite_eq_left hy]
    unfold jetKernelOneStepInputProduct
    exact Finset.prod_congr rfl (fun i _ => ite_eq_left (fun j => hy ((a.words i).get j)))
  · rw [ite_eq_right hy]
    push Not at hy
    obtain ⟨j, hj⟩ := hy
    unfold jetKernelOneStepInputProduct
    refine Finset.prod_eq_zero (Finset.mem_univ (a.owner j)) (ite_eq_right ?_)
    intro h
    exact hj (by simpa only [a.get_wordSlot j] using h (a.wordSlot j))

/-- At the correction step, restricting inputs keeps exactly the rows
whose complete positions, including the retained positions, lie in
the section. The BBF factor and normalization are the same. -/
theorem vacuumPlanarSpatial_correctionHistory_restrict
    {s q n : ℕ} (a : GaussianOccurrenceFamily (Fin (s + 1)) (q + q + n))
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (K : (i : Fin (s + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (W : Finset Pt) (α : Fin n → JetLeg) (x : Fin n → Pt)
    (i : (Fin (q + q) → JetLeg × Pt) ×
      JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
    correctionRetainedHistoryRow a g (fun j l z => if ∀ k, z k ∈ W then K j l z else 0) α x i =
      if ∀ j, (jetKernelOneStepOccurrences i.1 α x j).2 ∈ W then
        correctionRetainedHistoryRow a g K α x i else 0 := by
  unfold correctionRetainedHistoryRow
  rw [vacuumPlanarSpatial_inputProduct_restrict]
  split <;> simp only [zero_mul, mul_zero]

/-- At the native vacuum step, the same restriction keeps precisely
the complete occurrence configurations in the spatial section. This
statement applies to every source allocation, including contacts. -/
theorem vacuumPlanarSpatial_bulkVacuumHistory_restrict
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (W : Finset Pt) (U : SourceWord → Raw) (e : SourceWord)
    (r : ℕ) (d : SourceRGVacuumColorDatum (r + 1)) (owner : Fin e.length → Fin (r + 1))
    (z : BulkVacuumOccurrences d)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    let occ := jetKernelOneStepOccurrences z (fun i => (Fin.cast d.vacuum i).elim0)
      (fun i => (Fin.cast d.vacuum i).elim0)
    bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict W U) e ⟨r,d,owner,z,h⟩ =
      if ∀ i, (occ i).2 ∈ W then bulkVacuumBBFRow g U e ⟨r,d,owner,z,h⟩ else 0 := by
  intro occ
  have hK (j : Fin (r+1)) (α : Fin (d.family.words j).length → JetLeg)
      (x : Fin (d.family.words j).length → Pt) :
      sourceRGRawMaskedInput d.family d.mask
        (fun k => vacuumPlanarSpatialRestrict W U (subword e owner k)) j α x =
      if ∀ i, x i ∈ W then
        sourceRGRawMaskedInput d.family d.mask (fun k => U (subword e owner k)) j α x
      else 0 := by
    by_cases hm : d.mask j α <;> by_cases hs : ∀ i, x i ∈ W <;>
      simp [sourceRGRawMaskedInput, vacuumPlanarSpatialRestrict, hm, hs]
  have hK' : sourceRGRawMaskedInput d.family d.mask
      (fun k => vacuumPlanarSpatialRestrict W U (subword e owner k)) =
      fun j α x => if ∀ i, x i ∈ W then
        sourceRGRawMaskedInput d.family d.mask (fun k => U (subword e owner k)) j α x
      else 0 := by
    funext j α x
    exact hK j α x
  unfold bulkVacuumBBFRow
  dsimp only
  rw [hK']
  rw [vacuumPlanarSpatial_inputProduct_restrict]
  split <;> simp only [zero_mul, mul_zero]

/-- A completely restricted occurrence sum is finite on the same
labelled index. This is a reindexing of positions only. -/
theorem vacuumPlanarSpatial_occurrence_tsum_eq_finset
    {L X : Type*} [Fintype L] [DecidableEq X] {N : ℕ} (W : Finset X)
    (f : (Fin N → L × X) → ℂ) :
    (∑' z : Fin N → L × X, if ∀ j, (z j).2 ∈ W then f z else 0) =
    ∑ z : Fin N → L × W, f (fun j => ((z j).1, (z j).2.val)) := by
  let S : Set (Fin N → L × X) := {z | ∀ j, (z j).2 ∈ W}
  let e : (Fin N → L × W) ≃ S :=
    { toFun := fun z => ⟨fun j => ((z j).1, (z j).2.val), fun j => (z j).2.property⟩
      invFun := fun z j => ((z.val j).1, ⟨(z.val j).2, z.property j⟩)
      left_inv := fun z => by funext j; exact Prod.ext rfl (Subtype.ext rfl)
      right_inv := fun z => by apply Subtype.ext; funext j; exact Prod.ext rfl rfl }
  calc
    _ = ∑' z : S, f z.val := by
      rw [tsum_subtype]
      apply tsum_congr
      intro z
      by_cases hz : ∀ j, (z j).2 ∈ W
      · rw [ite_eq_left hz, Set.indicator_of_mem (show z ∈ S from hz)]
      · rw [ite_eq_right hz, Set.indicator_of_notMem (show z ∉ S from hz)]
    _ = ∑' z : Fin N → L × W, f (e z).val := (e.tsum_eq (fun z : S => f z.val)).symm
    _ = _ := tsum_fintype _

end TiltedIsing.Impl.RG.Packet3

