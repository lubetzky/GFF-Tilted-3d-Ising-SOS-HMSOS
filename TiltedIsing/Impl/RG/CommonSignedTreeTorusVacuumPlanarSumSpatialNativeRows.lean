-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeOrderTaylor
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeBounded
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeIndex
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialNativeOccurrences
import Mathlib.Tactic

/-! # The original planar rows on a finite native section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem vacuumPlanarSpatial_nativeRow_restrict
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (U : SourceWord → Raw) (e : SourceWord)
    (d : SourceRGVacuumColorDatum (r+1)) (owner : Fin e.length → Fin (r+1))
    (z : BulkVacuumOccurrences d)
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex) :
    bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e ⟨r,d,owner,z,h⟩ =
      if ∀ j, (z j).2 ∈ V then bulkVacuumBBFRow g U e ⟨r,d,owner,z,h⟩ else 0 := by
  rw [vacuumPlanarSpatial_bulkVacuumHistory_restrict]
  congr 1
  apply propext
  constructor
  · intro hz j
    exact (Fin.append_left z _ j) ▸ hz (Fin.castAdd _ j)
  · intro hz j
    rw [vacuumPlanarSpatial_vacuumAppend_eq_cast d.vacuum]
    exact hz _

private theorem vacuumPlanarSpatial_nativeDatum_sum_eq_section
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (U : SourceWord → Raw) (e : SourceWord)
    (d : SourceRGVacuumColorDatum (r+1)) :
    let I := Σ _ : Fin e.length → Fin (r+1), BulkVacuumOccurrences d ×
      JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let f (i : I) := bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e ⟨r,d,i⟩
    Summable f → (∑' i : I, f i) = ∑ z₀ : VacuumPlanarSpatialNativePosition d V,
      ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
        f ⟨o,(fun j => ((z₀ j).1,(z₀ j).2.val)),h⟩ := by
  classical
  intro I f hf
  rw [hf.tsum_sigma, tsum_fintype, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [(hf.sigma_factor o).tsum_prod]
  simp_rw [tsum_fintype]
  let H := JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
  let b (z : BulkVacuumOccurrences d) := ∑ h : H, bulkVacuumBBFRow g U e ⟨r,d,o,z,h⟩
  have hterm (z : BulkVacuumOccurrences d) :
      (∑ h : H, f ⟨o,z,h⟩) = if ∀ j, (z j).2 ∈ V then b z else 0 := by
    simp only [f, vacuumPlanarSpatial_nativeRow_restrict]
    split_ifs <;> simp only [b, Finset.sum_const_zero]
  change (∑' z, ∑ h : H, f ⟨o,z,h⟩) = _
  refine (tsum_congr hterm).trans ((vacuumPlanarSpatial_occurrence_tsum_eq_finset V b).trans ?_)
  apply Finset.sum_congr rfl
  intro z₀ _
  exact ((hterm fun j => ((z₀ j).1,(z₀ j).2.val)).trans
    (ite_eq_left (fun j => (z₀ j).2.property))).symm

/-- The full original row fibre at one connected order equals the bounded
finite sum. The omitted degrees and occurrences vanish row by row. -/
theorem vacuumPlanarSpatial_nativeOrder_rows_eq_section
    {r : ℕ} {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    (V : Finset Pt) (cut : ℕ) (U : SourceWord → Raw) (e : SourceWord)
    (hU : ∀ w n (a : Fin n → JetLeg) (x : Fin n → Pt), n > 2*cut →
      vacuumPlanarSpatialRestrict V U w n a x = 0) :
    let J := Σ d : SourceRGVacuumColorDatum (r+1), Σ _ : Fin e.length → Fin (r+1),
      BulkVacuumOccurrences d × JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex
    let f (i : J) := bulkVacuumBBFRow g (vacuumPlanarSpatialRestrict V U) e ⟨r,i⟩
    Summable f → (∑' i : J, f i) = ∑ i : VacuumPlanarSpatialNativeIndex V r cut,
        let d := vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1
        let z : BulkVacuumOccurrences d := fun j => ((i.2.2 j).1,(i.2.2 j).2.val)
        ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
          d.family.blackVertex d.family.whiteVertex,
          f ⟨d,o,z,h⟩ := by
  classical
  intro J f hf
  let F (d : SourceRGVacuumColorDatum (r+1)) := ∑' i, f ⟨d,i⟩
  have hcut (d : SourceRGVacuumColorDatum (r+1))
      (hd : ¬ ∀ i, d.degree i+2 ≤ 2*cut) : F d = 0 := by
    unfold F
    exact (tsum_congr (fun ⟨o,z,h⟩ => vacuumPlanarSpatial_nativeRow_eq_zero_of_cutoff g
      (vacuumPlanarSpatialRestrict V U) e cut hU d o z h hd)).trans tsum_zero
  rw [hf.tsum_sigma]
  change (∑' d, F d) = _
  let S : Set (SourceRGVacuumColorDatum (r+1)) := {d | ∀ i, d.degree i+2 ≤ 2*cut}
  let D := ↥S
  have hD : (∑' d, F d) = ∑' d : D, F d.val := by
    refine (tsum_congr (fun d => ?_)).trans (tsum_subtype S F).symm
    by_cases hd : d ∈ S
    · exact (Set.indicator_of_mem hd F).symm
    · exact (hcut d hd).trans (Set.indicator_of_notMem hd F).symm
  let E := vacuumPlanarSpatial_nativeBoundedEquiv r cut
  let bnd (i : VacuumPlanarSpatialNativeIndex V r cut) : ℂ :=
    let d := vacuumPlanarSpatial_nativeBoundedDatum i.1 i.2.1
    let z : BulkVacuumOccurrences d := fun j => ((i.2.2 j).1,(i.2.2 j).2.val)
    ∑ o : Fin e.length → Fin (r+1), ∑ h : JetKernelOneStepWickHistories
      d.family.blackVertex d.family.whiteVertex, f ⟨d,o,z,h⟩
  change (∑' d, F d) = ∑ i, bnd i
  refine hD.trans ((E.tsum_eq (fun d => F d.val)).symm.trans
    ((tsum_fintype _).trans ?_))
  rw [Fintype.sum_sigma, vacuumPlanarSpatial_nativeIndex_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro k _
  let d := vacuumPlanarSpatial_nativeBoundedDatum x k
  have hE : (E ⟨x,k⟩).val = d := vacuumPlanarSpatial_nativeBoundedEquiv_apply x k
  change F (E ⟨x,k⟩).val = _
  rw [hE]
  exact vacuumPlanarSpatial_nativeDatum_sum_eq_section g V U e d (hf.sigma_factor d)

end TiltedIsing.Impl.RG.Packet3

