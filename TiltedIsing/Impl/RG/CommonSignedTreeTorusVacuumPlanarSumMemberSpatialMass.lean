-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSelectedActivities
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialHistoryMask
import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumCorrectionAllocatedLimit
import Mathlib.Tactic

/-! # Finite-section two-mark row mass with the selected absolute input -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Lozenge Weak51
open scoped Topology

/-- Restricting the correction inputs and the native occurrences to the
same finite section preserves the joint two-mark absolute bound. The
envelope bounds the expanded correction before the connected native sum. -/
theorem vacuumPlanar_memberSpatialTwoMark_summable_of_expandedMass
    {p : Fin 2 → ℝ × ℝ} (gc g : JetKernelOneStepPairingData p) (U E : SourceWord → Raw)
    (T : RGTorusShape) (e : CoefficientRgEdge) (V : Finset Pt)
    (hU : ∀ w n a x, ‖U w n a x‖ ≤ ‖E w n a x‖)
    (hA : VacuumPlanarExpandedActivityMass gc g E T e) :
    let Γ := torusFirstStepModePeriodLattice T
    let word (γ : Γ) : SourceWord := [e,(repeatedSourceImageEquiv Γ e γ).val]
    let UV := vacuumPlanarSpatialRestrict V (orderedField gc (vacuumPlanarSpatialRestrict V U))
    Summable (fun j : Γ × BulkVacuumRowIndex 2 => ‖bulkVacuumBBFRow g UV (word j.1) j.2‖) := by
  intro Γ word UV
  obtain ⟨hHistory, hRoot, hMass⟩ := hA
  let K := vacuumPlanarSpatialRestrict V U
  let B := vacuumPlanarCorrectedCoefficientEnvelope gc E
  have hK : ∀ w n a x, ‖K w n a x‖ ≤ ‖E w n a x‖ := by
    intro w n a x
    unfold K vacuumPlanarSpatialRestrict
    split
    · exact hU w n a x
    · simp
  have hCoeff (w : SourceWord) (hw : w.length ≤ 2) (n : ℕ) (hn : 2 ≤ n)
      (a : Fin n → JetLeg) (x : Fin n → Pt) : ‖UV w n a x‖ ≤ ‖B w n a x‖ := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    have h := (vacuumPlanar_orderedField_limit_of_expandedEnvelope
      (l := pure ()) gc (fun _ : Unit => K) K E w (k+2) a x
      (fun _ _ _ _ => tendsto_const_nhds) (fun _ => hK) hK (hHistory w)
      (hRoot w hw k a x)).1 ()
    unfold UV vacuumPlanarSpatialRestrict
    split
    · exact h.trans (by simpa only [B, vacuumPlanarCorrectedCoefficientEnvelope, Complex.norm_real]
        using Real.le_norm_self (∑' i, vacuumPlanarCorrectionRootEnvelope gc E w (k+2) a x i))
    · simp
  apply hMass.of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨γ, r, d, owner, z, h⟩
  simp only [bulkVacuumBBFRow, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold jetKernelOneStepInputProduct sourceRGRawMaskedInput
  rw [norm_prod, norm_prod]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro i _
  split
  · apply hCoeff
    · exact (List.length_filterMap_le _ _).trans_eq (show (word γ).length = 2 from rfl)
    · rw [d.length i]
      omega
  · exact le_rfl

end TiltedIsing.Impl.RG.Packet3

