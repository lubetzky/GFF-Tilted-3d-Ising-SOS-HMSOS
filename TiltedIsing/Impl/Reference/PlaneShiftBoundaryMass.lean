-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryLabels
public import TiltedIsing.Impl.Reference.PlaneMassDilation
public import TiltedIsing.Impl.Reference.PositionPlaneTrack
import Mathlib.Tactic

/-! # Weighted mass at the aligned ordinary boundary -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Place the later signed family in the earlier position units. The
coefficient factor uses the field degree, derivatives, and source degree. -/
@[expose] noncomputable def nativePositionPlaneWords_half
    {I : Fin 2 → Type*} (labels : NativePositionWordLabels I) (U : NativePositionWords labels) :
    NativePositionWords labels :=
  fun m i =>
    ((Real.sqrt (1/2))^(labels.degree m i) *
      (1/2 : ℝ)^(ordinaryJetOrder (labels.directions m i) + m.val) / (1/2 : ℝ)^2) •
      (U m i).map (fun x => (1/2 : ℝ) • x)

/-- After putting the depth-one plane input in depth-zero units, the
ordinary boundary discrepancy is bounded by the two depth masses. -/
theorem nativePositionPlaneOrdinaryShiftBoundaryMass_le
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (seed : NativePositionWords base.2)
    (κ ρ : ℝ) (hρ : 0 ≤ ρ) (M : ℝ≥0∞)
    (hMass : ∀ j, j ≤ 1 →
      let L := (nativePositionTrackLabels base j).2
      let R := ((2 : ℝ)^j)⁻¹
      nativeJetPlaneFamilyMass (L.degree 0) κ ρ R R (L.directions 0)
        (nativePositionPlaneTrack base D g 1 0 seed j 0) ≤ M) :
    let A := (nativePositionTrackLabels base 0).2
    let B := (nativePositionTrackLabels base 1).2
    let L := nativePositionSumWordLabels A B
    let U := nativePositionPlaneTrack base D g 1 0 seed 0
    let V := nativePositionPlaneWords_half B (nativePositionPlaneTrack base D g 1 0 seed 1)
    nativeJetPlaneFamilyMass (L.degree 0) κ ρ 1 1 (L.directions 0)
      ((nativePositionSumWords U (0 : NativePositionWords B) -
        nativePositionSumWords (0 : NativePositionWords A) V) 0) ≤ M + M := by
  intro A B L U V
  rw [nativePositionPlaneFamilyMass_sub_boundaryExtensions U V 0 κ ρ 1 1]
  apply add_le_add
  · simpa only [pow_zero, inv_one] using hMass 0 (Nat.zero_le 1)
  · have h := nativeJetPlaneFamilyMass_dilate (B.degree 0) κ ρ (1/2) (1/2) (1/2)
      hρ (by norm_num) (by norm_num) (B.directions 0)
      (nativePositionPlaneTrack base D g 1 0 seed 1 0)
    change nativeJetPlaneFamilyMass (B.degree 0) κ ρ ((1/2 : ℝ)/(1/2)) ((1/2 : ℝ)/(1/2))
      (B.directions 0) (V 0) = _ at h
    rw [div_self (by norm_num : (1/2 : ℝ) ≠ 0)] at h
    rw [h]
    simpa only [pow_one, inv_eq_one_div] using hMass 1 le_rfl

end TiltedIsing.Impl.Reference.Packet7R1
