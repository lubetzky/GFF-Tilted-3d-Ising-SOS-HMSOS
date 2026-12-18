-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneTrimDifference
public import TiltedIsing.Impl.Reference.SmallDiscCarry
import Mathlib.Tactic

/-! # Carry variation in the centered marked plane sector -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- When the relevant incoming words agree, the small-disc plane carry
costs at most `51/100` of the signed irrelevant difference mass.
The field divisor is the common incoming divisor of the one-source sector. -/
theorem nativePositionShellRowsP_markedCarry_difference_le
    {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I) (contacts : NativePositionWordLabels C)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ)
    (U V : NativePositionWords labels) (a : ∀ m, C m → ℂ) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j
    ‖(nativeDivisor D g j)⁻¹‖ ≤ 201/200 →
    (∀ l, ¬ NativePositionIrrelevantLabel labels 1 l → U 1 l = V 1 l) →
    (∑' l : I 1, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
      (new.directions 1 (.carry l b)) (rows U a 1 (.carry l b) - rows V a 1 (.carry l b))) ≤
        (51/100 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R 1 (U - V) := by
  intro R new rows hDiv hRelevant
  have hR : 0 < R := by dsimp [R]; positivity
  unfold nativePositionPlaneIrrelevantMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro l
  let tr := nativePositionCarryTrim labels l
  let d := (nativeDivisor D g j)⁻¹
  let c := d ^ (labels.degree 1 l / 2)
  change (∑' b : tr.Branch, nativePositionPlaneLabelMass κ ρ (R/2) (tr.directions b)
    ((1 : ℂ)⁻¹ ^ (labels.degree 1 l / 2) •
      tr.measure nativePositionTrimGeometryP (c • U 1 l) b -
      (1 : ℂ)⁻¹ ^ (labels.degree 1 l / 2) •
      tr.measure nativePositionTrimGeometryP (c • V 1 l) b)) ≤ _
  simp only [inv_one, one_pow, one_smul]
  by_cases hl : NativePositionIrrelevantLabel labels 1 l
  · simp only [if_pos hl]
    have hKeep : tr = .keep hl := by
      change 3 ≤ labels.degree 1 l / 2 + (ordinaryJetOrder (labels.directions 1 l) + 1) at hl
      cases tr <;> first | rfl | omega
    have h := nativePositionPlaneIrrelevantCarry_mass_le_of_smallDisc
      (I := Unit) (f := fun _ => labels.degree 1 l) (m := (1 : Fin 2).val) (dirs := fun _ => labels.directions 1 l)
      (fun _ => labels.positive 1 l) (fun _ => labels.even 1 l) (fun _ => hl)
      κ ρ R hκ hρ hR d 1 (by simpa only [inv_one, one_mul] using hDiv)
      (fun _ => U 1 l - V 1 l)
    dsimp only at h
    unfold nativeJetPlaneFamilyMass at h
    rw [ENNReal.tsum_sigma', tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [tsum_fintype (f := fun _ : Unit => _), Fintype.sum_unique] at h
    rw [hKeep]
    simpa only [c, NativePositionTrim.measure, inv_one, one_pow, one_smul, nativePositionTrimFamily,
      nativePositionPlaneLabelMass, Pi.sub_apply, ← smul_sub] using h
  · rw [hRelevant l hl, if_neg hl]
    simp only [sub_self, nativePositionPlaneLabelMass, VectorMeasure.variation_zero,
      lintegral_zero_measure, mul_zero, tsum_zero, le_refl]

end TiltedIsing.Impl.Reference.Packet7R1
