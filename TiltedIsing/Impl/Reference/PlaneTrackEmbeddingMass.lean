-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrackEmbedding
public import TiltedIsing.Impl.Reference.PlaneShiftBoundaryMass
import Mathlib.Tactic

/-! # Weighted mass of the aligned signed coefficient families -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Passing to the common grading preserves the whole weighted mass in
each sector. Each coefficient on the complement is zero. -/
theorem NativePositionWordExtension.familyMass_eq
    {I J : Fin 2 → Type*}
    {A : NativePositionWordLabels I} {B : NativePositionWordLabels J}
    {U : NativePositionWords A} {V : NativePositionWords B}
    (ext : NativePositionWordExtension U V) (m : Fin 2) (κ ρ s r : ℝ) :
    nativeJetPlaneFamilyMass (B.degree m) κ ρ s r (B.directions m) (V m) =
      nativeJetPlaneFamilyMass (A.degree m) κ ρ s r (A.directions m) (U m) := by
  classical
  obtain ⟨e, he, hData, hU, hV⟩ := ext
  subst A
  have hu := eq_of_heq hU
  subst U
  let F (l : J m) :=
    ENNReal.ofReal (ρ^(B.degree m l) * (Real.sqrt s)^(B.degree m l) *
      s^(ordinaryJetOrder (B.directions m l) + m.val) / s^2) *
    ∫⁻ x, referencePlanar_steinerWeight κ (r • x) ∂(V m l).variation
  have hSupport : Function.support F ⊆ Set.range (e m) := fun l hl => by
    by_contra hn
    apply hl
    simp [F, hV m l hn, VectorMeasure.variation_zero]
  change (∑' l, F l) = ∑' l, F (e m l)
  rw [← tsum_subtype_eq_of_support_subset hSupport,
    ← (Equiv.ofInjective (e m) (he m)).tsum_eq (fun l : Set.range (e m) => F l.val)]
  rfl

/-- Position halving preserves the mass when the two radii are put in
the earlier shell's units. This applies to ordinary and marked words. -/
theorem nativePositionPlaneWords_half_familyMass
    {I : Fin 2 → Type*} (A : NativePositionWordLabels I) (U : NativePositionWords A)
    (m : Fin 2) (κ ρ R : ℝ) (hρ : 0 ≤ ρ) (hR : 0 < R) :
    nativeJetPlaneFamilyMass (A.degree m) κ ρ R R (A.directions m)
      (nativePositionPlaneWords_half A U m) =
      nativeJetPlaneFamilyMass (A.degree m) κ ρ (R/2) (R/2) (A.directions m) (U m) := by
  have h := nativeJetPlaneFamilyMass_dilate (A.degree m) κ ρ (R/2) (R/2) (1/2)
    hρ (by positivity) (by norm_num) (A.directions m) (U m)
  have hR' : R / 2 / (1/2 : ℝ) = R := by ring
  change nativeJetPlaneFamilyMass (A.degree m) κ ρ (R/2/(1/2)) (R/2/(1/2))
    (A.directions m) (nativePositionPlaneWords_half A U m) = _ at h
  simpa only [hR'] using h

end TiltedIsing.Impl.Reference.Packet7R1
