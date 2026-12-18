-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import TiltedIsing.Impl.RG.CoefficientRgWeakEventMass
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import Mathlib.Tactic

/-! # Canonical event mass from the native normalization and sector floor 

Cover each C.3 tuned weight at the prescribed open
density, with the boundary product and canonical normalization at the same
dispersion and vacuum scalar. For a selected diagonal torus the prescribed
density is the normalized diagonal count vector. Choose the normalization
constants and the sector-floor constant uniformly before temperature, then
take the maximum of the torus floors in each admitted slice.
-/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Lozenge Transfer
open scoped Classical

/-- The normalized mass of the count event is at least `b / C` when its
partition sum has the sector floor at the same bulk factor as the canonical
normalization. -/
theorem canonicalSectorEventMass_of_bulkNormalization_and_sectorFloor
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange) {T : RGTorusShape} (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (hne : Nonempty (RGTorusPerfectEdgeMatching T))
    (counts : Fin 3 → ℕ) {N : ℕ} (hN : N ≤ (T.scale : ℕ)) {c C p b : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hbFloor : 0 < b)
    (hNormalization : HmsosTunedBulkNormalizationAt hb hξ w N c C p)
    (hSectorFloor : b * Real.exp (coefficientRgCanonicalVolume T * p) ≤
      hmsosTunedSectorPartition hb hξ hT w counts) :
    b / C ≤ @coefficientRgPMFEventMass _ (Subtype.fintype IsRGTorusPerfectEdgeMatching)
      (coefficientRgCanonicalLaw F hb hξ T hT w hne)
      (fun M => rgTorusPerfectMatchingOrientationCounts M = counts) _ := by
  let M := Real.exp (coefficientRgCanonicalVolume T * p)
  let Z := coefficientRgCanonicalPartitionSum F hb hξ T hT w
  let z := hmsosTunedSectorPartition hb hξ hT w counts
  obtain ⟨hZLower, hZUpper⟩ := hNormalization T hT hN
  have hZPos : 0 < Z := (mul_pos hc (Real.exp_pos _)).trans_le hZLower
  have hRatio : b / C ≤ z / Z := by
    apply (le_div_iff₀ hZPos).mpr
    calc
      b / C * Z ≤ b / C * (C * M) :=
        mul_le_mul_of_nonneg_left hZUpper (div_pos hbFloor hC).le
      _ = b * M := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
      _ ≤ z := hSectorFloor
  let law := coefficientRgCanonicalLaw F hb hξ T hT w hne
  let event (m : RGTorusPerfectEdgeMatching T) := rgTorusPerfectMatchingOrientationCounts m = counts
  let decEvent : DecidablePred event := fun m =>
    inferInstanceAs (Decidable (rgTorusPerfectMatchingOrientationCounts m = counts))
  have hMass : b / C ≤
      @coefficientRgPMFEventMass _ (centralSectorMatchingFintype T) law event decEvent := by
    calc
      b / C ≤ z / Z := hRatio
      _ = _ := by
        simpa only [z, Z, hmsosTunedSectorPartition, coefficientRgCanonicalPartitionSum] using
          (@eventMass_eq_of_normalizedWeight _ (centralSectorMatchingFintype T) law _
            (canonicalWeight_ne_top hb hξ hT w)
            (coefficientRgCanonicalLaw_apply F hb hξ T hT w hne) event decEvent).symm
  exact le_of_eventMass_le_of_event_eq hMass rfl le_rfl

end TiltedIsing.Impl.RG.Weak51
