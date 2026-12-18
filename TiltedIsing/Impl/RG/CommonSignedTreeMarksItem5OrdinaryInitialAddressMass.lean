-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryChildSlices
import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AllocatedInitialPath

/-! # Joined mass of the initial ordinary address families -/

public section

open Classical
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5OrdinaryRow

/-- Price the full internal tree of an anchored input row from its
wide joined spatial weight. Every selected subset costs at most this. -/
theorem weight_mul_endpointLinks_le (r : Item5OrdinaryRow) (D : KernelChart)
    {κ κWide b τ : ℝ} (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) :
    let s := infraredScale D.shell 0
    r.weight κ b s s * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
        [] [] (r.slot.endpointLinks s) ≤ r.weight κWide b s s := by
  classical
  intro s
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  have hdegree : 0 < r.slot.degree + r.slot.word.length := Nat.zero_lt_succ _
  have hpath := r.slot.endpointPathWeight_le_cover hdegree hs hτ hκ Finset.univ
  have hpos : r.slot.endpointPositions = r.2.2.val :=
    Item5RemainderSlot.endpointPositions_nil _ _ _
  rw [hpos] at hpath
  unfold weight Item5AddressFamily.allSegmentsWeight
  have hEmpty (f : Fin ([] : List Item5WickLink).length → ℝ) : ∑ i, f i = 0 :=
    Finset.sum_eq_zero (fun i _ => i.elim0)
  simp only [ite_true, hEmpty, zero_add]
  rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ s ^ jetWordOrder r.2.1 * _)]
  apply mul_le_mul_right
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hpath (pow_nonneg hs.le _)

end Item5OrdinaryRow

namespace Item5PrimitivePrefix

variable {D : KernelChart}

/-- The actual initial unchanged prefix mass charges its endpoint once,
and keeps the entire stored internal tree. A rejected tag has zero
mass, including when the retained endpoint activity is zero. -/
theorem addressRemainder_zero_ordinary_mass_le (X : Item5PrimitivePrefix D)
    (F : Item5Cutoff) {κ κWide b τ : ℝ} (keep : List (Option ℕ) → Prop)
    (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) :
    let s := infraredScale D.shell 0
    Item5OrdinaryRow.mass
        (fun r => (X.addressRemainder 0 r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s ≤
      if keep [none] then wickJoinedNormAt X.ordinary κWide b s else 0 := by
  classical
  intro s
  by_cases hk : keep [none]
  · rw [ite_eq_left hk, ← Item5OrdinaryRow.mass_read D.p X.ordinary]
    unfold Item5OrdinaryRow.mass
    apply ENNReal.tsum_le_tsum
    intro r
    split
    · rfl
    · change r.weight κ b s s * (X.addressRemainder 0
          ⟨[], r.1 + 1, r.2.1, r.2.2.val⟩).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ keep) ≤ _
      rw [X.addressRemainder_zero_ordinary_cutoffMass F τ keep r.2.1 r.2.2.val]
      change r.weight κ b s s * (‖r.read X.ordinary‖ₑ *
          Item5AddressFamily.allSegmentsWeight D τ keep [none] [] (r.slot.endpointLinks s)) ≤
        r.weight κWide b s s * ‖r.read X.ordinary‖ₑ
      rw [show Item5AddressFamily.allSegmentsWeight D τ keep [none] []
          (r.slot.endpointLinks s) =
        Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] []
          (r.slot.endpointLinks s) by simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_true]]
      calc
        _ = (r.weight κ b s s * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
            [] [] (r.slot.endpointLinks s)) * ‖r.read X.ordinary‖ₑ := by ac_rfl
        _ ≤ _ := mul_le_mul_left (r.weight_mul_endpointLinks_le D hτ hκ) _
  · rw [ite_eq_right hk]
    unfold Item5OrdinaryRow.mass
    simp_rw [Item5OrdinaryRow.slot, X.addressRemainder_zero_ordinary_cutoffMass F τ keep]
    simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_false, mul_zero, ite_self, tsum_zero, le_refl]

/-- The marked initial address is bounded by the joined norm of the
literal chronological difference. No untouched interaction tag is
inserted at the distinguished endpoint. -/
theorem addressRemainderChange_zero_ordinary_mass_le (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) {κ κWide b τ : ℝ} (keep : List (Option ℕ) → Prop)
    (hτ : 0 ≤ τ) (hκ : κ + 12 * τ ≤ κWide) :
    let s := infraredScale D.shell 0
    Item5OrdinaryRow.mass
        (fun r => (X.addressRemainderChange Y 0 r.slot).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep)) κ b s s ≤
      if keep [] then wickJoinedNormAt (Y.ordinary.add (X.ordinary.smul (-1))) κWide b s else 0 := by
  classical
  intro s
  let K := Y.ordinary.add (X.ordinary.smul (-1))
  change _ ≤ if keep [] then wickJoinedNormAt K κWide b s else 0
  by_cases hk : keep []
  · rw [ite_eq_left hk, ← Item5OrdinaryRow.mass_read D.p K]
    unfold Item5OrdinaryRow.mass
    apply ENNReal.tsum_le_tsum
    intro r
    split
    · rfl
    · change r.weight κ b s s * (X.addressRemainderChange Y 0
          ⟨[], r.1 + 1, r.2.1, r.2.2.val⟩).cutoffMass F
            (Item5AddressFamily.allSegmentsWeight D τ keep) ≤ _
      rw [X.addressRemainderChange_zero_ordinary_cutoffMass Y F τ keep r.2.1 r.2.2.val]
      change r.weight κ b s s * (‖r.read K‖ₑ *
          Item5AddressFamily.allSegmentsWeight D τ keep [] [] (r.slot.endpointLinks s)) ≤
        r.weight κWide b s s * ‖r.read K‖ₑ
      rw [show Item5AddressFamily.allSegmentsWeight D τ keep [] []
          (r.slot.endpointLinks s) =
        Item5AddressFamily.allSegmentsWeight D τ (fun _ => True) [] []
          (r.slot.endpointLinks s) by simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_true]]
      calc
        _ = (r.weight κ b s s * Item5AddressFamily.allSegmentsWeight D τ (fun _ => True)
            [] [] (r.slot.endpointLinks s)) * ‖r.read K‖ₑ := by ac_rfl
        _ ≤ _ := mul_le_mul_left (r.weight_mul_endpointLinks_le D hτ hκ) _
  · rw [ite_eq_right hk]
    unfold Item5OrdinaryRow.mass
    simp_rw [Item5OrdinaryRow.slot, X.addressRemainderChange_zero_ordinary_cutoffMass Y F τ keep]
    simp only [Item5AddressFamily.allSegmentsWeight, hk, ite_false, mul_zero, ite_self, tsum_zero, le_refl]

end Item5PrimitivePrefix

end TiltedIsing.Impl.RG.Packet3
