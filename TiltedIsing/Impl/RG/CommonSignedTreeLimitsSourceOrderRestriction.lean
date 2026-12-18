-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceLocalTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5AddressFamily
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PinnedAllocation
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5Prescribed

import TiltedIsing.Impl.RG.CommonSignedTreeLimitsSourceSubwordDependence
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! # Only subword orders are needed at a fixed rooted source coefficient -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion

variable {D : KernelChart}

/-- Put the initial positive words above a fixed test order to zero. -/
@[expose] noncomputable def restrictSourceOrder (P : Item5PrescribedExpansion D) (m : ℕ) :
    Item5PrescribedExpansion D :=
  { P with initial := fun e => if e.2.length + 1 ≤ m then P.initial e else 0 }

private theorem restrictSourceOrder_mass_le (P : Item5PrescribedExpansion D) (m : ℕ)
    (κ b s ρ : ℝ) :
    item5EndpointMass (Item5Expansion.positiveWords (P.restrictSourceOrder m).initial) κ b s ρ ≤
      item5EndpointMass (Item5Expansion.positiveWords P.initial) κ b s ρ := by
  unfold item5EndpointMass
  refine ENNReal.tsum_le_tsum fun k => mul_le_mul_right (ENNReal.tsum_le_tsum fun n => ?_) _
  unfold jointSectorMass
  refine iSup_mono fun y => ENNReal.tsum_le_tsum fun e =>
    ENNReal.tsum_le_tsum fun a => ENNReal.tsum_le_tsum fun x => ?_
  cases he : List.ofFn e.val with
  | nil => simp [Item5Expansion.positiveWords]
  | cons f fs =>
    simp only [Item5Expansion.positiveWords, restrictSourceOrder]
    split_ifs
    · exact le_rfl
    · simp

/-- Restricting an initial source endpoint to the tested orders preserves
its field laws, translation and symmetry, and decreases its endpoint mass. -/
theorem restrictSourceOrder_admissible_of_admissible (P : Item5PrescribedExpansion D)
    (m : ℕ) {κ b ρ Cend Cz Cs c₁ cΓ M δ η : ℝ} {j : ℕ}
    (hP : P.Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η j) :
    (P.restrictSourceOrder m).Admissible κ b ρ Cend Cz Cs c₁ cΓ M δ η j := by
  obtain ⟨h0, hO, hLaw, hSym, hTrans, hEnd, hStep⟩ := hP
  refine ⟨h0, hO, ?_, ?_, ?_, (P.restrictSourceOrder_mass_le m κ b _ ρ).trans hEnd, hStep⟩
  · intro e n a x
    by_cases he : e.2.length + 1 ≤ m
    · simpa only [restrictSourceOrder, ite_eq_left he] using hLaw e n a x
    · simp only [restrictSourceOrder, ite_eq_right he, Pi.zero_apply, mul_zero, implies_true, and_self]
  · intro k e π
    simp only [restrictSourceOrder, List.length_ofFn, hSym k e π]
  · intro k e f t h n a x
    simp only [restrictSourceOrder, List.length_ofFn]
    split_ifs
    · exact hTrans k e f t h n a x
    · simp

/-- A word reads no initial orders above its length, on every original
finite cutoff and at every depth. -/
theorem finiteRemainder_restrictSourceOrder_of_length_le
    (P : Item5PrescribedExpansion D) (m : ℕ) (F : Item5Cutoff) (j : ℕ) (e : PosWord)
    (he : e.2.length + 1 ≤ m) (n : ℕ) (a : Fin n → JetLeg) (x : Fin n → Pt) :
    Item5Observation.finite (P.restrictSourceOrder m).toPrimitive F.1 F.2 j (.remainder e n a x) =
      Item5Observation.finite P.toPrimitive F.1 F.2 j (.remainder e n a x) := by
  let Q := (P.restrictSourceOrder m).toPrimitive
  have hInit (f : PosWord) (hf : (f.1 :: f.2).Sublist (e.1 :: e.2)) :
      Q.initial f = P.toPrimitive.initial f :=
    ite_eq_left (hf.length_le.trans he)
  have h := Q.centeredPrefix_eq_on_subwords P.toPrimitive F.1 (e.1 :: e.2) rfl
    hInit (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (j + 1)
  exact congrFun (congrFun (congrFun (h.2 e (List.Sublist.refl _)) n) a) x

end TiltedIsing.Impl.RG.Packet3.Item5PrescribedExpansion
