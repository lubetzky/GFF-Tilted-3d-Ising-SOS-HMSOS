-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickTranslatedChild

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow

/-! # The sourced Wick gate at an explicit probe slot -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- The mass in a selected complete Wick label, before the exterior scalar. -/
noncomputable def sourceWickProbeMass (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff)
    (j : ℕ) (unary : Bool) (p : Item5RemainderSlot)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    ENNReal :=
  if v.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
      (fun i => decide (i.1.siblings = 0) = unary) then
    trimOccurrenceMass (fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p v.1) F w W v.2
  else 0

/-- Split the outer exterior sum and the inner complete-label gate at their
original dependent slot. -/
theorem sourceWickAddresses_slot_gatedMass
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (s : Item5RemainderSlot) (π : Equiv.Perm (Fin s.degree))
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (s.exteriorProbe D π).slot)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    trimOccurrenceMass (X.sourceWickAddresses Y j unary s) F w W ⟨π, v⟩ =
      ‖(s.exteriorProbe D π).weight‖ₑ *
        X.sourceWickProbeMass Y F j unary (s.exteriorProbe D π).slot v w W := by
  let p := s.exteriorProbe D π
  let C := fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j)
  let Z (ρ : Equiv.Perm (Fin s.degree)) (G : Item5Cutoff) :=
    (Item5FieldRootAddress.window (e := (s.exteriorProbe D ρ).slot.word) D j (G.1.lattice j)
      (s.exteriorProbe D ρ).slot.positions).filter (fun i => decide (i.1.siblings = 0) = unary)
  let B (ρ : Equiv.Perm (Fin s.degree)) := Item5AddressFamily.bind (Z ρ) (C (s.exteriorProbe D ρ).slot)
  let L (ρ : Equiv.Perm (Fin s.degree)) := (B ρ).scale (s.exteriorProbe D ρ).weight
  have ho := trimOccurrenceMass_bind (fun _ => Finset.univ) L F w W ⟨π, v⟩
  have hi := trimOccurrenceMass_bind (Z π) (C p.slot) F w W v
  calc
    _ = trimOccurrenceMass (L π) F w W v := ho.trans (ite_eq_left (Finset.mem_univ π))
    _ = ‖p.weight‖ₑ * trimOccurrenceMass (B π) F w W v :=
      trimOccurrenceMass_scale (B π) p.weight F w W v
    _ = _ := by
      apply congrArg (‖p.weight‖ₑ * ·)
      rw [hi]
      unfold sourceWickProbeMass
      by_cases h : v.1 ∈ Z π F
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]

private theorem probeMass_eq_of_heq {P : Type} {I : P → Type} (f : (p : P) → I p → ENNReal)
    {p q : P} (hp : p = q) (a : I p) (b : I q) (hab : HEq a b) : f p a = f q b := by
  subst q
  rw [eq_of_heq hab]

/-- Read the gated mass at the translated probe by transporting the complete
label and its recursive child together. -/
theorem sourceWickProbeMass_translate
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (t : Pt) (s : Item5RemainderSlot) (hs : s.word ≠ [])
    (π : Equiv.Perm (Fin s.degree))
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) (s.exteriorProbe D π).slot)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let p := (s.exteriorProbe D π).slot
    let b := translateFieldMarksFiber X Y j t p (X.translateRemainder t j)
      (Y.translateRemainder t j) (X.translateRemainderChange Y t j) v
    let a := X.translateSourceWickAddresses Y j unary t s ⟨π, v⟩
    X.sourceWickProbeMass Y F j unary ((s.translateSources t).exteriorProbe D a.1).slot a.2 w W =
      X.sourceWickProbeMass Y F j unary (p.translateSources t) b w W := by
  intro p b a
  let I (q : Item5RemainderSlot) := fieldMarksIx X Y j (X.addressRemainder j)
    (Y.addressRemainder j) (X.addressRemainderChange Y j) q
  let B (q : Item5RemainderSlot) (v : I q) := X.sourceWickProbeMass Y F j unary q v w W
  have hp : a.1 = π := rfl
  have hslot : ((s.translateSources t).exteriorProbe D a.1).slot = p.translateSources t :=
    (congrArg (fun k => ((s.translateSources t).exteriorProbe D k).slot) hp).trans
      (s.exteriorProbe_slot_translate_pos D hs t π)
  have h := translateFieldMarks_exterior_heq_at_mk X Y j t s hs (X.translateRemainder t j)
    (Y.translateRemainder t j) (X.translateRemainderChange Y t j) π v
  exact @probeMass_eq_of_heq _ I B _ _ hslot a.2 b h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
