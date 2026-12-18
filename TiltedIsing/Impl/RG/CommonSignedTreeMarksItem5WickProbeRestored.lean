-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

/-! # The restored complete Wick label and its child mass -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- At the restored probe, enlarge the cutoff by forgetting its outer
complete-label gate. The recursive occurrence still uses the actual
translated child equivalence, including its own cutoff. -/
theorem sourceWickProbeMass_translate_le_childMass
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (t : Pt) (p : Item5RemainderSlot)
    (a : Item5FieldRootAddress p.degree p.word)
    (i : fieldMarksChildIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p a)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let old := X.addressRemainder j
    let new := Y.addressRemainder j
    let marked := X.addressRemainderChange Y j
    let ho := X.translateRemainder t j
    let hn := Y.translateRemainder t j
    let hm := X.translateRemainderChange Y t j
    let a' := Item5FieldRootAddress.translateEquiv p.word t a
    let b := translateFieldMarksFiber X Y j t p ho hn hm ⟨a, i⟩
    let i' := a.2.translateChildAddresses (D := D) (j := j) t
      (fun k => X.history k.val) (fun k => Y.history k.val)
      (X.source j) (Y.source j) a.1.datum.mask (X.paired j).value (Y.paired j).value
      (fun k => p.legs (Fin.cast a.1.external_eq k))
      (fun k => p.positions (Fin.cast a.1.external_eq k)) ho hn hm i
    X.sourceWickProbeMass Y F j unary (p.translateSources t) b w W ≤
      trimOccurrenceMass (fieldMarksChildren X Y j old new marked (p.translateSources t) a')
        F w W i' := by
  intro old new marked ho hn hm a' b i'
  unfold sourceWickProbeMass
  split
  · rw [translateFieldMarksFiber_childMass_at_mk X Y j t p ho hn hm a i F w W]
  · exact zero_le

/-- A translated probe absent from the original complete-label window
contributes zero, with the recursive mass still left unexpanded. -/
theorem sourceWickProbeMass_translate_eq_zero_of_not_mem
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (t : Pt) (p : Item5RemainderSlot)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (h : v.1 ∉ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
      (fun i => decide (i.1.siblings = 0) = unary))
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let ho := X.translateRemainder t j
    let hn := Y.translateRemainder t j
    let hm := X.translateRemainderChange Y t j
    let b := translateFieldMarksFiber X Y j t p ho hn hm v
    X.sourceWickProbeMass Y F j unary (p.translateSources t) b w W = 0 := by
  intro ho hn hm b
  have hlabel : b.1 = Item5FieldRootAddress.translateEquiv p.word t v.1 :=
    translateFieldMarksFiber_label X Y j t p ho hn hm v
  have hwindow : b.1 ∉ (Item5FieldRootAddress.window D j (F.1.lattice j)
      (p.translateSources t).positions).filter
      (fun i => decide (i.1.siblings = 0) = unary) := by
    rw [hlabel]
    exact fun hb => h ((sourceWick_window_translate_iff j unary (F.1.lattice j)
      p.positions t v.1).mp hb)
  unfold sourceWickProbeMass
  rw [ite_eq_right hwindow]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
