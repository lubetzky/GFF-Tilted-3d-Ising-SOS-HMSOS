-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickExteriorFactor

/-! # Restore the probe mass of a translated positive Wick occurrence -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- At the restored positive source word, the exterior occurrence is the
transported complete probe with one reciprocal field factorial. -/
theorem sourceWickAddresses_translated_slot_mass
    (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ) (unary : Bool)
    (t : Pt) (e : PosWord) (n : ℕ) (l : Fin n → JetLeg) (x : Fin n → Pt)
    (π : Equiv.Perm (Fin n))
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) :
    let s : Item5RemainderSlot := ⟨e.1 :: e.2, n, l, x⟩
    let p := (s.exteriorProbe D π).slot
    ∀ (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p),
      let b := translateFieldMarksFiber X Y j t p (X.translateRemainder t j)
        (Y.translateRemainder t j) (X.translateRemainderChange Y t j) v
      let a := X.translateSourceWickAddresses Y j unary t s ⟨π, v⟩
      trimOccurrenceMass (X.sourceWickAddresses Y j unary (s.translateSources t)) F w W a =
        ((s.translateSources t).degree.factorial : ENNReal)⁻¹ *
          X.sourceWickProbeMass Y F j unary (p.translateSources t) b w W := by
  intro s p v b a
  have hs : s.word ≠ [] := List.cons_ne_nil _ _
  have hs' : (s.translateSources t).word ≠ [] := List.cons_ne_nil _ _
  rw [X.sourceWickAddresses_slot_gatedMass_pos Y F j unary (s.translateSources t) hs' a w W]
  rw [X.sourceWickProbeMass_translate Y F j unary t s hs π v w W]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
