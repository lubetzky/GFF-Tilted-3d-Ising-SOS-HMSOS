-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickProbe

/-! # The relative Wick row at its original exterior probe -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem relativeSourceWord_ne_nil {m : ℕ} (r : Item5RelativeSourceSlot m) :
    (r.atAnchor 0).word ≠ [] := by
  rw [r.atAnchor_zero]
  exact List.cons_ne_nil _ _

/-- Use the exterior permutation and complete Wick child on the original
anchor-zero carrier. The restored relative occurrence then reads the
gated probe with exactly one exterior factorial. -/
theorem relativeWickOccurrenceRow_eq_anchorZeroProbe
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j unary
    let q := r.atAnchor 0
    ∀ (π : Equiv.Perm (Fin q.degree)),
      let p := (q.exteriorProbe D π).slot
      ∀ (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) p),
        let v' := translateFieldMarksFiber X Y j u p (X.translateRemainder u j)
          (Y.translateRemainder u j) (X.translateRemainderChange Y u j) v
        item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j unary m)
          F w κ b s t u ⟨r, ⟨π, v⟩⟩ =
        ((q.translateSources u).degree.factorial : ENNReal)⁻¹ *
          X.sourceWickProbeMass Y F j unary (p.translateSources u) v' w (r.weight κ b s t u) := by
  intro A q π p v v'
  let W := r.weight κ b s t u
  let z := X.translateSourceWickAddresses Y j unary u q ⟨π, v⟩
  have hq : q.word ≠ [] := relativeSourceWord_ne_nil r
  have hq' : (q.translateSources u).word ≠ [] := fun h => hq (List.map_eq_nil_iff.mp h)
  rw [X.relativeWickOccurrenceRow_eq_translatedMass Y j m unary r u F w κ b s t ⟨π, v⟩]
  change trimOccurrenceMass (A (q.translateSources u)) F w W z = _
  rw [X.sourceWickAddresses_slot_gatedMass_pos Y F j unary (q.translateSources u) hq' z w W]
  rw [X.sourceWickProbeMass_translate Y F j unary u q hq π v w W]

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
