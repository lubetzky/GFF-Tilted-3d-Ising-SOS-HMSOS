-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickCanonicalRow

/-! # Transport the relative Wick occurrence row to its absolute query -/

public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem trimOccurrenceMass_cast_slot (A : Item5RemainderSlot → Item5AddressFamily)
    {p q : Item5RemainderSlot} (hp : p = q) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (W : ENNReal) (v : (A p).Ix) :
    trimOccurrenceMass (A q) F w W (Equiv.cast (congrArg (fun x => (A x).Ix) hp) v) =
      trimOccurrenceMass (A p) F w W v := by
  subst q
  rfl

private theorem relativeOccurrenceRow_trimOccurrenceMass {m : ℕ}
    (A : Item5RemainderSlot → Item5AddressFamily)
    (T : ∀ (u : Pt) (r : Item5RelativeSourceSlot m),
      (A (r.atAnchor 0)).Ix ≃ (A (r.atAnchor u)).Ix)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (r : Item5RelativeSourceSlot m) (i : (A (r.atAnchor 0)).Ix) :
    item5RelativeOccurrenceRow A T F w κ b s t u ⟨r, i⟩ =
      trimOccurrenceMass (A (r.atAnchor u)) F w (r.weight κ b s t u) (T u r i) := by
  rfl

/-- The source-weighted induction row is the mass of the translated
occurrence at its restored query. The comparison keeps its selection,
coefficient and segment data together through the slot cast. -/
theorem relativeWickOccurrenceRow_eq_translatedMass
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j unary
    ∀ (i : (A (r.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j unary m)
        F w κ b s t u ⟨r, i⟩ =
      trimOccurrenceMass (A ((r.atAnchor 0).translateSources u)) F w (r.weight κ b s t u)
        (X.translateSourceWickAddresses Y j unary u (r.atAnchor 0) i) := by
  intro A i
  let p := r.atAnchor 0
  let i' := X.translateSourceWickAddresses Y j unary u p i
  let W := r.weight κ b s t u
  have hp : p.translateSources u = r.atAnchor u := (r.atAnchor_eq_translate_zero u).symm
  rw [relativeOccurrenceRow_trimOccurrenceMass]
  have htransport : D.item5PositiveAddressTransport.wick X Y j unary m u r i =
      Equiv.cast (congrArg (fun x => (A x).Ix) hp) i' := rfl
  rw [htransport]
  exact trimOccurrenceMass_cast_slot A hp F w W i'

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
