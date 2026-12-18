-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RelativeWickChildMass
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

/-! # The original relative Wick row on its restored child carrier -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

/-- The recursive child of a complete probe, with its own cutoff and
weights. Naming the scalar evaluation keeps the dependent child type
in one place when composing the original exterior and child bounds. -/
noncomputable def sourceWickProbeChildMass
    (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (F : Item5Cutoff) (p : Item5RemainderSlot)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    ENNReal :=
    trimOccurrenceMass (fieldMarksChildren X Y j (X.addressRemainder j)
        (Y.addressRemainder j) (X.addressRemainderChange Y j) p v.1) F w W v.2

/-- Dropping the outer Wick-label gate can only increase the positive
mass. The cutoff on the recursive occurrence is carried through. -/
theorem sourceWickProbeMass_le_child
    (X Y : Item5PrimitivePrefix D) (j : ℕ) (unary : Bool)
    (F : Item5Cutoff) (p : Item5RemainderSlot)
    (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    X.sourceWickProbeMass Y F j unary p v w W ≤
      sourceWickProbeChildMass X Y j F p v w W := by
  unfold sourceWickProbeMass sourceWickProbeChildMass
  split
  · exact le_rfl
  · exact zero_le

/-- Bound the original relative occurrence by the transported child
mass with its exterior factorial. The inequality drops just the
complete-label gate, after the signed Wick contribution is evaluated. -/
theorem relativeWickOccurrenceRow_le_ungated
    (X Y : Item5PrimitivePrefix D) (j m : ℕ) (unary : Bool)
    (r : Item5RelativeSourceSlot m) (u : Pt) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :
    let q := r.atAnchor 0
    ∀ (π : Equiv.Perm (Fin q.degree)),
      let p := (q.exteriorProbe D π).slot
      ∀ (v : fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
        (X.addressRemainderChange Y j) p),
        let v' := translateFieldMarksFiber X Y j u p (X.translateRemainder u j)
          (Y.translateRemainder u j) (X.translateRemainderChange Y u j) v
        item5RelativeOccurrenceRow (X.sourceWickAddresses Y j unary)
          (D.item5PositiveAddressTransport.wick X Y j unary m)
          F w κ b s t u ⟨r, ⟨π, v⟩⟩ ≤
        ((q.translateSources u).degree.factorial : ENNReal)⁻¹ *
          @sourceWickProbeChildMass D X Y j F (p.translateSources u) v' w
            (r.weight κ b s t u) := by
  intro q π p v v'
  apply (Eq.le (@relativeWickOccurrenceRow_eq_anchorZeroProbe D X Y j m unary r u F w κ b s t π v)).trans
  exact mul_le_mul_right
    (@sourceWickProbeMass_le_child D X Y j unary F (p.translateSources u) v' w (r.weight κ b s t u)) _

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
