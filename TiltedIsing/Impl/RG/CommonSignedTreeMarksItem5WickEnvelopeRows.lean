-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # Actual inherited Wick occurrence families in the envelope coordinates -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

variable {D : KernelChart}

/-- Retain the exterior permutation, complete Wick label, allocated child
requests and their recursive occurrences on the same finite cutoff.
The complete sine Wick factor is already in the coefficient. -/
noncomputable def sourceWickAddresses (X Y : Item5PrimitivePrefix D)
    (j : ℕ) (unary : Bool) (r : Item5RemainderSlot) : Item5AddressFamily :=
  let H : Hist j := fun i => X.history i.val
  let H' : Hist j := fun i => Y.history i.val
  .bind (fun _ => Finset.univ) fun π =>
    let p := r.exteriorProbe D π
    .scale p.weight (.bind (fun F =>
      (Item5FieldRootAddress.window (e := p.slot.word) D j (F.1.lattice j)
        p.slot.positions).filter fun i => decide (i.1.siblings = 0) = unary) fun i =>
      i.2.addressChildren (D := D) H H' (X.source j) (Y.source j) i.1.datum.mask
        (X.paired j).value (Y.paired j).value
        (fun l => p.slot.legs (Fin.cast i.1.external_eq l))
        (fun l => p.slot.positions (Fin.cast i.1.external_eq l))
        (X.addressRemainder j) (Y.addressRemainder j) (X.addressRemainderChange Y j))

/-- The occurrence family has exactly the previous fixed-pin cutoff mass.
This equality preserves the requested unary or branching selection. -/
theorem sourceWickMarkMassAtPin_eq_addressMass (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (unary : Bool) (κ b τ : ℝ) (m : ℕ) (u : Pt)
    (keep : List (Option ℕ) → Prop) :
    X.sourceWickMarkMassAtPin Y F j unary κ b τ m u keep =
      item5SourceAddressMassAtPin
        (fun r => (X.sourceWickAddresses Y j unary r).cutoffMass F
          (Item5AddressFamily.allSegmentsWeight D τ keep))
        κ b (infraredScale D.shell j) (infraredScale D.shell (j + 1)) m u := by
  unfold sourceWickMarkMassAtPin
  dsimp only
  apply congrArg (fun A => item5SourceAddressMassAtPin A κ b
    (infraredScale D.shell j) (infraredScale D.shell (j + 1)) m u)
  funext r
  simp only [sourceWickAddresses, Item5AddressFamily.cutoffMass_bind,
    Item5AddressFamily.cutoffMass_scale]

/-- An envelope on the actual Wick occurrences controls the original
summed-anchor norm at each physical value of the first anchor. -/
theorem sourceWickMarkMassAtPin_le_of_occurrenceEnvelope (X Y : Item5PrimitivePrefix D)
    (F : Item5Cutoff) (j : ℕ) (unary : Bool) (κ b τ : ℝ) (m : ℕ) (u : Pt)
    (keep : List (Option ℕ) → Prop) {cap : ENNReal}
    (pull : ∀ (v : Pt) (r : Item5RelativeSourceSlot m),
      (X.sourceWickAddresses Y j unary (r.atAnchor 0)).Ix ≃
        (X.sourceWickAddresses Y j unary (r.atAnchor v)).Ix)
    (h : Env (item5RelativeOccurrenceRow (X.sourceWickAddresses Y j unary) pull F
      (Item5AddressFamily.allSegmentsWeight D τ keep) κ b
      (infraredScale D.shell j) (infraredScale D.shell (j + 1))) cap) :
    X.sourceWickMarkMassAtPin Y F j unary κ b τ m u keep ≤ cap := by
  rw [sourceWickMarkMassAtPin_eq_addressMass]
  exact item5SourceAddressMassAtPin_le_of_occurrenceEnvelope _ _ F _ κ b _ _ u h

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
