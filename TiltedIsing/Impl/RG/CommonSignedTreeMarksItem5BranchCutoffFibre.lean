-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffCover

/-! # The complete rooted fibres of the original positive branch cutoff -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

open Item5BranchPlacementLabel

/-- The same complete columns at the zero anchor in placed coordinates.
The child occurrence type remains the one read by the original probe. -/
abbrev Item5PlacedCutoffColumn {D : KernelChart} (X Y : Item5PrimitivePrefix D) (j m : ℕ) :=
  Σ r : ℕ, Σ d : JetKernelOneStepColorDatum (r + 2),
    Σ v : Item5BranchPlacementLabel d.family m 0, (childFamily X Y j d v).Ix

namespace Item5PlacedCutoffColumn

variable {D : KernelChart} {X Y : Item5PrimitivePrefix D} {j m : ℕ}

/-- Map the complete columns from all arities to the original cutoff
occurrences, independently of the cutoff and the tag restriction. -/
noncomputable def original (v : Item5PlacedCutoffColumn X Y j m) :
    Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (p.atAnchor 0)).Ix :=
  originalColumn X Y j v.2.1 v.2.2.1 v.2.2.2

/-- The original cutoff mass read at a complete exterior column.
The restored signed probe is given by `originalColumn_row_eq`. -/
noncomputable def row (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ)
    (u : Pt) (v : Item5PlacedCutoffColumn X Y j m) : ENNReal :=
  item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
    (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t u v.original

private noncomputable abbrev originalRow (X Y : Item5PrimitivePrefix D) (j m : ℕ)
    (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) :=
  item5RelativeOccurrenceRow (X.sourceWickAddresses Y j false)
    (D.item5PositiveAddressTransport.wick X Y j false m) F w κ b s t

private theorem originalRow_eq_zero_of_excluded (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt) (a : Item5RelativeSourceSlot m)
    (π : Equiv.Perm (Fin (a.atAnchor 0).degree)) :
    let p := ((a.atAnchor 0).exteriorProbe D π).slot
    ∀ v : Item5PrimitivePrefix.fieldMarksIx X Y j (X.addressRemainder j) (Y.addressRemainder j)
      (X.addressRemainderChange Y j) p,
      v.1 ∉ (Item5FieldRootAddress.window D j (F.1.lattice j) p.positions).filter
        (fun c => decide (c.1.siblings = 0) = false) →
      originalRow X Y j m F w κ b s t u ⟨a, ⟨π, v⟩⟩ = 0 := by
  intro p v hv
  have hrow := X.relativeWickOccurrenceRow_eq_anchorZeroProbe Y j m false a u F w κ b s t π v
  have hz := X.sourceWickProbeMass_translate_eq_zero_of_not_mem Y F j false u p
    v hv w (a.weight κ b s t u)
  have join {l g x : ENNReal} (hr : l = g * x) (hx : x = 0) : l = 0 := by
    rw [hr, hx, mul_zero]
  with_reducible exact join hrow hz

private theorem originalRow_zero_or_in_range (X Y : Item5PrimitivePrefix D)
    (j m : ℕ) (F : Item5Cutoff) (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal)
    (κ b s t : ℝ) (u : Pt)
    (a : Σ p : Item5RelativeSourceSlot m, (X.sourceWickAddresses Y j false (p.atAnchor 0)).Ix) :
    originalRow X Y j m F w κ b s t u a = 0 ∨
      ∃ v : Item5PlacedCutoffColumn X Y j m, v.original = a := by
  rcases a with ⟨p, π, i⟩
  let q := ((p.atAnchor 0).exteriorProbe D π).slot
  by_cases hi : i.1 ∈ (Item5FieldRootAddress.window D j (F.1.lattice j) q.positions).filter
      (fun c => decide (c.1.siblings = 0) = false)
  · obtain ⟨r, d, v, k, hcol⟩ := X.sourceWickBranch_exists_column_of_selected Y j m F p π i hi
    let c : Item5PlacedCutoffColumn X Y j m := ⟨r, d, v, k⟩
    have hc : c.original = ⟨p, ⟨π, i⟩⟩ := hcol
    exact Or.inr ⟨c, hc⟩
  · exact Or.inl (originalRow_eq_zero_of_excluded X Y j m F w κ b s t u p π i hi)

private theorem row_le_fibre {I C : Type} (out : I → ENNReal) (column : C → ENNReal)
    (f : C → I) (h : ∀ c, out (f c) = column c)
    (cover : ∀ i, out i = 0 ∨ ∃ c, f c = i) (i : I) :
    out i ≤ ∑' c : {c // f c = i}, column c.val := by
  rcases cover i with hi | ⟨c, hc⟩
  · exact hi.trans_le zero_le
  · exact ((congrArg out hc.symm).trans (h c)).le.trans
      (ENNReal.le_tsum (f := fun c : {c // f c = i} => column c.val) ⟨c, hc⟩)

/-- Bound the actual original branching row by the fibre over its relative
occurrence. This holds with every common cutoff and segment weight,
including the untagged weight and every retained tag. -/
theorem original_row_le_fibre (X Y : Item5PrimitivePrefix D) (j m : ℕ) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (κ b s t : ℝ) :
    let A := X.sourceWickAddresses Y j false
    ∀ (u : Pt) (a : Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix),
      item5RelativeOccurrenceRow A (D.item5PositiveAddressTransport.wick X Y j false m)
          F w κ b s t u a ≤
        ∑' v : {v : Item5PlacedCutoffColumn X Y j m // v.original = a}, row F w κ b s t u v.val := by
  intro A u a
  let I := Σ p : Item5RelativeSourceSlot m, (A (p.atAnchor 0)).Ix
  let C := Item5PlacedCutoffColumn X Y j m
  let f : C → I := original
  let out : I → ENNReal := originalRow X Y j m F w κ b s t u
  let col : C → ENNReal := row F w κ b s t u
  have hc (c : C) : out (f c) = col c := rfl
  have h := originalRow_zero_or_in_range X Y j m F w κ b s t u
  with_reducible exact @row_le_fibre I C out col f hc h a

end Item5PlacedCutoffColumn

end TiltedIsing.Impl.RG.Packet3
