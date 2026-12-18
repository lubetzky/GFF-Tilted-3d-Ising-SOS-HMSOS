-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5PositiveUnchangedUnaryProbe

/-! # Rooted columns of the untouched positive branch -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

/-- The placed branch data with the unmarked component tuple. -/
abbrev Item5UntouchedBranchLabel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (m : ℕ) (u : Pt) :=
  Equiv.Perm (Fin n) × (Σ _owner : Fin (m + 1) → Fin (r + 1), Σ _h : ChannelIx a,
    (Fin (r + 1) → Item5InputComponent) ×
      ((Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m u))

/-- The untouched label in independent child coordinates. Its root
is the owner of the first ordered source occurrence. -/
abbrev Item5UntouchedRootedLabel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (m : ℕ)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :=
  Equiv.Perm (Fin n) × (Σ owner : Fin (m + 1) → Fin (r + 1), Σ _h : ChannelIx a,
    (Fin (r + 1) → Item5InputComponent) ×
      (((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i) ×
        {x : Fin (r + 1) → Pt // x (owner 0) = 0}))

namespace Item5UntouchedBranchLabel

variable {D : KernelChart} {r q n m : ℕ} {u : Pt}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- Use the existing marked geometry with the unique auxiliary label
at child zero. This index only enters the coordinate conversion. -/
def geometry (v : Item5UntouchedBranchLabel a m u) : Item5BranchPlacementLabel a m u :=
  (v.1, ⟨v.2.1, v.2.2.1, (v.2.2.2.1, .inl 0), v.2.2.2.2⟩)

/-- Erase the auxiliary label from the placed geometry. -/
def ofGeometry (v : Item5BranchPlacementLabel a m u) : Item5UntouchedBranchLabel a m u :=
  (v.1, ⟨v.2.1, v.2.2.1, v.2.2.2.1.1, v.2.2.2.2⟩)

/-- An auxiliary mark at child zero stays fixed under coordinate conversion. -/
theorem geometry_ofGeometry (v : Item5BranchPlacementLabel a m u)
    (h : v.2.2.2.1.2 = .inl 0) : (ofGeometry v).geometry = v := by
  rcases v with ⟨π, owner, hist, ⟨c, k⟩, p⟩
  change k = .inl 0 at h
  subst k
  rfl

/-- Reindex the positions through the existing first-source pin equivalence. -/
noncomputable def rootedEquiv (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    Item5UntouchedBranchLabel a m u ≃ Item5UntouchedRootedLabel a m pivot :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun owner =>
    Equiv.sigmaCongrRight fun _ =>
      Equiv.prodCongr (Equiv.refl _) (item5PinnedBranchEquiv a pivot owner u))

/-- Recover the unmarked complete label read by the original probe. -/
noncomputable def fieldAddress (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5UntouchedBranchLabel d.family m u) :
    Item5UnmarkedFieldAddress v.geometry.probeSlot.degree v.geometry.probeSlot.word :=
  let p := v.2.2.2.2
  ⟨.inr ⟨r, ⟨d, rfl⟩⟩, ⟨fun k => v.2.1 (Fin.cast List.length_ofFn k),
    v.2.2.1, p.1 ∘ Fin.castAdd d.external, fun i _ => v.2.2.2.1 i⟩⟩

/-- Keep the actual recursive child tuple at that complete label. -/
noncomputable abbrev children (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5UntouchedBranchLabel d.family m u) :=
  X.untouchedChildren j v.geometry.probeSlot (v.fieldAddress d)

/-- The original exterior occurrence, with its exact field degree and
exterior permutation restored. -/
noncomputable def originalColumn (X : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5UntouchedBranchLabel d.family m 0)
    (i : (v.children X j d).Ix) :
    Σ p : Item5RelativeSourceSlot m, (X.unchangedWickAddresses j false (p.atAnchor 0)).Ix :=
  let I := Item5PrimitivePrefix.fieldRowsIx X j (X.addressRemainder j)
  let h := Item5BranchPlacementLabel.parentProbe_eq (D := D) d v.geometry
  let a : I v.geometry.probeSlot := ⟨v.fieldAddress d, i⟩
  ⟨Item5BranchPlacementLabel.parent d v.geometry,
    ⟨Item5BranchPlacementLabel.parentPermutation d v.geometry,
      Equiv.cast (congrArg I h.symm) a⟩⟩

end Item5UntouchedBranchLabel

/-- At all arities, each rooted column carries one actual child tuple. -/
abbrev Item5UntouchedRootedColumn {D : KernelChart} (X : Item5PrimitivePrefix D) (j m : ℕ)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length) :=
  Σ r : ℕ, Σ d : JetKernelOneStepColorDatum (r + 2),
    Σ v : Item5UntouchedRootedLabel d.family m (pivot r d),
      (((Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot r d)).symm v).children X j d).Ix

namespace Item5UntouchedRootedColumn

/-- Send a rooted column to the same occurrence in the original
untouched branch, before testing any cutoff or tag. -/
noncomputable def original {D : KernelChart} {X : Item5PrimitivePrefix D} {j m : ℕ}
    {pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) (i : Fin (r + 2)),
      Fin (d.family.words i).length}
    (v : Item5UntouchedRootedColumn X j m pivot) :
    Σ p : Item5RelativeSourceSlot m, (X.unchangedWickAddresses j false (p.atAnchor 0)).Ix :=
  let placed := (Item5UntouchedBranchLabel.rootedEquiv (u := 0) (pivot v.1 v.2.1)).symm v.2.2.1
  placed.originalColumn X j v.2.1 v.2.2.2

end Item5UntouchedRootedColumn

end TiltedIsing.Impl.RG.Packet3
