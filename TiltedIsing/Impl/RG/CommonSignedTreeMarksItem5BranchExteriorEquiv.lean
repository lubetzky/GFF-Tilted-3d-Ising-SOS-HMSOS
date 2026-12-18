-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBranchWindow
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5SourceRowEnvelope

/-! # Complete exterior labels for the positive-source branch -/

@[expose] public section

open Classical

namespace TiltedIsing.Impl.RG.Packet3

/-- Exterior positions and labels before alternation, together with the
actual complete centered Wick address at the ordered source word. -/
abbrev Item5BranchExteriorLabel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (m : ℕ) (u : Pt) :=
  Σ p : Item5SourcePlacement n m u × (Fin n → JetLeg),
    Equiv.Perm (Fin n) × Item5CenteredAddress a (List.ofFn p.1.2.val)

/-- The complete branch labels, independent of the external anchor except
for the placement. The exterior permutation stays an occurrence index. -/
abbrev Item5BranchPlacementLabel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (m : ℕ) (u : Pt) :=
  Equiv.Perm (Fin n) × (Σ _owner : Fin (m + 1) → Fin (r + 1), Σ h : ChannelIx a,
    ((Fin (r + 1) → Item5InputComponent) × Item5WickMark h) ×
      ((Fin (q + q + n) → JetLeg × Pt) × Item5PinnedSources m u))

/-- The same labels with the complete relative placement resolved into
independent child requests and rooted spatial displacements. -/
abbrev Item5BranchRootedLabel {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (m : ℕ)
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :=
  Equiv.Perm (Fin n) × (Σ owner : Fin (m + 1) → Fin (r + 1), Σ h : ChannelIx a,
    ((Fin (r + 1) → Item5InputComponent) × Item5WickMark h) ×
      (((i : Fin (r + 1)) → Item5ChildAllocation (L := JetLeg) a pivot owner i) ×
        {x : Fin (r + 1) → Pt // x (owner 0) = 0}))

namespace Item5BranchPlacementLabel

variable {r q n m : ℕ} {u : Pt}
  {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}

/-- Assemble the complete label by inserting the permuted exterior legs
after the ordered centers, keeping the allocation, channel and mark. -/
def ofExterior (v : Item5BranchExteriorLabel a m u) : Item5BranchPlacementLabel a m u :=
  let π := v.2.1
  let b := v.2.2
  let owner := fun j => b.1 (Fin.cast (List.length_ofFn (f := v.1.1.2.val)).symm j)
  (π, ⟨owner, b.2.1, (fun i => b.2.2.2.1 i (Finset.mem_univ i), b.2.2.2.2),
    (jetKernelOneStepOccurrences b.2.2.1 (v.1.2 ∘ π) (v.1.1.1 ∘ π), v.1.1.2)⟩)

/-- Recover the original exterior label from a complete placement by
undoing the recorded permutation on the retained slots only. -/
def toExterior (v : Item5BranchPlacementLabel a m u) : Item5BranchExteriorLabel a m u :=
  let p := v.2.2.2.2
  let l := Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q)
  let x := Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)
  ⟨((x ∘ v.1.symm, p.2), l ∘ v.1.symm), v.1,
    item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2⟩

/-- Recover all of the original exterior data after inserting the centers. -/
theorem toExterior_ofExterior (v : Item5BranchExteriorLabel a m u) :
    (ofExterior v).toExterior = v := by
  rcases v with ⟨⟨⟨x, e⟩, l⟩, π, owner, h, z, c, k⟩
  let w := jetKernelOneStepOccurrences z (l ∘ π) (x ∘ π)
  have hx : (Prod.snd ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm) = x := by
    funext i
    simp only [w, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right,
      π.apply_symm_apply]
  have hl : (Prod.fst ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm) = l := by
    funext i
    simp only [w, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_right,
      π.apply_symm_apply]
  let he : (List.ofFn e.val).length = m + 1 := List.length_ofFn
  have ho : (fun j : Fin (List.ofFn e.val).length =>
      owner (Fin.cast he.symm (Fin.cast he j))) = owner := by
    funext j
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  have hz : w ∘ Fin.castAdd n = z := by
    funext i
    simp only [w, Function.comp_apply, jetKernelOneStepOccurrences, Fin.append_left]
  change (⟨((Prod.snd ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm, e),
      Prod.fst ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm), π,
      ⟨(fun j => owner (Fin.cast he.symm (Fin.cast he j))), h,
        w ∘ Fin.castAdd n, (fun i _ => c i (Finset.mem_univ i)), k⟩⟩ :
      Item5BranchExteriorLabel a m u) = ⟨((x, e), l), π, ⟨owner, h, z, c, k⟩⟩
  have hfields : (Prod.snd ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm,
      Prod.fst ∘ w ∘ Fin.natAdd (q + q) ∘ π.symm) = (x, l) := Prod.ext hx hl
  have hlabels : ((fun j : Fin (List.ofFn e.val).length =>
      owner (Fin.cast he.symm (Fin.cast he j))), w ∘ Fin.castAdd n) = (owner, z) :=
    Prod.ext ho hz
  exact congrArg (fun (p : ((Fin n → Pt) × (Fin n → JetLeg)) ×
      ((Fin (List.ofFn e.val).length → Fin (r + 1)) × (Fin (q + q) → JetLeg × Pt))) =>
    (⟨((p.1.1, e), p.1.2), π, ⟨p.2.1, h, p.2.2, c, k⟩⟩ : Item5BranchExteriorLabel a m u))
    (congrArg₂ Prod.mk hfields hlabels)

/-- Inserting the recovered exterior data reconstructs the complete placement. -/
theorem ofExterior_toExterior (v : Item5BranchPlacementLabel a m u) :
    ofExterior v.toExterior = v := by
  rcases v with ⟨π, owner, h, ⟨c, k⟩, z, e⟩
  let he : (List.ofFn e.val).length = m + 1 := List.length_ofFn
  have ho : (fun j : Fin (m + 1) =>
      owner (Fin.cast he (Fin.cast he.symm j))) = owner := by
    funext j
    simp only [Fin.cast_cast, Fin.cast_eq_self]
  let l := Prod.fst ∘ z ∘ Fin.natAdd (q + q)
  let x := Prod.snd ∘ z ∘ Fin.natAdd (q + q)
  let w := jetKernelOneStepOccurrences (z ∘ Fin.castAdd n) ((l ∘ π.symm) ∘ π) ((x ∘ π.symm) ∘ π)
  have hz : w = z := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [w, jetKernelOneStepOccurrences, Fin.append_left, Function.comp_apply]
    · simp only [w, l, x, jetKernelOneStepOccurrences, Fin.append_right, Function.comp_apply,
        π.symm_apply_apply, Prod.mk.eta]
  change ((π, ⟨(fun j => owner (Fin.cast he (Fin.cast he.symm j))), h, (c, k), w, e⟩) :
    Item5BranchPlacementLabel a m u) = (π, ⟨owner, h, (c, k), z, e⟩)
  rw [ho, hz]

/-- Reindex all exterior permutations, allocations, channels, components
and marks simultaneously through the complete placed Wick word. -/
def exteriorEquiv : Item5BranchExteriorLabel a m u ≃ Item5BranchPlacementLabel a m u where
  toFun := ofExterior
  invFun := toExterior
  left_inv := toExterior_ofExterior
  right_inv := ofExterior_toExterior

/-- Reindex the complete placed word, with the mark and every other
discrete label fixed, by the source-pinned rooted placement. -/
noncomputable def rootedEquiv (pivot : (i : Fin (r + 1)) → Fin (a.words i).length) :
    Item5BranchPlacementLabel a m u ≃ Item5BranchRootedLabel a m pivot :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.sigmaCongrRight fun owner =>
    Equiv.sigmaCongrRight fun _ =>
      Equiv.prodCongr (Equiv.refl _) (item5PinnedBranchEquiv a pivot owner u))

end Item5BranchPlacementLabel

end TiltedIsing.Impl.RG.Packet3
