-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchExteriorEquiv
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5WickProbeMass

/-! # The original cutoff in the complete rooted branch labels -/

@[expose] public section

open Classical
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3

namespace Item5BranchPlacementLabel

variable {r m : ℕ} {u : Pt} {D : KernelChart}

/-- The actual exterior probe read from a complete placement at a canonical
branch color. The permutation has already acted on the retained fields. -/
def probeSlot {q n : ℕ} {a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)}
    (v : Item5BranchPlacementLabel a m u) : Item5RemainderSlot :=
  let p := v.2.2.2.2
  ⟨List.ofFn p.2.val, n, Prod.fst ∘ p.1 ∘ Fin.natAdd (q + q),
    Prod.snd ∘ p.1 ∘ Fin.natAdd (q + q)⟩

/-- The canonical field color and its original complete address, including
the selected child's mark or the selected covariance occurrence. -/
noncomputable def fieldAddress (d : JetKernelOneStepColorDatum (r + 2))
    (v : Item5BranchPlacementLabel d.family m u) :
    Item5FieldRootAddress v.probeSlot.degree v.probeSlot.word :=
  let p := v.2.2.2.2
  ⟨.inr ⟨r, ⟨d, rfl⟩⟩, item5BranchAddressAt v.2.1 p v.2.2.1 v.2.2.2.1.1 v.2.2.2.1.2⟩

/-- The selected complete rooted label is tested against the common
degree and center windows, and against the component set of each
allocated child. No branch gate depends on the value of a child. -/
theorem fieldAddress_rooted_mem_iff (d : JetKernelOneStepColorDatum (r + 2))
    (j : ℕ) (F : LatticeWindow) (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot) :
    let a := (rootedEquiv (a := d.family) (u := u) pivot).symm v
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    fieldAddress d a ∈ ((Item5FieldRootAddress.window D j F a.probeSlot.positions).filter
        fun i => decide (i.1.siblings = 0) = false) ↔
      (⟨r, ⟨d, rfl⟩⟩ : Σ k : ℕ, {d' : JetKernelOneStepColorDatum (k + 2) //
        d'.external = d.external}) ∈ F.branch d.external ∧
      p.1 ∘ Fin.castAdd d.external ∈ F.internalAt a.probeSlot.positions d.pairs ∧
      ∀ i, v.2.2.2.1.1 i ∈ Item5CenteredState.selection D j
        (item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 i).word := by
  intro a p
  let e := List.ofFn p.2.val
  let c := v.2.2.2.1.1
  let k := v.2.2.2.1.2
  let colour : Item5FieldColor d.external := .inr ⟨r, ⟨d, rfl⟩⟩
  have hbranch : decide (colour.siblings = 0) = false := rfl
  have hw := item5BranchAddressAt_rooted_mem_window (D := D) (a := d.family) j
    (F.internalAt a.probeSlot.positions d.pairs) pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2
    v.2.2.1 c k
  rw [Finset.mem_filter]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hcolor, hlabel⟩ := Finset.mem_sigma.mp h.1
    change colour ∈ (F.self d.external).disjSum (F.branch d.external) at hcolor
    have hgate : item5BranchAddressAt v.2.1 p v.2.2.1 c k ∈
        Item5CenteredAddress.window (e := e) (F.internalAt a.probeSlot.positions d.pairs)
          (Item5CenteredState.selection D j) := by
      exact hlabel
    exact ⟨Finset.inr_mem_disjSum.mp hcolor, hw.mp hgate⟩
  · refine ⟨Finset.mem_sigma.mpr ⟨Finset.inr_mem_disjSum.mpr h.1, ?_⟩, hbranch⟩
    have hgate := hw.mpr h.2
    exact hgate

/-- The dependent child tuple of the actual Wick probe. It contains the
recursive requests selected by the chronological telescope at every child. -/
noncomputable abbrev childFamily (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2)) (v : Item5BranchPlacementLabel d.family m u) :=
  Item5PrimitivePrefix.fieldMarksChildren X Y j (X.addressRemainder j) (Y.addressRemainder j)
    (X.addressRemainderChange Y j) v.probeSlot (fieldAddress d v)

/-- The complete rooted label carries the original tuple of recursive
occurrences bijectively. In particular a repeated source label or two
equal coefficients cannot identify two columns of this comparison. -/
noncomputable def cutoffOccurrenceEquiv (X Y : Item5PrimitivePrefix D) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length) :
    (Σ v : Item5BranchRootedLabel d.family m pivot,
      (childFamily X Y j d ((rootedEquiv (u := u) pivot).symm v)).Ix) ≃
      (Σ v : Item5BranchPlacementLabel d.family m u, (childFamily X Y j d v).Ix) :=
  Equiv.sigmaCongrLeft (β := fun v : Item5BranchPlacementLabel d.family m u =>
    (childFamily X Y j d v).Ix) (rootedEquiv pivot).symm

/-- At every complete rooted occurrence the mass is the actual signed
Wick probe with its original cutoff reapplied. The single selected child
and both possibilities for the tag use the same gate. -/
theorem rooted_probeMass_eq (X Y : Item5PrimitivePrefix D) (F : Item5Cutoff) (j : ℕ)
    (d : JetKernelOneStepColorDatum (r + 2))
    (pivot : (i : Fin (r + 2)) → Fin (d.family.words i).length)
    (v : Item5BranchRootedLabel d.family m pivot)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal) :
    let a := (rootedEquiv (u := u) pivot).symm v
    let p := (item5PinnedBranchEquiv d.family pivot v.2.1 u).symm v.2.2.2.2
    ∀ i : (childFamily X Y j d a).Ix,
      X.sourceWickProbeMass Y F j false a.probeSlot ⟨fieldAddress d a, i⟩ w W =
        if (⟨r, ⟨d, rfl⟩⟩ : Σ k : ℕ, {d' : JetKernelOneStepColorDatum (k + 2) //
          d'.external = d.external}) ∈ (F.1.lattice j).branch d.external ∧
          p.1 ∘ Fin.castAdd d.external ∈ (F.1.lattice j).internalAt a.probeSlot.positions d.pairs ∧
          (∀ l, v.2.2.2.1.1 l ∈ Item5CenteredState.selection D j
            (item5RootedBranchChildRequest d.family pivot v.2.1 u v.2.2.2.2.1 v.2.2.2.2.2 l).word)
        then Item5RemainderSlot.trimOccurrenceMass (childFamily X Y j d a) F w W i
        else 0 := by
  intro a p i
  unfold Item5PrimitivePrefix.sourceWickProbeMass
  exact if_congr (fieldAddress_rooted_mem_iff (u := u) (D := D) d j (F.1.lattice j) pivot v)
    rfl rfl

end Item5BranchPlacementLabel

end TiltedIsing.Impl.RG.Packet3
