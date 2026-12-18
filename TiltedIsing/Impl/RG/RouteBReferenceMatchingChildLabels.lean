-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceScalarAllocationIntegral

/-! # Local label restrictions on the rooted scalar matching -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- A global assignment of the fast labels and the original source
colours fixes the corresponding local labels of every rooted child.
The placement and each child's derivative labels stay in the sum. -/
theorem matchedChildSum_of_labels {r N m : ℕ} (A : GaussianOccurrenceFamily (Fin r) N)
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (m + 1) → Fin r)
    (label : Fin N → Fin 4) (colour : Fin (m + 1) → Fin 3) :
    let Child i := Item5ChildAllocation (L := JetLeg) A pivot owner i
    let C := {x : Fin r → Pt // x (owner 0) = 0}
    let I := ((i : Fin r) → Child i) × C
    let X i := {z : Child i // (∀ k, (z.1.val k).1.1 = label ((A.words i).get k)) ∧
      ∀ k, (z.2 k).2 = colour k.val}
    let field (z : (i : Fin r) → Child i) (l : Fin N) :=
      ((z (A.owner l)).1.val (A.wordSlot l)).1.1
    let P (y : I) :=
      (∀ l, field y.1 l = label l) ∧ (∀ l, (item5BranchSourceOffsets y.1 l).2 = colour l)
    ∀ F : I → ℂ, (∑' y : {y // P y}, F y.val) =
      ∑' y : ((i : Fin r) → X i) × C, F (fun i => (y.1 i).val, y.2) := by
  intro Child C I X field P F
  let Q (z : (i : Fin r) → Child i) :=
    ∀ i, (∀ k, ((z i).1.val k).1.1 = label ((A.words i).get k)) ∧
      ∀ k, ((z i).2 k).2 = colour k.val
  have hQ (y : I) : P y ↔ Q y.1 := by
    constructor
    · intro h i
      constructor
      · intro k
        let l := (A.words i).get k
        have hk : (⟨A.owner l, A.wordSlot l⟩ : Σ j, Fin (A.words j).length) = ⟨i,k⟩ :=
          A.wordSlotsEquiv.injective (A.get_wordSlot l)
        exact (congrArg (fun s : Σ j, Fin (A.words j).length =>
          ((y.1 s.1).1.val s.2).1.1) hk).symm.trans (h.1 l)
      · rintro ⟨l, hl⟩
        subst i
        exact h.2 l
    · intro h
      exact ⟨fun l => by
        simpa only [A.get_wordSlot] using (h (A.owner l)).1 (A.wordSlot l),
        fun l => (h (owner l)).2 ⟨l,rfl⟩⟩
  let E : (((i : Fin r) → X i) × C) ≃ {y : I // P y} :=
    (((Equiv.subtypePiEquivPi (p := fun (i : Fin r) (z : Child i) =>
      (∀ k, (z.1.val k).1.1 = label ((A.words i).get k)) ∧
      ∀ k, (z.2 k).2 = colour k.val)).symm.prodCongr (Equiv.refl C)).trans
      (Equiv.prodSubtypeFstEquivSubtypeProd (p := Q)).symm).trans
      (Equiv.subtypeEquivRight (fun y => (hQ y).symm))
  exact (E.tsum_eq fun y => F y.val).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
