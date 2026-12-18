-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteParentPlacement
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondCompleteChildSeries
import Mathlib.Tactic

/-! # The resolved parent index in relative and rooted coordinates -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Fixed insertion count with the child degrees and the ordered selection
followed by the independent relative placements and the child sources. -/
abbrev SecondCompleteRelativeIndex (s d : ℕ) :=
  Σ degree : Fin (s + 1) → ℕ, Σ _e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
    (Fin s → Position) × (∀ i, SecondCompleteChildIndex (degree i))

/-- The corresponding test data in rooted Wick coordinates. -/
abbrev SecondCompleteRootedIndex (s d : ℕ) :=
  Σ i : RootedTopWord d × PlaneWickDatum (s + 1) d, ∀ j : Fin (s + 1),
    SecondCompletePointFiber (i.2.degree j) (secondParentInputWord ⟨s, i⟩ j)

/-- Resolved child sources over an already restored rooted parent. -/
abbrev secondRestoredChildFiber {s d : ℕ} (R : SecondRootedRestoredDatum s d) :=
  ∀ i : Fin (s + 1), SecondCompletePointFiber (R.val.1 i) (fun j => R.val.2.1 ⟨i, j⟩)

/-- Pack the restored parent and the individual child fibers into one
tuple with the degrees and external selection fixed. -/
def secondCompleteRestoredEquiv (s d : ℕ) :
    (Σ R : SecondRootedRestoredDatum s d, secondRestoredChildFiber R) ≃
      Σ degree : Fin (s + 1) → ℕ, Σ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
        SecondPlacedChildTuple e where
  toFun A := ⟨A.1.val.1, A.1.val.2.2,
    ⟨(A.1.val.2.1, fun i => (A.2 i).val), A.1.property, fun i j => congrFun (A.2 i).property j⟩⟩
  invFun A := ⟨⟨⟨A.1, A.2.2.val.1, A.2.1⟩, A.2.2.property.1⟩,
    fun i => ⟨A.2.2.val.2 i, funext (A.2.2.property.2 i)⟩⟩
  left_inv := by
    rintro ⟨⟨⟨degree, u, e⟩, _⟩, child⟩
    rfl
  right_inv := by
    rintro ⟨degree, e, ⟨⟨u, child⟩, _⟩⟩
    rfl

/-- Lift Wick restoration to the family of resolved child choices. -/
noncomputable def secondRootedToCompleteRestoredEquiv (s d : ℕ) :
    SecondCompleteRootedIndex s d ≃ Σ R : SecondRootedRestoredDatum s d, secondRestoredChildFiber R :=
  Equiv.sigmaCongr (secondParentWickRestoreEquiv s d) fun i =>
    Equiv.refl (∀ j : Fin (s + 1), SecondCompletePointFiber (i.2.degree j)
      (secondParentInputWord ⟨s, i⟩ j))

/-- Reindex the complete uncollected Wick sum, retaining all the printed
child choices and the parent external embedding. At any fixed insertion
count no multiplicity is lost in replacing relative placements by
rooted output and internal positions. -/
noncomputable def secondCompleteParentReindex (s d : ℕ) :
    SecondCompleteRelativeIndex s d ≃ SecondCompleteRootedIndex s d :=
  (Equiv.sigmaCongrRight fun degree => Equiv.sigmaCongrRight fun e =>
    secondCompleteParentPlacementEquiv degree e).trans
      ((secondCompleteRestoredEquiv s d).symm.trans (secondRootedToCompleteRestoredEquiv s d).symm)

end TiltedIsing.Impl.Reference.GMT17Printed
