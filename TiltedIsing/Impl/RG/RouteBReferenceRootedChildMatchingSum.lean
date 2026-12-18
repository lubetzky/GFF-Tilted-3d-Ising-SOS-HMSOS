-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceRootedMatchingFlavours
public import TiltedIsing.Impl.RG.RouteBReferenceMatchingChildLabels

/-! # The rooted Fourier sum in independently restricted child words -/

public section

open scoped BigOperators
open TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3

/-- At a fixed ordered source-colour word, the surviving terms of
one rooted Wick matching have the independent child-label restrictions
used by the incoming Fourier readout. The weight can include the
neutral phase and other factors depending on the rooted positions. -/
theorem vacuumRootedChildMatching_tsum_eq_flavours
    (D : AdaptedInfraredCutoffData) (K : Fin 2 → ℝ × ℝ → ℂ)
    {r q m : ℕ} (A : GaussianOccurrenceFamily (Fin r) (q+q+0))
    (pivot : (i : Fin r) → Fin (A.words i).length) (owner : Fin (m+1) → Fin r)
    (σ : Equiv.Perm (Fin q)) (c : Fin (m+1) → Fin 3) :
    let Child i := Item5ChildAllocation (L := JetLeg) A pivot owner i
    let C := {x : Fin r → Pt // x (owner 0) = 0}
    let I := ((i : Fin r) → Child i) × C
    let colour (y : I) := fun l => (item5BranchSourceOffsets y.1 l).2
    let z (y : I) (l : Fin (q+q+0)) :=
      let a := (y.1 (A.owner l)).1.val (A.wordSlot l)
      (a.1, a.2 + y.2.val (A.owner l))
    let X (ω : Fin q → Fin 2) (i : Fin r) := {u : Child i //
      (∀ l, (u.1.val l).1.1 = routedSlotLabels σ ω Fin.elim0 ((A.words i).get l)) ∧
        (∀ l, (u.2 l).2 = c l.val)}
    ∀ test : I → ℂ,
    let row (y : I) := test y *
      gaussianMomentCoefficient (jetKernelOneStepCovariance (sourceRGShellPairing D K).value (z y)) σ
    Summable (fun y : {y // colour y = c} => ‖row y.val‖) →
    (∑' y : {y // colour y = c}, row y.val) =
      ∑ ω : Fin q → Fin 2, ∑' y : ((i : Fin r) → X ω i) × C,
        row (fun i => (y.1 i).val, y.2) := by
  intro Child C I colour z X test row hMass
  rw [vacuumRootedMatching_tsum_eq_flavours D K σ
    (fun y : {y // colour y = c} => z y.val) (fun y => test y.val) hMass]
  apply Finset.sum_congr rfl
  intro ω _
  let label := routedSlotLabels σ ω (Fin.elim0 : Fin 0 → Fin 4)
  let B (y : I) := ∀ l, (z y l).1.1 = label l
  let Col (y : I) := ∀ l, colour y l = c l
  let E := (Equiv.subtypeSubtypeEquivSubtypeInter (fun y : I => colour y = c) B).trans
    (Equiv.subtypeEquivRight (p := fun y : I => colour y = c ∧ B y)
      (q := fun y => B y ∧ Col y) (fun _ => and_comm.trans (and_congr Iff.rfl funext_iff)))
  refine (E.tsum_eq (fun y => row y.val)).trans ?_
  exact matchedChildSum_of_labels A pivot owner label c row

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
