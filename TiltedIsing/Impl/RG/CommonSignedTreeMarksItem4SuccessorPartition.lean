-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorSigned
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorAddresses
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksBirthAddress
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4SuccessorSigned
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import Mathlib.Tactic

/-! # Literal evaluation on the successor address partition -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4Propagate_cast_zero (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p)
    (k m : ℕ) (hm : m = 0) {I : Type} (K : I → JetKernel D.p)
    (e : I = Item4SuffixIx k I m) (i : I) :
    D.item4Propagate V u g k K m (cast e i) = K i := by
  subst m
  rfl

/-- At its birth shell a distinguished address evaluates to its seed,
including the address with an empty suffix. -/
theorem Item4Pencil.mark_of_current_birth
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q J)
    (c : Item4BirthChannel) (i : Item4SeedIx D.loc J c) :
    let e : Item4SeedIx D.loc J c = Item4SuffixIx J (Item4SeedIx D.loc J c) (J - J) := by
      rw [Nat.sub_self]
      rfl
    P.mark x v ⟨Fin.last J, c, cast e i⟩ = (P.seed x v J c).term i := by
  intro e
  exact item4Propagate_cast_zero D _ _ _ J (J - J) (Nat.sub_self J) _ e i

private theorem item4Propagate_cast_succ (D : KernelChart) (V : JetKernel D.p)
    (u : ℕ → JetFlowLocalVector × ℂ) (g : ℕ → JetKernelOneStepPairingData D.p)
    (k n J m : ℕ) (hJ : k + n = J) (hm : m = n + 1)
    {I : Type} (K : I → JetKernel D.p)
    (e : SingleMarkStepIx (Item4RootIx J) (Item4SuffixIx k I n) = Item4SuffixIx k I m)
    (i : SingleMarkStepIx (Item4RootIx J) (Item4SuffixIx k I n)) :
    let H : Hist (J + 1) := fun a => u a.val
    let R := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    D.item4Propagate V u g k K m (cast e i) =
      U.endpointMarkedContract (g (J + 1))
        (fun a => (D.rem (J + 1) (D.item4Propagate V u g k K n a)).normalize (1 + KernelChart.z H)) i := by
  subst J
  subst m
  rfl

/-- The successor address in a fixed older birth fibre performs one
contraction on its distinguished child. The contraction is the actual
prepared one, with the previous fixed remainder in its marked slot. -/
theorem Item4Pencil.mark_of_inherited_fiber
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q (J + 1))
    (k : Fin (J + 1)) (c : Item4BirthChannel)
    (i : SingleMarkStepIx (Item4RootIx J)
      (Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val))) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let H : Hist (J + 1) := fun a => u a.val
    let R := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let K := (P.seed x v k.val c).term
    let e : SingleMarkStepIx (Item4RootIx J)
        (Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val)) =
          Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J + 1 - k.val) := by
      have hk : k.val ≤ J := Nat.le_of_lt_succ k.isLt
      have hd : J + 1 - k.val = (J - k.val) + 1 := by omega
      rw [hd]
      change _ = SingleMarkStepIx (Item4RootIx (k.val + (J - k.val)))
        (Item4SuffixIx k.val (Item4SeedIx D.loc k.val c) (J - k.val))
      rw [Nat.add_sub_of_le hk]
    P.mark x v ⟨Fin.castAdd 1 k, c, cast e i⟩ =
      U.endpointMarkedContract (g (J + 1))
        (fun a => (D.rem (J + 1) (D.item4Propagate V u g k.val K (J - k.val) a)).normalize
          (1 + KernelChart.z H)) i := by
  intro a u g V H R U K e
  have hk : k.val ≤ J := Nat.le_of_lt_succ k.isLt
  exact item4Propagate_cast_succ D V u g k.val (J - k.val) J (J + 1 - k.val)
    (Nat.add_sub_of_le hk) (by omega) K e i

/-- The current birth summand of the successor equivalence evaluates to
the literal seed, including the current-shell covariance or ratio mark. -/
theorem Item4Pencil.mark_successorEquiv_current
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q (J + 1))
    (c : Item4BirthChannel) (i : Item4SeedIx D.loc (J + 1) c) :
    P.mark x v ((item4MarkedSuccessorEquiv D J).symm (.inr ⟨c, i⟩)) =
      (P.seed x v (J + 1) c).term i := P.mark_of_current_birth x v c i

/-- The older birth summand of the successor equivalence evaluates to
one inherited replacement, with the same ordered address and the fixed
trim of the predecessor at the retained birth label. -/
theorem Item4Pencil.mark_successorEquiv_inherited
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q (J + 1))
    (i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J)) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let H : Hist (J + 1) := fun a => u a.val
    let R := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let U := D.rootInput H (R.insert (D.oldLocal H))
    let F (w : Item4MarkedIx D J) := D.item4Propagate V u g w.1.val
      (P.seed x v w.1.val w.2.1).term (J - w.1.val) w.2.2
    P.mark x v ((item4MarkedSuccessorEquiv D J).symm (.inl i)) =
      U.endpointMarkedContract (g (J + 1))
        (fun w => (D.rem (J + 1) (F w)).normalize (1 + KernelChart.z H)) i := by
  intro a u g V H R U F
  rcases i with ⟨k, c, i⟩ | (⟨d, k, c, i⟩ | ⟨j, d, l, ⟨k, c, i⟩, ch⟩)
  · exact P.mark_of_inherited_fiber x v k c (.inl i)
  · exact P.mark_of_inherited_fiber x v k c (.inr (.inl (d, i)))
  · exact P.mark_of_inherited_fiber x v k c (.inr (.inr ⟨j, d, l, i, ch⟩))

/-- In the old units of the successor shell the inherited variation enters
as the previous fixed trim, on exactly the prefix coordinates of the
induction hypothesis. Field conversion takes place at the output. -/
theorem Item4Pencil.mark_successorEquiv_inherited_oldUnit
    {D : KernelChart} {Q : JetKernelTreeNormParameters} {J : ℕ}
    (P : Item4Pencil D) (x v : Item4EndpointCoordinates D.p Q (J + 1))
    (i : SingleMarkStepIx (Item4RootIx J) (Item4MarkedIx D J)) :
    let a := x.pencil P.activity P.relativeActivity P.ratio
    let u := P.history + a.history
    let g := D.item4Pair P.history u P.covarianceDirection a.1.covariance
    let V := P.V.add (x.endpoint.smul (P.activity : ℂ))
    let H : Hist (J + 1) := fun a => u a.val
    let ζ := 1 + KernelChart.z H
    let R := (D.item4AddressedOut V u g J).map (D.rem (J + 1))
    let W := D.oldUnitRootInput H (R.insert (D.oldLocal H))
    let G := (P.basePair (J + 1)).perturb (P.covarianceDirection (J + 1)) (a.1.covariance (J + 1))
    let f := Item4EndpointCoordinates.prefixCLM (p := D.p) (Q := Q) (Nat.le_succ J)
    ζ ≠ 0 →
    P.mark x v ((item4MarkedSuccessorEquiv D J).symm (.inl i)) =
      (W.endpointMarkedContract G (fun w => D.rem (J + 1) (P.mark (f x) (f v) w)) i).normalize ζ := by
  intro a u g V H ζ R W G f hζ
  have hMark := P.mark_successorEquiv_inherited x v i
  have hF (w : Item4MarkedIx D J) :=
    P.mark_prefixCLM_eq (Nat.le_succ J) x v w
  let B (w : Item4MarkedIx D J) := D.rem (J + 1) (P.mark (f x) (f v) w)
  let U := D.rootInput H (R.insert (D.oldLocal H))
  let U' := W.map (JetKernel.normalize ζ)
  have hMark' : P.mark x v ((item4MarkedSuccessorEquiv D J).symm (.inl i)) =
      U.endpointMarkedContract (rescalePairing G ζ) (fun w => (B w).normalize ζ) i := by
    have he (w : Item4MarkedIx D J) :
        (B w).normalize ζ = (D.rem (J + 1) (D.item4Propagate V u g w.1.val
          (P.seed x v w.1.val w.2.1).term (J - w.1.val) w.2.2)).normalize ζ :=
      congrArg (fun K => (D.rem (J + 1) K).normalize ζ) (hF w)
    exact hMark.trans (congrArg (fun K => U.endpointMarkedContract (rescalePairing G ζ) K i)
      (funext he)).symm
  have hU : U = U' := D.rootInput_eq_oldUnitMap H (R.insert (D.oldLocal H)) hζ
  have hTerm := (item4_roots_fixed_congr (I := Item4PositiveInputIx J)
    (F := U.term) (G := U'.term) (tF := U.initialR) (tG := U'.initialR) hU).1
  calc
    _ = U.endpointMarkedContract (rescalePairing G ζ) (fun w => (B w).normalize ζ) i := hMark'
    _ = U'.endpointMarkedContract (rescalePairing G ζ) (fun w => (B w).normalize ζ) i := by
      exact congrArg (fun K : Item4PositiveInputIx J → JetKernel D.p =>
        (⟨Item4PositiveInputIx J, K, U.initialR⟩ : KernelRoots D.p).endpointMarkedContract
          (rescalePairing G ζ) (fun w => (B w).normalize ζ) i) hTerm
    _ = _ := W.item4_endpointMarkedContract_fieldUnits G B ζ hζ i

end TiltedIsing.Impl.RG.Packet3
