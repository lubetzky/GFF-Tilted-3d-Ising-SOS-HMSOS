-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPrimitivePencil

import Mathlib.Tactic

/-! # Production addresses with varied primitive pairings -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- The ordinary recursive addresses with each prepared covariance supplied
explicitly. The local roots and the fixed spatial trim follow the prescribed
production recursion. This is the field-unit convention of Theorem 5.17 [`thm:conditional-renormalized-trees`]. -/
@[expose] noncomputable def KernelChart.pairedRootFull
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) : ℕ → KernelRoots D.p
  | 0 => D.initialRoots V
  | j + 1 =>
    let H : Hist j := fun i => h i.val
    let U := D.rootInput H (D.pairedRootFull V h g j)
    ((U.contract (g j)).map (D.rem (j + 1))).insert
      (D.oldLocal (j := j + 1) (fun i => h i.val))

/-- The untrimmed ordinary output at the actual recursive addresses. -/
@[expose] noncomputable def KernelChart.pairedRootOut
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) : KernelRoots D.p :=
  let H : Hist j := fun i => h i.val
  (D.rootInput H (D.pairedRootFull V h g j)).contract (g j)

theorem KernelChart.pairedRootOut_succ
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) :
    let H : Hist (j + 1) := fun i => h i.val
    let R := (D.pairedRootOut V h g j).map (D.rem (j + 1))
    D.pairedRootOut V h g (j + 1) =
      (D.rootInput H (R.insert (D.oldLocal H))).contract (g (j + 1)) := rfl

/-- Turning off the affine variations recovers the original ordinary
address family, including its initial-remainder tags. -/
theorem KernelChart.pairedRootOut_eq_rootOut
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j : ℕ) :
    D.pairedRootOut V h (fun k => D.pair (j := k) (fun i => h i.val)) j = D.rootOut V h j := by
  have hfull (k : ℕ) :
      D.pairedRootFull V h (fun k => D.pair (j := k) (fun i => h i.val)) k =
        D.rootFull V h k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [KernelChart.pairedRootFull, KernelChart.rootFull, ih]
  unfold KernelChart.pairedRootOut KernelChart.rootOut
  rw [hfull]

/-- Prepared covariances of the simultaneous primitive pencil, at the
same prescribed history used at the unperturbed point. -/
@[expose] noncomputable def KernelChart.primitivePencilPair
    (D : KernelChart) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (θ : ℕ → ℂ) (j : ℕ) :
    JetKernelOneStepPairingData D.p :=
  let H : Hist j := fun i => h i.val
  (D.pair H).perturb (D.preparedDirection h dg j) (θ j)

/-- The positive-shell pencil is the perturbation in old field units,
followed by the same field rescaling as in the ordinary production shell. -/
theorem KernelChart.primitivePencilPair_succ
    (D : KernelChart) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (θ : ℕ → ℂ) (j : ℕ)
    (hζ : 1 + (h (j + 1)).2 ≠ 0) :
    let H : Hist (j + 1) := fun i => h i.val
    let ζ := 1 + KernelChart.z H
    D.primitivePencilPair h dg θ (j + 1) =
      rescalePairing ((D.oldUnitPair H).perturb (dg (j + 1)) (θ (j + 1))) ζ := by
  intro H ζ
  have hn : ζ ≠ 0 := hζ
  have hp := D.rescale_oldUnitPair H hn
  change (D.pair H).perturb (rescalePairing (dg (j + 1)) ζ) (θ (j + 1)) = _
  rw [← hp]
  have he (g d : JetKernelOneStepPairingData D.p) (z t : ℂ) :
      (rescalePairing g z).perturb (rescalePairing d z) t =
        rescalePairing (g.perturb d t) z := by
    have hv : ((rescalePairing g z).perturb (rescalePairing d z) t).value =
        (rescalePairing (g.perturb d t) z).value := by
      funext l m
      change z * g.value l m + t * (z * d.value l m) =
        z * (g.value l m + t * d.value l m)
      ring
    generalize (rescalePairing g z).perturb (rescalePairing d z) t = a at hv ⊢
    generalize rescalePairing (g.perturb d t) z = b at hv ⊢
    cases a
    cases b
    cases hv
    rfl
  exact he _ _ _ _

/-- Field conversion preserves the entire root family. Its index is the
ordinary carry, unary and ordered branching index on either side. -/
theorem KernelRoots.contract_map_rescalePairing {p} (R : KernelRoots p)
    (g : JetKernelOneStepPairingData p) (ζ : ℂ) (hζ : ζ ≠ 0) :
    (R.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ) =
      (R.contract g).map (JetKernel.normalize ζ) := by
  let I := ContractIx R.Ix
  let A := (R.map (JetKernel.normalize ζ)).contract (rescalePairing g ζ)
  let B := (R.contract g).map (JetKernel.normalize ζ)
  have ht : (fun i : I => A.term i) = fun i : I => B.term i :=
    funext (R.contract_fieldUnits g ζ hζ)
  have hi : (fun i : I => A.initialR i) = fun i : I => B.initialR i :=
    funext (R.contract_fieldUnits_initialR g ζ)
  change KernelRoots.mk I (fun i => A.term i) (fun i => A.initialR i) =
    KernelRoots.mk I (fun i => B.term i) (fun i => B.initialR i)
  exact congrArg₂ (KernelRoots.mk I) ht hi

end TiltedIsing.Impl.RG.Packet3
