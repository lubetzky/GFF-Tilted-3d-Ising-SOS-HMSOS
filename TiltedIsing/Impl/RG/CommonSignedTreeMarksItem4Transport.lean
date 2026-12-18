-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4Rebase

import Mathlib.Tactic

/-! # Ordinary address and production transport on a joint pencil -/

public section

namespace TiltedIsing.Impl.RG.Packet3

private theorem item4_pairedRootFull_eq (D : KernelChart)
    (V : JetKernel D.p) (h u : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (a : ℕ → ℂ) (J : ℕ)
    (hu : ∀ k ≤ J, 1 + (u k).2 ≠ 0) :
    let D' := D.item4Rebase h
    D.pairedRootFull V u (D.item4Pair h u dg a) J =
      D'.pairedRootFull V u (D'.primitivePencilPair u dg a) J := by
  let D' := D.item4Rebase h
  change D.pairedRootFull V u (D.item4Pair h u dg a) J =
    D'.pairedRootFull V u (D'.primitivePencilPair u dg a) J
  induction J with
  | zero => rfl
  | succ J ih =>
    let H : Hist J := fun i => u i.val
    let H' : Hist (J + 1) := fun i => u i.val
    let g := D.item4Pair h u dg a
    let g' := D'.primitivePencilPair u dg a
    change ((((D.rootInput H (D.pairedRootFull V u g J)).contract (g J)).map
      (D.rem (J + 1))).insert (D.oldLocal H')) =
      ((((D.rootInput H (D'.pairedRootFull V u g' J)).contract (g' J)).map
        (D.rem (J + 1))).insert (D.oldLocal H'))
    rw [ih (fun k hk => hu k (hk.trans (Nat.le_succ J)))]
    have hg : g' J = g J := D.item4Rebase_pencilPair h u dg a J (hu J (Nat.le_succ J))
    rw [hg]
    rfl

/-- Rebase an ordinary prefix while keeping the same endpoint, affine
history and independent covariance amplitudes at every visited shell. -/
theorem KernelChart.item4PairedRootOut_eq_rebased (D : KernelChart)
    (V : JetKernel D.p) (h u : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (a : ℕ → ℂ) (J : ℕ)
    (hu : ∀ k ≤ J, 1 + (u k).2 ≠ 0) :
    let D' := D.item4Rebase h
    D.pairedRootOut V u (D.item4Pair h u dg a) J =
      D'.pairedRootOut V u (D'.primitivePencilPair u dg a) J := by
  let D' := D.item4Rebase h
  let H : Hist J := fun i => u i.val
  let g := D.item4Pair h u dg a
  let g' := D'.primitivePencilPair u dg a
  change (D.rootInput H (D.pairedRootFull V u g J)).contract (g J) =
    (D.rootInput H (D'.pairedRootFull V u g' J)).contract (g' J)
  rw [item4_pairedRootFull_eq D V h u dg a J hu]
  have hg : g' J = g J := D.item4Rebase_pencilPair h u dg a J (hu J le_rfl)
  rw [hg]
  rfl

/-- The root-address family is the literal fixed-history family of the
rebased chart, including the order of all child slots and tags. -/
theorem KernelChart.item4Roots_eq_rebased (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J)
    (hu : ∀ k ≤ J, 1 + ((h + x.history) k).2 ≠ 0) :
    let u := h + x.history
    let D' := D.item4Rebase h
    D.item4Roots V K h dg J x =
      D'.pairedRootOut (V.add (K.smul x.1.1)) u (D'.primitivePencilPair u dg x.1.covariance) J :=
  D.item4PairedRootOut_eq_rebased (V.add (K.smul x.1.1)) h (h + x.history) dg x.1.covariance J hu

private theorem item4_pairedAction_eq (D : KernelChart)
    (V K : JetKernel D.p) (h u : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (z : ℂ) (a : ℕ → ℂ)
    (J : ℕ) (hu : ∀ k ≤ J, 1 + (u k).2 ≠ 0) :
    D.item4PairedAction (V.add (K.smul z)) u (D.item4Pair h u dg a) J =
      (D.item4Rebase h).primitivePencilAction V K u dg z a J := by
  let V' := V.add (K.smul z)
  let D' := D.item4Rebase h
  let g := D.item4Pair h u dg a
  let g' := D'.primitivePencilPair u dg a
  induction J with
  | zero =>
    let H : Hist 0 := fun i => u i.val
    apply JetKernel.ext_value
    change sourceRGRawGaussianStep (g 0) (D.input H V').value =
      sourceRGRawGaussianStep (g' 0) (D.input H V').value
    have hg : g' 0 = g 0 := D.item4Rebase_pencilPair h u dg a 0 (hu 0 le_rfl)
    rw [hg]
    rfl
  | succ J ih =>
    let H : Hist (J + 1) := fun i => u i.val
    let F (B : JetKernel D.p) := (D.input H (D.next H B)).value
    apply JetKernel.ext_value
    change sourceRGRawGaussianStep (g (J + 1)) (F (D.item4PairedAction V' u g J)) =
      sourceRGRawGaussianStep (g' (J + 1)) (F (D'.primitivePencilAction V K u dg z a J))
    rw [ih (fun k hk => hu k (hk.trans (Nat.le_succ J)))]
    have hg : g' (J + 1) = g (J + 1) :=
      D.item4Rebase_pencilPair h u dg a (J + 1) (hu (J + 1) le_rfl)
    rw [hg]
    rfl

/-- The same field-unit change also transports the untruncated production action. -/
theorem KernelChart.item4Action_eq_rebased (D : KernelChart)
    (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : Item4Coordinates J)
    (hu : ∀ k ≤ J, 1 + ((h + x.history) k).2 ≠ 0) :
    let u := h + x.history
    D.item4Action V K h dg J x =
      (D.item4Rebase h).primitivePencilAction V K u dg x.1.1 x.1.covariance J :=
  item4_pairedAction_eq D V K h (h + x.history) dg x.1.1 x.1.covariance J hu

end TiltedIsing.Impl.RG.Packet3
