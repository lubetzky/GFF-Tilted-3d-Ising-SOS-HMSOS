-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointRemainder

import Mathlib.Tactic

/-! # The actual marked addresses before the final fixed trim -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Apply a fixed readout or trim at each occurrence, preserving the index. -/
@[expose] def MarkedKernelFamily.map {p} (f : JetKernel p → JetKernel p)
    (K : MarkedKernelFamily p) : MarkedKernelFamily p :=
  ⟨K.Ix, f ∘ K.term⟩

private theorem MarkedKernelFamily.map_sum {p} (f : JetKernel p → JetKernel p)
    (K L : MarkedKernelFamily p) : (K.sum L).map f = (K.map f).sum (L.map f) := by
  change MarkedKernelFamily.mk (K.Ix ⊕ L.Ix) (fun i => f (Sum.elim K.term L.term i)) = _
  congr 1
  funext i
  cases i <;> rfl

private theorem MarkedKernelFamily.map_sigma {p} {I : Type} (f : JetKernel p → JetKernel p)
    (K : I → MarkedKernelFamily p) :
    (MarkedKernelFamily.sigma K).map f = MarkedKernelFamily.sigma (fun i => (K i).map f) := rfl

/-- At the observation shell take the untrimmed marked row. Every earlier
shell applies the literal fixed trim, as in the proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The occurrence label and its ordered children stay in the index. -/
@[expose] noncomputable def KernelChart.markedActionSuffix
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) : ℕ → MarkedKernelFamily D.p
  | 0 => ⟨I, K⟩
  | n + 1 =>
    let P := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (K a)) n
    let R := (D.rootOut V h (k + n)).map (D.rem (k + n + 1))
    let H : Hist (k + n + 1) := fun i => h i.val
    ⟨SingleMarkStepIx R.Ix P.1, D.sineMarkedStep H R P.2⟩

theorem KernelChart.markedActionSuffix_map_rem
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (k : ℕ) {I : Type} (K : I → JetKernel D.p) (n : ℕ) :
    (D.markedActionSuffix V h k K n).map (D.rem (k + n + 1)) =
      let F := D.sineMarkedSuffix V h k (fun a => D.rem (k + 1) (K a)) n
      ⟨F.1, F.2⟩ := by
  cases n <;> rfl

/-- The actual mark on the first-shell endpoint, propagated through the
fixed remainders at every intervening depth. -/
@[expose] noncomputable def KernelChart.endpointMarkedAction
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ) :
    MarkedKernelFamily D.p :=
  let H : Hist 0 := fun i => h i.val
  let U := D.rootInput H (D.initialRoots V)
  let O := U.endpointMarkedContract (D.pair H) (D.initialRoots K).term
  D.markedActionSuffix V h 0 O J

/-- The zero-shell unary and branching covariance marks. The two families
are preserved separately because they have different endpoint activities. -/
@[expose] noncomputable def KernelChart.firstCovarianceMarkedAction
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : JetKernelOneStepPairingData D.p) (J : ℕ) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let H : Hist 0 := fun i => h i.val
  let s := infraredScale D.shell 0
  let U := D.rootInput H (D.initialRoots V)
  let self := wickFreshSelfRoot (D.pair H) dg s 1 U.term
  let branch (a : PlainBranchMarkIndex U.Ix) :=
    wickMarkedRoot (D.pair H) dg s 1 a.1.2.1.family a.1.2.1.mask (fun i => U.term (a.1.2.2 i)) a.2
  let F := D.markedActionSuffix V h 0 self J
  let G := D.markedActionSuffix V h 0 branch J
  (F, G)

/-- The positive-shell Taylor covariance insertion on the actual
old-unit addresses, followed by the common marked suffix. -/
@[expose] noncomputable def KernelChart.taylorCovarianceMarkedAction
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) (dg : JetKernelOneStepPairingData D.p) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let k := j + 1
  let H : Hist (j + 1) := fun i => h i.val
  let s := infraredScale D.shell k
  let R := (D.rootOut V h j).map (D.rem (j + 1))
  let Q := D.taylorMarkInput H R
  let g := D.oldUnitPair H
  let ζ := 1 + KernelChart.z H
  let self := wickFreshSelfRoot g dg s ζ Q.term
  let branch (a : PlainBranchMarkIndex Q.Ix) :=
    wickMarkedRoot g dg s ζ a.1.2.1.family a.1.2.1.mask (fun i => Q.term (a.1.2.2 i)) a.2
  let F := D.markedActionSuffix V h k self n
  let G := D.markedActionSuffix V h k branch n
  (F, G)

/-- The positive-shell sine covariance insertion retains the signed
displacement structure of the branching term. -/
@[expose] noncomputable def KernelChart.sineCovarianceMarkedAction
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (j n : ℕ) (dg : JetKernelOneStepPairingData D.p) :
    MarkedKernelFamily D.p × MarkedKernelFamily D.p :=
  let k := j + 1
  let H : Hist (j + 1) := fun i => h i.val
  let s := infraredScale D.shell k
  let R := (D.rootOut V h j).map (D.rem (j + 1))
  let U := D.sineFreshSelfInput H R
  let self := wickFreshSelfRoot (D.oldUnitPair H) dg s (1 + KernelChart.z H) U.term
  let branch (a : FreshBranchMarkIndex R.Ix) :=
    D.sineFreshBranchRoot H R dg s a.1.2.1 a.1.2.2 a.2.1 a.2.2
  let F := D.markedActionSuffix V h k self n
  let G := D.markedActionSuffix V h k branch n
  (F, G)

/-- The disjoint sum of all primitive insertions in the untrimmed action at
depth `J`. Each term retains both its birth shell and its recursive address. -/
@[expose] noncomputable def KernelChart.jointMarkedAction
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ) (J : ℕ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) : MarkedKernelFamily D.p :=
  let E := D.endpointMarkedAction V K h J
  let Z := D.firstCovarianceMarkedAction V h (dg 0) J
  let F (i : Fin J) :=
    match D.loc with
    | .sine => D.sineCovarianceMarkedAction V h i.val (J - (i.val + 1)) (dg (i.val + 1))
    | .taylor => D.taylorCovarianceMarkedAction V h i.val (J - (i.val + 1)) (dg (i.val + 1))
  E.sum ((Z.1.sum Z.2).sum (MarkedKernelFamily.sigma fun i => (F i).1.sum (F i).2))

/-- The fixed remainder uses exactly the same distinguished occurrences
as the untrimmed action at every depth. -/
theorem KernelChart.jointMarkedAction_map_rem
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (J : ℕ) (dg : ℕ → JetKernelOneStepPairingData D.p) :
    (D.jointMarkedAction V K h J dg).map (D.rem (J + 1)) =
      D.jointMarkedRemainder V K h J dg := by
  let trim := D.rem (J + 1)
  have h₀ {I : Type} (U : I → JetKernel D.p) :
      (D.markedActionSuffix V h 0 U J).map trim =
        let F := D.sineMarkedSuffix V h 0 (fun a => D.rem 1 (U a)) J
        ⟨F.1, F.2⟩ := by
    simpa only [trim, Nat.zero_add] using D.markedActionSuffix_map_rem V h 0 U J
  have hpos (i : Fin J) {I : Type} (U : I → JetKernel D.p) :
      (D.markedActionSuffix V h (i.val + 1) U (J - (i.val + 1))).map trim =
        let F := D.sineMarkedSuffix V h (i.val + 1) (fun a => D.rem (i.val + 1 + 1) (U a))
          (J - (i.val + 1))
        ⟨F.1, F.2⟩ := by
    have hi : i.val + 1 + (J - (i.val + 1)) = J := by omega
    simpa only [trim, hi] using D.markedActionSuffix_map_rem V h (i.val + 1) U (J - (i.val + 1))
  change (D.jointMarkedAction V K h J dg).map trim = _
  unfold KernelChart.jointMarkedAction KernelChart.jointMarkedRemainder
  simp only [MarkedKernelFamily.map_sum, MarkedKernelFamily.map_sigma,
    KernelChart.endpointMarkedAction, KernelChart.endpointMarkedRemainder,
    KernelChart.firstCovarianceMarkedAction, KernelChart.firstCovarianceMarkedRemainder, h₀]
  congr 1
  congr 1
  apply congrArg MarkedKernelFamily.sigma
  funext i
  cases hD : D.loc
  · simp only [hD, KernelChart.taylorCovarianceMarkedAction,
      KernelChart.taylorCovarianceMarkedRemainder, hpos]
  · simp only [hD, KernelChart.sineCovarianceMarkedAction,
      KernelChart.sineCovarianceMarkedRemainder, hpos]

/-- At observation depth `J` the primitive variables are the endpoint
amplitude and the covariance amplitudes through shell `J`. -/
abbrev PrimitivePencilCoordinates (J : ℕ) := ℂ × (Fin (J + 1) → ℂ)

/-- Evaluate the marked action in one direction of the joint pencil.
A mark keeps its birth shell even when its kernel equals that of another
occurrence. Its coefficient is the directional coordinate at that shell. -/
@[expose] noncomputable def KernelChart.jointMarkedActionVariation
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (J : ℕ) (dg : ℕ → JetKernelOneStepPairingData D.p) (v : PrimitivePencilCoordinates J) :
    let U := D.jointMarkedAction V K h J dg
    U.Ix → JetKernel D.p :=
  fun i => (D.jointMarkedAction V K h J dg).term i |>.smul
    (match i with
    | .inl _ => v.1
    | .inr (.inl _) => v.2 0
    | .inr (.inr a) => v.2 a.1.succ)

end TiltedIsing.Impl.RG.Packet3
