-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilRoots
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksJointAction
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksReferenceBeta

import Mathlib.Tactic

/-! # Fixed occurrence indices on the finite-depth primitive polydisc -/

public section

namespace TiltedIsing.Impl.RG.Packet3

theorem KernelChart.pairedRootFull_ix
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) :
    (D.pairedRootFull V h g j).Ix = FullIx j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (Unit ⊕ ContractIx ((D.rootInput (j := j) (fun i => h i.val)
      (D.pairedRootFull V h g j)).Ix)) = (Unit ⊕ ContractIx (ReadyIx j (FullIx j)))
    rw [D.ready_ix, ih]

theorem KernelChart.pairedRootOut_ix
    (D : KernelChart) (V : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (g : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) :
    (D.pairedRootOut V h g j).Ix = ContractIx (ReadyIx j (FullIx j)) := by
  change ContractIx ((D.rootInput (j := j) (fun i => h i.val) (D.pairedRootFull V h g j)).Ix) = _
  rw [D.ready_ix, D.pairedRootFull_ix]

/-- Extend a finite covariance schedule by zero above the observation
depth. Only the first `J + 1` slots enter the physical pencil. -/
@[expose] def PrimitivePencilCoordinates.covariance {J : ℕ} (x : PrimitivePencilCoordinates J)
    (k : ℕ) : ℂ :=
  if hk : k < J + 1 then x.2 ⟨k, hk⟩ else 0

/-- The physical production action indexed by the finite joint parameters. -/
@[expose] noncomputable def KernelChart.finitePrimitivePencilAction
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (x : PrimitivePencilCoordinates J) :
    JetKernel D.p :=
  D.primitivePencilAction V K h dg x.1 x.covariance J

/-- The actual addressed action over a fixed index throughout the polydisc.
The cast changes only the ambient occurrence type. It uses the same
carry, unary and ordered branching indices retained by the production
recursion. -/
@[expose] noncomputable def KernelChart.finitePrimitivePencilTerm
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ)
    (x : PrimitivePencilCoordinates J) (i : ContractIx (ReadyIx J (FullIx J))) : JetKernel D.p :=
  let V' := V.add (K.smul x.1)
  let g := D.primitivePencilPair h dg x.covariance
  let O := D.pairedRootOut V' h g J
  O.term ((Equiv.cast (D.pairedRootOut_ix V' h g J)).symm i)

/-- The beta of the same finite-parameter action. A prescribed primitive
pencil keeps the reference ratio fixed, as in the split at §5.4.1 [`sec:infrared-scales`]. -/
@[expose] noncomputable def KernelChart.finitePrimitivePencilBeta
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (J : ℕ) (zRef : ℂ)
    (x : PrimitivePencilCoordinates J) : ℂ :=
  D.betaAtReferenceRatio (j := J) (fun i => h i.val) (D.finitePrimitivePencilAction V K h dg J x) zRef

end TiltedIsing.Impl.RG.Packet3
