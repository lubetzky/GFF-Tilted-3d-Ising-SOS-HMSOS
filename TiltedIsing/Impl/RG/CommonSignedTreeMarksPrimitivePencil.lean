-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksChartPencilDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelUnits

import Mathlib.Tactic

/-! # Simultaneous primitive variations of the prescribed production prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Marking directions at positive shells are supplied in old field units,
as in the short-memory bound. Convert them before entering the production
contraction, whose ordinary covariance is in the prepared field units. -/
@[expose] noncomputable def KernelChart.preparedDirection
    (D : KernelChart) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) : ℕ → JetKernelOneStepPairingData D.p
  | 0 => dg 0
  | j + 1 =>
    let H : Hist (j + 1) := fun i => h i.val
    rescalePairing (dg (j + 1)) (1 + KernelChart.z H)

/-- The prescribed action with an affine endpoint and an independent
affine covariance parameter at each shell. The fixed trim is applied at
every passage to the next shell through the production successor. -/
@[expose] noncomputable def KernelChart.primitivePencilAction
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (u : ℂ) (θ : ℕ → ℂ) :
    ℕ → JetKernel D.p
  | 0 =>
    let H : Hist 0 := fun i => h i.val
    D.covariancePencilStep H (V.add (K.smul u)) (D.preparedDirection h dg 0) (θ 0)
  | j + 1 =>
    let H : Hist (j + 1) := fun i => h i.val
    D.covariancePencilStep H (D.next H (D.primitivePencilAction V K h dg u θ j))
      (D.preparedDirection h dg (j + 1)) (θ (j + 1))

/-- The unperturbed pencil recovers the actual action at every depth. -/
theorem KernelChart.primitivePencilAction_zero
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (j : ℕ) :
    D.primitivePencilAction V K h dg 0 (fun _ => 0) j =
      D.step (j := j) (fun i => h i.val) (D.prescribed V h j) := by
  induction j with
  | zero =>
    have hV : V.add (K.smul 0) = V := by
      apply JetKernel.ext_value
      funext n a x
      exact (congrArg (V.value n a x + ·) (zero_mul _)).trans (add_zero _)
    rw [KernelChart.primitivePencilAction, D.covariancePencilStep_zero, hV]
    rfl
  | succ j ih =>
    rw [KernelChart.primitivePencilAction, D.covariancePencilStep_zero, ih]
    rfl

/-- Only the coordinates of shells visited by the prescribed action
enter the pencil. Thus it can be restricted to a finite Fréchet parameter
space at any observation depth. -/
theorem KernelChart.primitivePencilAction_congr_prefix
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (u : ℂ) {θ ψ : ℕ → ℂ} (j : ℕ)
    (hθ : ∀ k ≤ j, θ k = ψ k) :
    D.primitivePencilAction V K h dg u θ j = D.primitivePencilAction V K h dg u ψ j := by
  induction j with
  | zero => rw [KernelChart.primitivePencilAction, KernelChart.primitivePencilAction, hθ 0 le_rfl]
  | succ j ih =>
    rw [KernelChart.primitivePencilAction, KernelChart.primitivePencilAction,
      hθ (j + 1) le_rfl, ih (fun k hk => hθ k (hk.trans (Nat.le_succ j)))]

/-- Localized beta of the production action under `D.read`, using its outgoing
quartic and slope and the prescribed incoming quartic at this shell.

This is the full-slope convention. A residual physical slope parallel to
`D.unitJet` changes the full-slope divisor relative to the divisor.
For physical readouts and derivatives, use `betaAtReferenceRatio` and
`item4_prescribed_hasFDerivAt`. -/
@[expose] noncomputable def KernelChart.primitivePencilBeta
    (D : KernelChart) (V K : JetKernel D.p) (h : ℕ → JetFlowLocalVector × ℂ)
    (dg : ℕ → JetKernelOneStepPairingData D.p) (u : ℂ) (θ : ℕ → ℂ) (j : ℕ) : ℂ :=
  (D.read (j := j) (fun i => h i.val) (D.primitivePencilAction V K h dg u θ j)).2.2

end TiltedIsing.Impl.RG.Packet3
