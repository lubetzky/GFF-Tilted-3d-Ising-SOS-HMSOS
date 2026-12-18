-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCausalRatio
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaReality
import TiltedIsing.Impl.RG.JetKernelBetaNormalization
import Mathlib.Tactic

/-! # The stored ratios of the native torus states

On a matched native trajectory `T`, the states
`PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated` store
the quartic history `T.history.lambda` and the ratios `T.normalization.z`.
The quartic is read from the matched slow action (`IsMatched.action`) and
the forward step of the matched history (`IsMatched.forward`); the ratios
then follow from the causal reference scalar
(`PhysicalT3ReferenceHistory.ratio_eq_causal`) and `IsMatched.ratios`.
This discharges the ratio premise of
`Packet8NativeTrajectoryAt.hybridCovariance_succ_eq_shells`: on the native
states every torus shell `j` of the hybrid is the grid covariance of bulk
shell `T.shells j`.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Packet3 Weak51

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

noncomputable section

/-- The native states of the trajectory satisfy the native reference
relation. -/
theorem nativeState_referenceHistory (T : Packet8NativeTrajectoryAt hb hx w d) :
    PhysicalT3ReferenceHistory (movingNativeChart T.outer) T.compensated
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated) :=
  ⟨rfl, fun _ => rfl⟩

/-- On a matched trajectory, the quartic stored by the native state at
depth `j` is the matched quartic `λ_j`. -/
theorem nativeState_quartic_eq (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (j : ℕ) :
    ((PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1
      (Fin.last j)).1.2.2 = (T.history.lambda j : ℂ) := by
  let A := movingNativeChart T.outer
  let V := T.compensated
  let D := physicalNativeShellChart A
  cases j with
  | zero =>
    have h0 := congrArg JetLocalCoefficients.quartic hM.initial_readout
    exact h0
  | succ j =>
    let C := physicalKernelChart A false
    let u := PhysicalT2BulkHistory.state A V j
    let z := physicalT2ReferenceScalar A j (quarticPrefix u.1) (ratioPrefix u.1)
    let r := (PhysicalT2BulkHistory.raw A V j).localReadout (infraredScale D.shell (j + 1))
    have hstored : ((PhysicalT2BulkHistory.state A V (j + 1)).1 (Fin.last (j + 1))).1.2.2 =
        r.quartic / (1 + z) ^ 2 := by
      change ((C.referenceAdvance (physicalT2ReferenceScalar A) u).1 (Fin.last (j + 1))).1.2.2 = _
      simp only [KernelChart.referenceAdvance, Fin.snoc_last]
      rfl
    have hζ : PhysicalT2BulkHistory.divisor A V j = 1 + z :=
      congrArg (1 + ·) (KernelChart.referenceAdvance_ratio C (physicalT2ReferenceScalar A) u)
    have hn := JetKernel.localReadout_normalize (PhysicalT2BulkHistory.raw A V j)
      (PhysicalT2BulkHistory.divisor A V j) (infraredScale D.shell (j + 1))
    have hq : ((PhysicalT2BulkHistory.normalized A V (j + 1)).localReadout
        (infraredScale D.shell (j + 1))).quartic = (PhysicalT2BulkHistory.divisor A V j)⁻¹ ^ 2 *
          r.quartic :=
      congrArg Prod.snd (congrArg Prod.snd hn)
    have hLocal := congrArg SourceRGAction.localPart (hM.action (j + 1))
    change (PhysicalT2BulkHistory.normalized A V (j + 1)).localReadout
        (infraredScale D.shell (j + 1)) =
      (coefficientRgSampledIntegratedKernel T.native T.shells T.prescription V (j + 1)).localReadout
        (infraredScale D.shell (j + 1)) at hLocal
    let Bs := (coefficientRgSampledIntegratedKernel T.native T.shells T.prescription V
      (j + 1)).localReadout (infraredScale D.shell (j + 1))
    have hfwd : T.history.lambda (j + 1) - T.history.lambda j =
        (Bs.quartic - (T.history.lambda j : ℂ)).re := (hM.forward j).2.2
    have hreal : star Bs.quartic = Bs.quartic :=
      (coefficientRgSampledIntegratedKernel_physicalReal_of_realHistory T.native V T.history
        hM.endpoint_real hM.history_real (j + 1)).localReadout _ |>.2.2
    have hcast : (Bs.quartic.re : ℂ) = Bs.quartic := by
      have hi := congrArg Complex.im hreal
      simp only [Complex.star_def, Complex.conj_im] at hi
      apply Complex.ext
      · exact Complex.ofReal_re _
      · rw [Complex.ofReal_im]
        linarith only [hi]
    have hl : T.history.lambda (j + 1) = Bs.quartic.re := by
      rw [Complex.sub_re, Complex.ofReal_re] at hfwd
      linarith only [hfwd]
    change ((PhysicalT2BulkHistory.state A V (j + 1)).1 (Fin.last (j + 1))).1.2.2 = _
    rw [hstored, hl, hcast, ← congrArg JetLocalCoefficients.quartic hLocal, hq, hζ,
      div_eq_mul_inv, inv_pow, mul_comm]

/-- On a matched trajectory, the ratio stored by the native state at
depth `j` is `T.normalization.z j`. -/
theorem nativeState_ratio_eq (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (j : ℕ) :
    KernelChart.z (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1 =
      (T.normalization.z j : ℂ) := by
  have h : KernelChart.z
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1 =
      criticalComplexScalarHistory T.native
        (fun k => ((PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated k).1
          (Fin.last k)).1.2.2) j :=
    (nativeState_referenceHistory T).ratio_eq_causal j
  have hl : (fun k => ((PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated
      k).1 (Fin.last k)).1.2.2) = fun k => (T.history.lambda k : ℂ) :=
    funext (nativeState_quartic_eq T hM)
  obtain ⟨_, _, he⟩ := hM.ratios
  rw [h, hl]
  exact (he j).1

/-- On a matched trajectory, every native state stores the ratios
`T.normalization.z` on its whole prefix. -/
theorem nativeState_shellRatio_eq (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (j k : ℕ) (hk : k ≤ j) :
    physicalShellRatio
        (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1 k =
      (T.normalization.z k : ℂ) :=
  ((nativeState_referenceHistory T).scalar_prefix.2 j k hk).trans (nativeState_ratio_eq T hM k)

/-- On a matched trajectory, the multipliers of the native states are the
bulk shells `T.shells` at every index: the zero-source torus comparison
(read with `PhysicalT2BulkHistory.shells`) and the sourced bulk recursion
(read with `T.shells`) use the same shell. -/
theorem nativeShells_eq_shells (T : Packet8NativeTrajectoryAt hb hx w d) (hM : T.IsMatched)
    (j : ℕ) :
    PhysicalT2BulkHistory.shells (movingNativeChart T.outer) T.compensated j = T.shells j := by
  rw [T.shells_eq_criticalComplexShells
    (physicalShellRatio
      (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated j).1) j
    (nativeState_shellRatio_eq T hM j j le_rfl)
    (fun k _ hk => nativeState_shellRatio_eq T hM j k hk.le)]
  rfl

/-- On a matched trajectory and its native states, torus shell `j` of the
hybrid is the grid covariance of bulk shell `T.shells j`, at every `j`. -/
theorem nativeHybridCovariance_eq_shells (T : Packet8NativeTrajectoryAt hb hx w d)
    (hM : T.IsMatched) {S : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid S) (j : ℕ) :
    physicalT3HybridCovariance G (movingNativeChart T.outer)
        (PhysicalT2BulkHistory.state (movingNativeChart T.outer) T.compensated) j =
      finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice S)
        (G.flavorTwist (movingNativeChart T.outer)) G.grid (T.shells j) := by
  cases j with
  | zero => exact T.hybridCovariance_zero_eq_shells G _
  | succ j =>
    exact T.hybridCovariance_succ_eq_shells G _ j
      (fun k _ hk => nativeState_shellRatio_eq T hM (j + 1) k hk)

end

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

