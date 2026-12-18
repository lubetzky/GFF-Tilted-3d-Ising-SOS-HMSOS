-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorHeightNativeTrajectory
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedBetaPrefix

/-! # Initial readouts determine the supplied sampled history -/

public section

namespace TiltedIsing.Impl.RG

/-- The sampled recursion is forward causal on the full history carrier.
Agreement of the two quadratic entries and the quartic at shell zero
determines every later entry (the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem sourceSampledCausalHistory_eq_of_initialValues
    (D : AdaptedInfraredCutoffData) (V : JetKernel D.shell.p)
    {H K : SourceCriticalHistory}
    (hH : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) H)
    (hK : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta D V) K)
    (hq : H.q 0 = K.q 0) (hLambda : H.lambda 0 = K.lambda 0) :
    H = K := by
  have hp (j : ℕ) : ∀ k ≤ j, H.q k = K.q k ∧ H.lambda k = K.lambda k := by
    induction j with
    | zero =>
      intro k hk
      obtain rfl := Nat.eq_zero_of_le_zero hk
      exact ⟨hq, hLambda⟩
    | succ j ih =>
      intro k hk
      obtain rfl | hle := Nat.le_succ_iff_eq_or_le.mp hk
      · have hb := sourceSampledCausalCriticalBeta_congr_prefix D V j
          (fun i hi => (ih i hi).1) (fun i hi => (ih i hi).2)
        obtain ⟨hHmass, hHslope, hHquartic⟩ := hH j
        obtain ⟨hKmass, hKslope, hKquartic⟩ := hK j
        rw [(ih j le_rfl).1, hb] at hHmass hHslope
        rw [(ih j le_rfl).2, hb] at hHquartic
        exact ⟨Prod.ext (hHmass.trans hKmass.symm) (hHslope.trans hKslope.symm),
          sub_left_injective (hHquartic.trans hKquartic.symm)⟩
      · exact ih k hle
  have hq' := funext (fun j => (hp j j le_rfl).1)
  have hLambda' := funext (fun j => (hp j j le_rfl).2)
  cases H
  cases K
  cases hq'
  cases hLambda'
  rfl

namespace Packet8NativeTrajectoryAt

open Lozenge

/-- A sampled solution on the same corrected interaction with the same
initial readout identifies the supplied history at every depth. -/
theorem history_eq_of_forward_and_initialReadout
    {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (hT : T.IsMatched)
    (H : SourceCriticalHistory)
    (hH : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta T.native T.compensated) H)
    (hInit : T.initialReadout = (sourceCriticalPrescribedHistory H (fun _ => 1)).localCoefficients 0) :
    T.history = H := by
  have hLocal : (sourceCriticalPrescribedHistory T.history (fun _ => 1)).localCoefficients 0 =
      (sourceCriticalPrescribedHistory H (fun _ => 1)).localCoefficients 0 :=
    hT.initial_readout.symm.trans hInit
  apply sourceSampledCausalHistory_eq_of_initialValues T.native T.compensated hT.forward hH
  · refine Prod.ext (congrArg JetLocalCoefficients.nu hLocal) ?_
    funext wa
    exact congrFun (congrFun (congrArg JetLocalCoefficients.slope hLocal) wa.1) wa.2
  · exact Complex.ofReal_injective (congrArg JetLocalCoefficients.quartic hLocal)

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG
