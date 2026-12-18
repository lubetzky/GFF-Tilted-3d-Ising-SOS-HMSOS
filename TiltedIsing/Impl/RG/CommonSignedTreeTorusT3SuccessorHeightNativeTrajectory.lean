-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2Endpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT2BulkHistory
public import TiltedIsing.Impl.RG.CriticalFlowPhysicalContraction
public import TiltedIsing.Impl.RG.CriticalFlowSampledCausalBeta
public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
public import TiltedIsing.Impl.Reference.GMT17NativeShellProfile

/-! # The trajectory at the native height endpoint -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Packet3 Weak51 Filter
open scoped ENNReal Topology

local instance packet8NativeFieldOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

/-- The pointwise data at a temperature, slope and liquid weight.
The first integration, both charts and the critical history use the one
 choice `parameter`. The cold mass `d` is fixed by the selector. -/
structure Packet8NativeTrajectoryAt
    {F : Weak51.Family} {β x y : ℝ} (hb : β ∈ (F.D.slice β).betaRange)
    (hx : (x, y) ∈ F.K) (w : LiquidHoneycombWeights) (d : ℝ) where
  weights : CoefficientRgCompactLiquidWeightSet
  support : ℝ
  scale : {s : ℝ // 0 < s}
  parameterCap : ℝ
  packetOne : VacuumPacketOneMember weights support scale parameterCap
  weight : weights.weights
  weight_eq : weight.val = w
  sites : ℕ ≃ HexCoord
  spatialWeight : {a : ℝ // 0 < a}
  degree : ConditionalRGDegreeParameter
  parameter : DressedSourceParameter scale.val parameterCap
  marked :
    let Q := Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb (x, y)
      (coefficientRgSlopeMemSlice F.range hx β))
    let c : {u : ℝ // 0 < u} := ⟨16 / degree.val, div_pos (by norm_num) degree.property.1⟩
    firstBulkSourceMarkedNorm (movingFirstStepBulkKernel Q (packetOne.K weight)
      packetOne.packingSize (packetOne.packing weight) sites parameter) spatialWeight c 0 ≤
        ENNReal.ofReal d
  coordinates : SourceCriticalCoordinates

namespace Packet8NativeTrajectoryAt

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The canonical finite-volume splitting. -/
noncomputable def split (_T : Packet8NativeTrajectoryAt hb hx w d) :=
  Classical.choice (propFermionInputCoefficientSplitting (F.D.slice β) β hb (x, y)
    (coefficientRgSlopeMemSlice F.range hx β))

/-- The field norm weight from the degree reserve. -/
noncomputable def fieldWeight (T : Packet8NativeTrajectoryAt hb hx w d) : {u : ℝ // 0 < u} :=
  ⟨16 / T.degree.val, div_pos (by norm_num) T.degree.property.1⟩

/-- The ordered source producer before the change of low-pass. -/
noncomputable def bulk (T : Packet8NativeTrajectoryAt hb hx w d) :=
  movingFirstStepBulkKernel T.split (T.packetOne.K T.weight) T.packetOne.packingSize
    (T.packetOne.packing T.weight) T.sites T.parameter

/-- The marked norm at order zero is finite at the selected endpoint. -/
theorem marked_lt_top (T : Packet8NativeTrajectoryAt hb hx w d) :
    firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight 0 < ⊤ :=
  T.marked.trans_lt ENNReal.ofReal_lt_top

/-- The moving Kasteleyn outer chart of the selected member. -/
noncomputable def outer (T : Packet8NativeTrajectoryAt hb hx w d) : AdaptedInfraredCutoffData :=
  T.packetOne.O T.weight T.parameter

/-- The native chart `G` with the (C.3) low-pass. -/
noncomputable def native (T : Packet8NativeTrajectoryAt hb hx w d) : AdaptedInfraredCutoffData :=
  physicalNativeShellChart (movingNativeChart T.outer)

theorem native_profile (T : Packet8NativeTrajectoryAt hb hx w d) :
    T.native.shell.chi = TiltedIsing.Impl.Reference.GMT17NativeShell.unitProfile :=
  rfl

/-- The compensated interaction of the outer chart before changing the low-pass. -/
noncomputable def outerInput (T : Packet8NativeTrajectoryAt hb hx w d) : JetKernel T.outer.shell.p :=
  physicalT2OuterInput T.split T.packetOne T.weight T.parameter T.sites T.spatialWeight
    T.fieldWeight T.marked_lt_top

/-- The initial ordinary interaction in the native chart, after integrating
the fixed-scale covariance correction in the compensated outer interaction. -/
noncomputable def compensated (T : Packet8NativeTrajectoryAt hb hx w d) :
    JetKernel T.native.shell.p :=
  physicalNativeUVBulkKernel T.outer T.outerInput

/-- The ordered source endpoint after the same fixed-scale correction. -/
noncomputable def correctedSource (T : Packet8NativeTrajectoryAt hb hx w d) : SourceWord → Raw :=
  physicalT2CorrectedSource T.split T.packetOne T.weight T.parameter T.sites T.spatialWeight
    T.fieldWeight T.marked_lt_top

/-- With zero source labels the corrected endpoints agree on the original field units. -/
theorem correctedSource_nil (T : Packet8NativeTrajectoryAt hb hx w d) :
    T.correctedSource [] = T.compensated.value :=
  (physicalT2_correctedEndpoint_nil_of_markedNorm T.split T.packetOne T.weight T.parameter
    T.sites T.spatialWeight T.fieldWeight T.marked_lt_top).1

/-- The local coefficients in the output units of the initial shell. -/
noncomputable def initialReadout (T : Packet8NativeTrajectoryAt hb hx w d) : JetLocalCoefficients :=
  T.compensated.localReadout (infraredScale (criticalHalfCutoff T.native).shell 0)

/-- The critical history reconstructed from the selected matching coordinates. -/
noncomputable def history (T : Packet8NativeTrajectoryAt hb hx w d) : SourceCriticalHistory :=
  sourceCriticalHistoryOfCoordinates T.initialReadout.quartic.re T.coordinates

/-- The causal field normalization of that history on the native chart. -/
noncomputable def normalization (T : Packet8NativeTrajectoryAt hb hx w d) :=
  criticalCausalNormalization (criticalCanonicalNormalizationJet T.native T.history.lambda)

/-- The normalized physical shells used in the sampled-action comparison. -/
noncomputable def shells (T : Packet8NativeTrajectoryAt hb hx w d) : SourceRGNormalizedShells :=
  criticalCausalShells (criticalHalfCutoff T.native)
    (criticalMatchingShell (criticalHalfCutoff T.native) (adaptedInfraredCutoff T.native 0) false)
    T.normalization.z T.normalization.Z false

/-- The local coefficients in the input chart units. -/
noncomputable def prescription (T : Packet8NativeTrajectoryAt hb hx w d) : JetKernelPrescribedHistory :=
  criticalOuterHistory
    (sourceCriticalPrescribedHistory T.history (fun j => 1 + (T.normalization.z (j + 1) : ℂ)))

/-- The selected physical quartic limit from the convergent series of increments. -/
noncomputable def quarticLimit (T : Packet8NativeTrajectoryAt hb hx w d) : ℝ :=
  criticalHistoryQuarticLimit T.initialReadout.quartic.re T.coordinates.2.2

theorem quarticLimit_tendsto (T : Packet8NativeTrajectoryAt hb hx w d) :
    Tendsto T.history.lambda atTop (𝓝 T.quarticLimit) :=
  criticalHistoryQuartic_tendsto T.initialReadout.quartic.re T.coordinates.2.2

/-- The pointwise matched-history conclusions. The endpoint and
chart are computed from the trajectory, so the sampled quotient and
original untrimmed action are on the same slow domain at every depth. -/
structure IsMatched (T : Packet8NativeTrajectoryAt hb hx w d) : Prop where
  parameter_small : ∃ M : ℝ, 0 < M ∧ physicalChartParameterNorm T.parameter.val ≤ M * d
  endpoint_real : T.compensated.PhysicalReal
  history_real : SourceCriticalHistoryReal T.history
  forward : SourceCriticalForwardStep (sourceSampledCausalCriticalBeta T.native T.compensated)
    T.history
  initial_readout : T.initialReadout =
    (sourceCriticalPrescribedHistory T.history
      (fun j => 1 + (T.normalization.z (j + 1) : ℂ))).localCoefficients 0
  ratios :
    ∃ e : ℝ, 0 < e ∧ ∀ j,
      let z := criticalComplexScalarHistory T.native (fun k => (T.history.lambda k : ℂ)) j
      z = (T.normalization.z j : ℂ) ∧ ‖z‖ < e ∧ ‖z‖ < 1 / 96 ∧ 1 + z ≠ 0
  fields_pos : ∀ j, 0 < T.normalization.Z j
  action : ∀ j,
    Quotient.mk (sourceRGActionSetoid T.native j)
      (PhysicalT2BulkHistory.normalized (movingNativeChart T.outer) T.compensated j) =
    coefficientRgSampledIntegratedAction T.native T.shells T.prescription T.compensated j

end Packet8NativeTrajectoryAt

end TiltedIsing.Impl.RG

end
