-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTracedOn

/-! # The stopped producer trajectory on the selected sector-law chart -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Topology Transfer

/-- Keep the selected chart point and identify its germ using the stopped
producer at that point. -/
@[expose] noncomputable def packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ)
    {β x y : ℝ} (hβ : (packet10_sectorLawSelection_tracedOn F hF P β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    Packet10SectorLawTraceAtOn P hb hx := by
  let A := packet10_sectorLawSelection_traced_provenanceOn F hF P β₀ hβ hb hx
  let chart := P.pressureChart β A.stopped hb x y hx
  let ν := chart.data.law A.point.val A.point.property
  let T := P.trajectory β A.stopped hb x y hx A.point.val A.point.property
  let R := P.nativeReadout β A.stopped hb x y hx A.point.val A.point.property
  have hshape (U : RGTorusShape) (hU : U ∈ (F.D.slice β).tori) :
      rgTorusShapeNorm U ≤ P.shape :=
    ((F.D.slice β).bounded_shape U hU).trans ((F.D.shapeConstant_bound β hb).trans P.shape_le)
  have hGerm := physicalPacketFive_logMgf_of_source_and_canonicalLimit hb
    (coefficientRgSlopeMemSlice F.range hx β) _ ν
    (chart.data.canonical_limit A.point.val A.point.property) _
    R.vacuum R.response R.radius R.error R.size P.shape R.radius_pos hshape
    R.normalizationConstant.property R.denominator
    (P.physicalT3Source β A.stopped hb x y hx A.point.val A.point.property)
  have hSource (E : Finset CoefficientRgEdge) :
      Complex.log ∘ hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0] T.val.sourceLimit (E := E) := by
    apply (hGerm E).trans
    filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E) (R.response E).radius_pos]
      with u hu
    rw [Metric.mem_ball, dist_zero_right] at hu
    simpa only [Packet8NativeTrajectoryAt.sourceLimit, coefficientRgSourceSeriesLimit,
      R.ultraviolet_eq E, R.scaleTerm_eq E] using (R.response E).series_eq u hu
  refine ⟨A.stopped, A.point, T.val, A.density, A.mixing, A.localLimit,
    ⟨T.property, ?_⟩, hSource, ?_⟩
  · intro e
    have h₂ : (Nat.factorial 2 : ℂ) = 2 := by norm_num [Nat.factorial]
    simpa only [Packet8NativeTrajectoryAt.responsePair, h₂] using
      physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T.val hSource (by decide) e
  · intro e
    have h₄ : (Nat.factorial 4 : ℂ) = 24 := by norm_num [Nat.factorial]
    simpa only [h₄] using
      physicalPacketFive_cumulant_eq_nativeReadout_of_logMgf ν T.val hSource (by decide) e

/-- The trace stores the stopped producer's trajectory at its selected point. -/
theorem packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ)
    {β x y : ℝ} (hβ : (packet10_sectorLawSelection_tracedOn F hF P β₀).threshold ≤ β)
    (hb : β ∈ (F.D.slice β).betaRange) (hx : (x, y) ∈ F.K) :
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
    A.trajectory = (P.trajectory β A.stopped hb x y hx A.point.val A.point.property).val :=
  rfl

/-- Present the sector selection using its stopped producer trace. -/
@[expose] noncomputable def packet10_sectorLawSelection_traced_stoppedTrajectoryOn
    (F : Family) (hF : Admissible F) (P : Packet10SectorLawStoppedProducerInputsOn F) (β₀ : ℝ) :
    Packet10SectorLawSelection F where
  threshold := (packet10_sectorLawSelection_tracedOn F hF P β₀).threshold
  threshold_pos := (packet10_sectorLawSelection_tracedOn F hF P β₀).threshold_pos
  select β hβ hb x y hx :=
    let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF P β₀ hβ hb hx
    ⟨(P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property,
      A.localLimit, A.mixing⟩

end TiltedIsing.Impl.RG.Weak51
