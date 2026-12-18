-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
import TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Transfer
open scoped Topology

/-- Identify the edge cumulants on the selected stopped trajectory using
the prepared analytic response whose terms are the native UV and shells. -/
@[expose] noncomputable def packet8_traced_bulk_of_nativeResponseOn
    {F : Family} {P : Packet10SectorLawStoppedProducerInputsOn F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P hb hx) (B : HmsosCanonicalAnalyticBulkResponse)
    (hUV : ∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E))
    (hShell : ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j) :
    CoefficientRgBulkSourceResponseData
      ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property) where
  sourceFunctional := B.sourceFunctional
  source_restriction_compatible := B.source_restriction_compatible
  coefficient := B.coefficient
  cumulant_eq m hm e := by
    let E := coefficientRgSourceTupleSupport e
    have he : ∀ i, e i ∈ E := mem_coefficientRgEdgeTupleSupport e
    have hSeries : (B.sourceFunctional E).limit =ᶠ[𝓝 0] A.trajectory.sourceLimit (E := E) := by
      filter_upwards [Metric.ball_mem_nhds (0 : CoefficientRgFiniteSource E)
        (B.sourceFunctional E).radius_pos] with a ha
      rw [Metric.mem_ball, dist_zero_right] at ha
      simpa only [Packet8NativeTrajectoryAt.sourceLimit, coefficientRgSourceSeriesLimit,
        hUV E, hShell E] using (B.sourceFunctional E).series_eq a ha
    have hg := (A.logMgf E).trans hSeries.symm
    rw [hmsosCanonicalCumulant_eq_derivative_log_mgf _ E hm e he,
      B.coefficient_is_source_derivative E m hm e he, (hg.iteratedFDeriv ℂ m).eq_of_nhds]
  translation_covariant := B.translation_covariant
  C := B.C
  C_pos := B.C_pos
  s₀ := B.s₀
  s₀_pos := B.s₀_pos
  one_source_bound := B.one_source_bound
  response_decay := B.response_decay
  pair_response_decay := B.pair_response_decay
  coefficient_is_source_derivative := B.coefficient_is_source_derivative

/-- The exact atomic trace can consume an analytic response retained with the
native UV and shell identities on that trace. -/
theorem packet8AtomicNativeBulkResponseOn_of_preparedTerms
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (h : Packet8AtomicEventuallyOn P (fun A _ => ∃ B : HmsosCanonicalAnalyticBulkResponse,
      (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
      ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j)) :
    Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
      ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))) := by
  filter_upwards [h] with β₀ hAt
  intro hbase β hβ hb x y hx
  obtain ⟨B, huv, hshell⟩ := hAt hbase β hβ hb x y hx
  exact ⟨packet8_traced_bulk_of_nativeResponseOn _ B huv hshell⟩

/-- Pass the stopped producer's chartwise response to the atomic law on
the recorded trajectory, including after the reference threshold is raised. -/
theorem packet8AtomicNativeBulkResponseOn_of_chartwisePreparedTerms
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    {start : ℝ}
    (h : let Q := P.toPacket10SectorLawStoppedProducerInputsOn
      ∀ β (_ : start ≤ β) hβ hb x y hx v hv,
        let T := (Q.trajectory β hβ hb x y hx v hv).val
        ∃ B : HmsosCanonicalAnalyticBulkResponse,
          (∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E)) ∧
          ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j) :
    Packet8AtomicEventuallyOn P (fun A _ => Nonempty (CoefficientRgBulkSourceResponseData
      ((P.pressureChart _ A.stopped _ _ _ _).data.law A.point.val A.point.property))) := by
  apply packet8AtomicNativeBulkResponseOn_of_preparedTerms P
  filter_upwards [eventually_ge_atTop start] with β₀ hCold
  intro hbase β hβ hb x y hx
  let Q := P.toPacket10SectorLawStoppedProducerInputsOn
  let A := packet10_sectorLawSelection_traced_stoppedTrajectory_provenanceOn F hF Q β₀ hβ hb hx
  have hβ₀ : β₀ ≤ β := (le_max_right _ _).trans hβ
  have hEq := packet10_sectorLawSelection_traced_stoppedTrajectory_eqOn F hF Q β₀ hβ hb hx
  change ∃ B : HmsosCanonicalAnalyticBulkResponse,
    (∀ E, (B.sourceFunctional E).ultraviolet = A.trajectory.uvSource (E := E)) ∧
    ∀ E j, (B.sourceFunctional E).scaleTerm j = A.trajectory.shellSource (E := E) j
  rw [show A.trajectory = (Q.trajectory β A.stopped hb x y hx A.point.val A.point.property).val
    from hEq]
  exact h β (hCold.trans hβ₀) A.stopped hb x y hx A.point.val A.point.property

end TiltedIsing.Impl.RG.Weak51
