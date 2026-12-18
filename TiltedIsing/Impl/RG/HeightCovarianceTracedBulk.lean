-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawTracedStoppedTrajectory
public import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawCumulants

/-! # Bulk response data from the germ on the stopped trajectory -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge MeasureTheory Topology Transfer

private theorem traced_edgeCumulant_translate (L : StationaryErgodicLozengeLaw)
    (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
    coefficientRgEdgeCumulant L m (fun i => ((e i).1 + d, (e i).2)) =
      coefficientRgEdgeCumulant L m e := by
  have hmoment (B : Finset (Fin m)) :
      coefficientRgEdgeBlockMoment L (fun i => ((e i).1 + d, (e i).2)) B =
        coefficientRgEdgeBlockMoment L e B := by
    rw [edgeBlockMoment_eq_real, edgeBlockMoment_eq_real]
    have he : hmsosEdgeBlockEvent (fun i => ((e i).1 + d, (e i).2)) B =
        translatePlaneMatching (-d) ⁻¹' hmsosEdgeBlockEvent e B := by
      ext M
      have h (i : Fin m) : (translatePlaneMatching (-d) M).val (blackVertex (e i).1) =
          M.val (blackVertex ((e i).1 + d)) := by
        change M.val (translateHex (-(-d)) (blackVertex (e i).1)) = _
        rw [neg_neg]
        rfl
      simp [hmsosEdgeBlockEvent, h]
    simp only [he, Measure.real, L.stationary_set d _ (edgeBlockEvent_measurable e B)]
  simp only [coefficientRgEdgeCumulant, hmoment]

/-- Assemble the bulk response on the traced law from summability and
agreement of the source series with the stopped trajectory's germ. -/
noncomputable def packet8_traced_bulk_of_sourceShellSummability [LinearOrder FieldOccurrence]
    {F : Family} {P : Packet10SectorLawStoppedProducerInputs F}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAt P hb hx)
    {shells : SourceRGNormalizedShells} {H : JetKernelPrescribedHistory}
    {V₀ : JetKernel A.trajectory.native.shell.p}
    {bulkKernel : Finset FieldOccurrence → CoefficientRgFirstStepPlanarMultiIndex → ℂ}
    (hS : SourceShellSummabilityStatementAt A.trajectory.native shells H V₀ bulkKernel)
    (hSeriesGerm : ∀ E, A.trajectory.sourceLimit (E := E) =ᶠ[𝓝 0]
      coefficientRgProducerSourceLimit A.trajectory.native shells H V₀ bulkKernel E) :
    CoefficientRgBulkSourceResponseData
      ((P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property) := by
  let L := (P.pressureChart β A.stopped hb x y hx).data.law A.point.val A.point.property
  have hcum (m : ℕ) (hm : 1 ≤ m) (e : Fin m → CoefficientRgEdge) :
      (coefficientRgEdgeCumulant L m e : ℂ) =
        coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m e := by
    let E := coefficientRgEdgeTupleSupport e
    have hg := (A.logMgf E).trans (hSeriesGerm E)
    rw [hmsosCanonicalCumulant_eq_derivative_log_mgf L E hm e
      (mem_coefficientRgEdgeTupleSupport e), ((hg.iteratedFDeriv ℂ m).eq_of_nhds)]
    rfl
  have htrans (m : ℕ) (e : Fin m → CoefficientRgEdge) (d : HexCoord) :
      coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m
        (fun i => ((e i).1 + d, (e i).2)) =
      coefficientRgProducerResponse A.trajectory.native shells H V₀ bulkKernel m e := by
    by_cases hm : 1 ≤ m
    · rw [← hcum m hm (fun i => ((e i).1 + d, (e i).2)), ← hcum m hm e,
        traced_edgeCumulant_translate]
    · have hm0 : m = 0 := by omega
      subst m
      have he : (fun i : Fin 0 => ((e i).1 + d, (e i).2)) = e := Subsingleton.elim _ _
      rw [he]
  exact Classical.choose (coefficientRgBulkSourceResponseData_of_sourceShellSummability hS L hcum htrans)

end TiltedIsing.Impl.RG.Weak51
