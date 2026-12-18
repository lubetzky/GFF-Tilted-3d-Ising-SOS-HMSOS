-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowSelectedSource
public import TiltedIsing.Impl.Transfer.HmsosCanonicalLawBulkResponse
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector

/-! # The physical T3 comparison on the prepared analytic response -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge MeasureTheory Topology Transfer Weak51

/-- Once the T3 estimate holds, the analytic response on the prepared
member is indexed by any canonical chart law at its weight. This bridge
applies at the actual tuned weights of a winding sequence, retaining the
source functional and its Taylor coefficients as given (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem physicalPacketFive_lawResponse_of_source
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hb : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    (w : LiquidHoneycombWeights) (ν : StationaryErgodicLozengeLaw)
    (hν : CoefficientRgCanonicalInfiniteVolumeLaw F hb hξ w ν)
    (D : FourierTorus → ℂ) (Δ : ℂ) (B : HmsosCanonicalAnalyticBulkResponse)
    (r C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    (hr : ∀ E, 0 < r E) (hshape : ∀ U ∈ F.tori, rgTorusShapeNorm U ≤ H)
    {c C₀ : ℝ} (hc : 0 < c)
    (hNorm : HmsosTunedBulkNormalizationAt hb hξ w (N ∅) c C₀
      (hmsosCanonicalBulkExponent D Δ))
    (hSource : PhysicalT3SourceAt hb hξ w D Δ (fun E => (B.sourceFunctional E).limit) r C N H) :
    ∃ R : CoefficientRgBulkSourceResponseData ν, R.sourceFunctional = B.sourceFunctional := by
  have hDen (U : RGTorusShape) (hU : U ∈ F.tori) (hN : N ∅ ≤ (U.scale : ℕ)) :
      c * hmsosCanonicalSourceNormalization U D Δ ≤ ∑' M : RGTorusPerfectEdgeMatching U,
        interactingWitnessCanonicalWeight (F.torusCoefficient β ξ U hU) w M := by
    rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume,
      ← canonicalPartition_eq_witnessSum hb hξ hU w]
    exact (hNorm U hU hN).1
  have hLog := physicalPacketFive_logMgf_of_source_and_canonicalLimit hb hξ w ν hν
    D Δ B.sourceFunctional r C N H hr hshape hc hDen hSource
  let : IsProbabilityMeasure ν.measure := ν.probability
  have hGerm (E : Finset CoefficientRgEdge) : hmsosPlaneSourceMgf ν.measure E =ᶠ[𝓝 0]
      fun A => Complex.exp ((B.sourceFunctional E).limit A) := by
    have hZero : hmsosPlaneSourceMgf ν.measure E 0 = 1 := by
      have h := hmsosPlaneSourceMgf_iteratedFDeriv ν.measure E
        (m := 0) Fin.elim0 (fun i => Fin.elim0 i)
      simpa [iteratedFDeriv_zero_apply, hmsosEdgeBlockEvent] using h
    have hNonzero := (hmsosPlaneSourceMgf_analyticAt ν.measure E 0).continuousAt.eventually_ne
      (hZero ▸ one_ne_zero)
    filter_upwards [hLog E, hNonzero] with A hA hn
    exact (Complex.exp_log hn).symm.trans (congrArg Complex.exp hA)
  exact ⟨hmsosCanonicalBulkResponse_of_mgfGerm ν B hGerm, rfl⟩

/-- Construct the selected-law consumer's native source comparison
from the analytic functions and the physical all-unit-twist estimate
on the same member (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem physicalPacketFive_nativeSourceComparison_of_functionalIdentification
    {F : Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
    {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}
    (T : Packet8NativeTrajectoryAt hb hx w d) (Δ : ℂ)
    (B : HmsosCanonicalAnalyticBulkResponse)
    (r C : Finset CoefficientRgEdge → ℝ) (N : Finset CoefficientRgEdge → ℕ) (H : ℝ)
    (hr : ∀ E, 0 < r E) (hRad : ∀ E, r E < (B.sourceFunctional E).radius)
    (hUV : ∀ E, (B.sourceFunctional E).ultraviolet = T.uvSource (E := E))
    (hShell : ∀ E j, (B.sourceFunctional E).scaleTerm j = T.shellSource (E := E) j)
    {c C₀ : ℝ} (hc : 0 < c)
    (hNorm : HmsosTunedBulkNormalizationAt hb (coefficientRgSlopeMemSlice F.range hx β)
      w (N ∅) c C₀
      (hmsosCanonicalBulkExponent
        (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter)) Δ))
    (hSource : PhysicalT3SourceAt hb (coefficientRgSlopeMemSlice F.range hx β) w
      (rgDressedFourierDispersion (sourceFastSetup (T.packetOne.fast T.weight) T.parameter))
      Δ (fun E => T.sourceLimit (E := E)) r C N H) :
    Nonempty (PhysicalPacketFiveNativeSourceComparisonAt T H) := by
  refine ⟨⟨Δ, B.sourceFunctional, r, hr, C, N, ⟨c, hc⟩, hUV, hShell, ?_, ?_⟩⟩
  · intro U hU hN
    rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume,
      ← canonicalPartition_eq_witnessSum hb (coefficientRgSlopeMemSlice F.range hx β) hU w]
    exact (hNorm U hU hN).1
  · intro E U hU hshape hN A hA twist htwist hunit
    have h := (B.sourceFunctional E).series_eq A (hA.trans_lt (hRad E))
    simp only [hUV, hShell] at h
    change (B.sourceFunctional E).limit A = T.sourceLimit A at h
    simpa only [h] using hSource E U hU hshape hN A hA twist htwist hunit

end TiltedIsing.Impl.RG.Packet3
