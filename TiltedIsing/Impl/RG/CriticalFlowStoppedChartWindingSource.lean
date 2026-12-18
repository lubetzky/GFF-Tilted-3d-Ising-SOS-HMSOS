-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedSelector
public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingCompact
import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Topology Transfer

/-- The canonical all-twist bound also supplies the winding source bound at
the same weights. A cofinal two-sided normalization identifies its physical
normalizer with the tuned one, and the canonical analytic response is used
on its closed half-disc (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem PacketFiveCanonicalPreparedAt.tunedSource_of_cofinal_normalization
    {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {β : ℝ} {hb : β ∈ (F.slice β).betaRange} {ξ : F.parameterRange}
    {w : LiquidHoneycombWeights} {H εP Buv rate : ℝ} {Nseed NP : ℕ}
    {c C₀ Cr s₀ : ℝ} {R : Finset CoefficientRgEdge → ℝ}
    (A : PacketFiveCanonicalPreparedAt l hb ξ w H εP Buv rate Nseed NP c C₀ Cr s₀ R)
    (hWindows : A.HasWindows) {C : Finset CoefficientRgEdge → ℝ}
    {N N' : Finset CoefficientRgEdge → ℕ} (hSource : A.HasSourceEstimate C N)
    (hFloor : ∀ E, N E ≤ N' E)
    (hr : ∀ E, 0 < R E) (hc : 0 < c) (hC₀ : 0 < C₀)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori)
    (hScale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (setup : PhysicalDispersionSetup) (Δ : ℂ)
    {Ntuned : ℕ} {ct Ct : ℝ} (hct : 0 < ct) (hCt : 0 < Ct)
    (hTuned : HmsosTunedBulkNormalizationAt hb
      (coefficientRgMemSliceParameterRange F ξ.property β) w Ntuned ct Ct
      (hmsosCanonicalBulkExponent (rgDressedFourierDispersion setup) Δ)) :
    (∀ E, R E / 2 ≤ (A.response.sourceFunctional E).radius) ∧
    PhysicalT3SourceAt hb (coefficientRgMemSliceParameterRange F ξ.property β) w
      (rgDressedFourierDispersion setup) Δ (fun E => (A.response.sourceFunctional E).limit)
      (fun E => R E / 2) C N' H := by
  refine ⟨fun E => ?_, ?_⟩
  · rw [A.sourceRadius]
    exact (half_lt_self (hr E)).le
  exact physicalT3SourceAt_of_cofinal_normalization hb
    (coefficientRgMemSliceParameterRange F ξ.property β) w T hT hScale A.dispersion
    (rgDressedFourierDispersion setup) A.vacuum Δ (fun E => (A.response.sourceFunctional E).limit)
    (fun E => R E / 2) C N' H hc hC₀ hct hCt (A.normalization_of_windows hWindows).1 hTuned
    (A.sourceEstimate_of_le_size hr hSource hFloor)

/-- Combine the prepared canonical source estimates with the tuned zero-source
readouts over a density neighbourhood of the limiting slope. The tuned input
carries the two normalizations on one dispersion and vacuum. -/
theorem physicalPacketFive_tunedWindingReadouts_of_preparedCanonical_and_tunedNormalization
    {L : Type} {l : Filter L} {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {β x y : ℝ} (hb : β ∈ (F.slice β).betaRange) (hξ : (x, y) ∈ F.parameterRange)
    (hx : 0 < x) (hy : 0 < y) {Q : Set OpenDensitySimplex}
    (hQ : Q ∈ 𝓝 (coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩))
    {W : CoefficientRgCompactLiquidWeightSet} {H εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (S : PacketFiveCanonicalPreparedSelector l F W H εP Buv rate Nseed)
    (hβ : S.cold.val ≤ β) (sites : ℕ ≃ HexCoord)
    (hShape : ∀ T ∈ (F.slice β).tori, rgTorusShapeNorm T ≤ H)
    (T : ℕ+ → RGTorusShape) (hT : ∀ k, T k ∈ (F.slice β).tori)
    (hScale : Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop)
    (C : Finset CoefficientRgEdge → ℝ) (hC : ∀ E, 0 < C E)
    (N : Finset CoefficientRgEdge → ℕ)
    (hWindows : ∀ w, (S.selected β hβ hb ⟨(x, y), hξ⟩ w sites).HasWindows)
    (hSource : ∀ w, (S.selected β hβ hb ⟨(x, y), hξ⟩ w sites).HasSourceEstimate C N)
    {δ b c C₀ : ℝ} (hc : 0 < c) (hC₀ : 0 < C₀) (Ntuned : ℕ)
    (hTuned : ∀ ρ ∈ Q, ∃ (w : W.weights) (setup : PhysicalDispersionSetup) (Δ : ℂ),
      PhysicalPacketFiveTunedDispersionAt ρ w.val setup δ ∧
      let D := rgDressedFourierDispersion setup
      let hξβ := coefficientRgMemSliceParameterRange F hξ β
      HmsosTunedBulkNormalizationAt hb hξβ w.val Ntuned c C₀ (hmsosCanonicalBulkExponent D Δ) ∧
      ∀ (U : RGTorusShape) (hU : U ∈ (F.slice β).tori), Ntuned ≤ (U.scale : ℕ) →
        rgTorusShapeNorm U ≤ H → ∀ counts : Fin 3 → ℕ,
        (∃ M : RGTorusPerfectEdgeMatching U, rgTorusPerfectMatchingOrientationCounts M = counts) →
        (∀ i, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume U) →
        b * hmsosCanonicalSourceNormalization U D Δ ≤ hmsosTunedSectorPartition hb hξβ hU w.val counts) :
    PacketFiveTunedWindingReadouts hb (coefficientRgMemSliceParameterRange F hξ β) δ H b := by
  let N' (E : Finset CoefficientRgEdge) := max Ntuned (N E)
  refine physicalPacketFive_tunedWindingReadouts_of_uniformDensityReadouts hb
    (coefficientRgMemSliceParameterRange F hξ β) hx hy hQ hShape
    (fun E => S.radius E / 2) C (fun E => half_pos (S.radius_pos E)) hC (C₀ := C₀) hc N' ?_
  intro ρ hρ
  obtain ⟨w, setup, Δ, hGeometry, hNorm, hSector⟩ := hTuned ρ hρ
  let A := S.selected β hβ hb ⟨(x, y), hξ⟩ w sites
  obtain ⟨hRad, hAt⟩ := A.tunedSource_of_cofinal_normalization (hWindows w) (hSource w)
    (fun E => le_max_right Ntuned (N E)) S.radius_pos S.lower.property S.upper.property T hT hScale setup Δ hc hC₀ hNorm
  refine ⟨w.val, setup, Δ, A.response, hGeometry, hRad,
    (fun U hU hN => hNorm U hU ((le_max_left _ _).trans hN)), hAt, ?_⟩
  · intro U hU hN
    exact hSector U hU ((le_max_left _ _).trans hN)

end TiltedIsing.Impl.RG.Packet3
