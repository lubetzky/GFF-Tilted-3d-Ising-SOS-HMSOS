-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingReadouts
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorTunedChart
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorCentralInputs

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Set Topology Transfer

/-- Uniform readouts over a compact density neighbourhood give winding readouts at
the exact finite counts. The common size threshold is reached by cofinality
(the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem physicalPacketFive_tunedWindingReadouts_of_uniformDensityReadouts
    {F : RGAdmissible (ℝ × ℝ)} {β x y : ℝ} (hb : β ∈ F.betaRange)
    (hξ : (x, y) ∈ F.parameterRange) (hx : 0 < x) (hy : 0 < y)
    {Q : Set OpenDensitySimplex}
    (hQ : Q ∈ 𝓝 (coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩))
    {δ H b : ℝ} (hShape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H)
    (r C : Finset CoefficientRgEdge → ℝ) (hr : ∀ E, 0 < r E) (hC : ∀ E, 0 < C E)
    {c C₀ : ℝ} (hc : 0 < c) (N : Finset CoefficientRgEdge → ℕ)
    (hReadouts : ∀ ρ ∈ Q, ∃ (w : LiquidHoneycombWeights) (setup : PhysicalDispersionSetup)
      (Δ : ℂ) (B : HmsosCanonicalAnalyticBulkResponse),
      PhysicalPacketFiveTunedDispersionAt ρ w setup δ ∧
      (∀ E, r E ≤ (B.sourceFunctional E).radius) ∧
      let D := rgDressedFourierDispersion setup
      HmsosTunedBulkNormalizationAt hb hξ w (N ∅) c C₀ (hmsosCanonicalBulkExponent D Δ) ∧
      PhysicalT3SourceAt hb hξ w D Δ (fun E => (B.sourceFunctional E).limit) r C N H ∧
      ∀ (T : RGTorusShape) (hT : T ∈ F.tori), N ∅ ≤ (T.scale : ℕ) →
        rgTorusShapeNorm T ≤ H → ∀ counts : Fin 3 → ℕ,
        (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
        (∀ i, ρ.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
        b * hmsosCanonicalSourceNormalization T D Δ ≤ hmsosTunedSectorPartition hb hξ hT w counts) :
    PacketFiveTunedWindingReadouts hb hξ δ H b := by
  classical
  refine ⟨r, C, c, C₀, hr, hC, hc, fun s => ?_⟩
  let ρ₀ := coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩
  let density (k : ℕ+) : Q :=
    if hk : s.density k ∈ Q then ⟨s.density k, hk⟩ else ⟨ρ₀, mem_of_mem_nhds hQ⟩
  choose w setup Δ B hTuned hRadius hNorm hSource hSector using
    fun ρ : Q => hReadouts ρ.val ρ.property
  have hMem : ∀ᶠ k in atTop, s.density k ∈ Q := (s.density_tendsto hx hy).eventually hQ
  have hDensity (k : ℕ+) (hk : s.density k ∈ Q) : (density k).val = s.density k := by
    simp only [density, dite_eq_left hk]
  refine ⟨w ∘ density, setup ∘ density, Δ ∘ density, B ∘ density, fun _ => N, ?_, ?_⟩
  · filter_upwards [hMem] with k hk
    exact ⟨hDensity k hk ▸ hTuned (density k), hRadius (density k),
      hNorm (density k), hSource (density k)⟩
  · intro E
    filter_upwards [hMem, (tendsto_atTop.1 s.cofinal) (max (N ∅) (N E))] with k hk hSize
    dsimp only [Function.comp_apply]
    let T := coefficientRgSelectedDiagonalTorus F (s.period k) (s.firstWinding k)
      (s.secondWinding k) (s.member k)
    let hT := coefficientRgSelectedDiagonalTorus_mem F (s.period k) (s.firstWinding k)
      (s.secondWinding k) (s.member k)
    have hFloor : max (N ∅) (N E) ≤ (T.scale : ℕ) := by
      simpa only [T, coefficientRgSelectedDiagonalTorus_scale] using hSize
    refine ⟨hFloor, hSector (density k) T hT ((le_max_left _ _).trans hFloor)
      (hShape T hT) _ ?_ ?_⟩
    · exact coefficientRgDiagonalSector_nonempty _ _ _
        (coefficientRgSelectedDiagonalTorus_lattice F _ _ _ (s.member k))
    · rw [hDensity k hk]
      exact s.density_eq_counts k

end TiltedIsing.Impl.RG.Packet3
