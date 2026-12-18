-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalReadoutTransport
public import TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorTunedChart

/-! # The selected analytic response at the tuned winding weights -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Set Topology Transfer

/-- The weights chosen by joint tuning give the pressure-chart sequence,
and the physical T3 estimate indexes the same analytic functions by that
chart's law. The choice of weight, dispersion, vacuum and analytic
response precedes the source support. The sector normalization is the
one used by the physical all-unit-twist estimate (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem physicalPacketFive_sectorSourceInputs_of_tunedReadouts
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) :
    ∃ radius d₀ : ℝ, 0 < radius ∧ 0 < d₀ ∧
    ∀ {F : RGAdmissible (ℝ × ℝ)} {β x y : ℝ} {hb : β ∈ F.betaRange}
      {hξ : (x, y) ∈ F.parameterRange} (hx : 0 < x) (hy : 0 < y)
      (hρ : coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩ ∈ Q)
      {U : Set (ℝ × ℝ)} {NP : ℕ}
      (data : CoefficientRgCanonicalPressureTailData F hb hξ U NP)
      (hU : Metric.closedBall (coefficientRgLogLiquidCoordinates
        (coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩)))
        radius ⊆ U)
      (r C : Finset CoefficientRgEdge → ℝ) (hr : ∀ E, 0 < r E) (hC : ∀ E, 0 < C E)
      (H b c C₀ : ℝ) (hc : 0 < c) (hShape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H),
      (∀ s : CoefficientRgSelectedSectorSequence F x y,
        ∃ (w : ℕ+ → LiquidHoneycombWeights) (setup : ℕ+ → PhysicalDispersionSetup)
          (Δ : ℕ+ → ℂ) (B : ℕ+ → HmsosCanonicalAnalyticBulkResponse)
          (N : ℕ+ → Finset CoefficientRgEdge → ℕ),
          (∀ᶠ k in atTop,
            PhysicalPacketFiveTunedDispersionAt (s.density k) (w k) (setup k) d₀ ∧
            (∀ E, r E ≤ ((B k).sourceFunctional E).radius) ∧
            let D := rgDressedFourierDispersion (setup k)
            HmsosTunedBulkNormalizationAt hb hξ (w k) (N k ∅) c C₀
              (hmsosCanonicalBulkExponent D (Δ k)) ∧
            PhysicalT3SourceAt hb hξ (w k) D (Δ k)
              (fun E => ((B k).sourceFunctional E).limit) r C (N k) H) ∧
          ∀ E : Finset CoefficientRgEdge, ∀ᶠ k in atTop,
            let T := coefficientRgSelectedDiagonalTorus F (s.period k)
              (s.firstWinding k) (s.secondWinding k) (s.member k)
            let hT := coefficientRgSelectedDiagonalTorus_mem F (s.period k)
              (s.firstWinding k) (s.secondWinding k) (s.member k)
            let counts := coefficientRgDiagonalCounts (s.period k) (s.firstWinding k) (s.secondWinding k)
            max (N k ∅) (N k E) ≤ (T.scale : ℕ) ∧
            b * hmsosCanonicalSourceNormalization T (rgDressedFourierDispersion (setup k)) (Δ k) ≤
              hmsosTunedSectorPartition hb hξ hT (w k) counts) →
      PhysicalPacketFiveSectorSourceInputs data H b := by
  classical
  obtain ⟨radius, d₀, hRadius, hd₀, hNeighborhood⟩ :=
    coefficientRgTunedLogWeights_eventually_in_liquidNeighborhood Q hQ
  refine ⟨radius, d₀, hRadius, hd₀, ?_⟩
  intro F β x y hb hξ hx hy hρ U NP data hU r C hr hC H b c C₀ hc hShape hPrepare s
  let ρ₀ := coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩
  let center := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀)
  have hCenter : center ∈ U := hU (Metric.mem_closedBall_self hRadius.le)
  obtain ⟨w, setup, Δ, B, N, hCanonical, hSector⟩ := hPrepare s
  have hDistance : ∀ᶠ k in atTop, coefficientRgLiquidWeightRatioDistance (w k) (s.density k) ≤ d₀ := by
    filter_upwards [hCanonical] with k hk
    have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
      change (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi)
      simp [Real.pi_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hk.1.deviation 0 (by decide) 0 hzero)
  have hMem := (hNeighborhood ρ₀ hρ).2.2.2 (s.density_tendsto hx hy) w hDistance
  let u (k : ℕ+) : U :=
    if hm : coefficientRgLogLiquidCoordinates (w k) ∈ U then
      ⟨coefficientRgLogLiquidCoordinates (w k), hm⟩ else ⟨center, hCenter⟩
  refine ⟨u, fun E => ⟨r E, C E, hr E, hC E, ?_⟩⟩
  filter_upwards [hMem, hCanonical, hSector E] with k hm hk hs
  have hu : (u k).val = coefficientRgLogLiquidCoordinates (w k) := by
    simp only [u, dite_eq_left (hU hm)]
  have hw : data.weights (u k).val (u k).property = w k :=
    coefficientRgLogLiquidCoordinates_injective ((data.weights_coordinates _ _).trans hu)
  let D := rgDressedFourierDispersion (setup k)
  have hn : HmsosTunedBulkNormalizationAt hb hξ (data.weights (u k).val (u k).property)
      (N k ∅) c C₀ (hmsosCanonicalBulkExponent D (Δ k)) := by
    rw [hw]
    exact hk.2.2.1
  have hSource : PhysicalT3SourceAt hb hξ (data.weights (u k).val (u k).property) D (Δ k)
      (fun E => ((B k).sourceFunctional E).limit) r C (N k) H := by
    rw [hw]
    exact hk.2.2.2
  obtain ⟨R, hR⟩ := physicalPacketFive_lawResponse_of_source hb hξ _ _
    (data.canonical_limit (u k).val (u k).property) D (Δ k) (B k) r C (N k) H hr hShape hc hn hSource
  refine ⟨D, Δ k, R, r, C, N k, ?_, ?_, le_rfl, hs.1, ?_⟩
  · simpa only [hR] using hSource
  · rw [hR]
    exact le_min le_rfl (hk.2.1 E)
  · rw [hw]
    exact hs.2

end TiltedIsing.Impl.RG.Packet3
