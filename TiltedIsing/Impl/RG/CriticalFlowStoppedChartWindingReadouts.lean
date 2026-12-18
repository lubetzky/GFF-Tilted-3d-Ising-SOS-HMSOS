-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowTunedChartSource
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorTunedChart

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Set Topology Transfer

/-- Tuned winding readouts on one matched dispersion and vacuum per torus.
The source radius and cost are uniform along each winding sequence, and the
absolute sector floor uses the same normalization (the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
@[expose] def PacketFiveTunedWindingReadouts
    {F : RGAdmissible (ℝ × ℝ)} {β x y : ℝ} (hb : β ∈ F.betaRange)
    (hξ : (x, y) ∈ F.parameterRange) (δ H b : ℝ) : Prop :=
  ∃ (r C : Finset CoefficientRgEdge → ℝ) (c C₀ : ℝ),
    (∀ E, 0 < r E) ∧ (∀ E, 0 < C E) ∧ 0 < c ∧
    ∀ s : CoefficientRgSelectedSectorSequence F x y,
      ∃ (w : ℕ+ → LiquidHoneycombWeights) (setup : ℕ+ → PhysicalDispersionSetup)
        (Δ : ℕ+ → ℂ) (B : ℕ+ → HmsosCanonicalAnalyticBulkResponse)
        (N : ℕ+ → Finset CoefficientRgEdge → ℕ),
        (∀ᶠ k in atTop,
          PhysicalPacketFiveTunedDispersionAt (s.density k) (w k) (setup k) δ ∧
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
            hmsosTunedSectorPartition hb hξ hT (w k) counts

/-- Put the tuned winding readouts on a pressure chart with a prescribed
positive radius, by taking the tuning budget small enough for that radius. -/
theorem physicalPacketFive_sectorSourceInputs_of_tunedWindingReadouts
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (radius : ℝ) (hRadius : 0 < radius) :
    ∃ δ > (0 : ℝ),
      ∀ {F : RGAdmissible (ℝ × ℝ)} {β x y : ℝ} {hb : β ∈ F.betaRange}
        {hξ : (x, y) ∈ F.parameterRange} (hx : 0 < x) (hy : 0 < y)
        (_hρ : coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩ ∈ Q)
        {U : Set (ℝ × ℝ)} {NP : ℕ}
        (data : CoefficientRgCanonicalPressureTailData F hb hξ U NP)
        (_hU : Metric.closedBall (coefficientRgLogLiquidCoordinates
          (coefficientRgOrientedFreeWeights (coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩)))
          radius ⊆ U)
        {H b : ℝ} (_hShape : ∀ T ∈ F.tori, rgTorusShapeNorm T ≤ H),
        PacketFiveTunedWindingReadouts hb hξ δ H b →
        PhysicalPacketFiveSectorSourceInputs data H b := by
  classical
  obtain ⟨m, hm, hBudget⟩ := coefficientRgTunedLogWeightBudget_of_isCompact Q hQ
  let δ := min m (m * (radius / 4))
  have hδ : 0 < δ := lt_min hm (by positivity)
  have hδsmall : 2 * (δ / m) < radius := by
    have hle : δ / m ≤ radius / 4 := (div_le_iff₀ hm).mpr
      ((min_le_right m _).trans_eq (mul_comm _ _))
    linarith
  refine ⟨δ, hδ, ?_⟩
  intro F β x y hb hξ hx hy hρ U NP data hU H b hShape hReadouts s
  obtain ⟨r, C, c, C₀, hr, hC, hc, hPrepare⟩ := hReadouts
  let ρ₀ := coefficientRgOpenDensityOfSlopes x y ⟨hx, hy⟩
  let center := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ₀)
  have hCenter : center ∈ U := hU (Metric.mem_closedBall_self hRadius.le)
  obtain ⟨w, setup, Δ, B, N, hCanonical, hSector⟩ := hPrepare s
  have hDistance : ∀ᶠ k in atTop, coefficientRgLiquidWeightRatioDistance (w k) (s.density k) ≤ δ := by
    filter_upwards [hCanonical] with k hk
    have hzero : (0 : ℝ × ℝ) ∈ momentumSquare := by
      change (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi) ∧ (-Real.pi ≤ 0 ∧ 0 ≤ Real.pi)
      simp [Real.pi_nonneg]
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hk.1.deviation 0 (by decide) 0 hzero)
  have hdensity : Tendsto s.density atTop (𝓝 ρ₀) := s.density_tendsto hx hy
  have hMem : ∀ᶠ k in atTop, coefficientRgLogLiquidCoordinates (w k) ∈ U :=
    coefficientRgTunedLogWeights_eventually_mem_of_budget hδsmall
      (Metric.ball_subset_closedBall.trans hU)
      (continuous_coefficientRgFreeLogWeights.continuousAt.tendsto.comp hdensity)
      (hBudget hρ hdensity w δ (min_le_left _ _) hDistance)
  let u (k : ℕ+) : U :=
    if hm : coefficientRgLogLiquidCoordinates (w k) ∈ U then
      ⟨coefficientRgLogLiquidCoordinates (w k), hm⟩ else ⟨center, hCenter⟩
  refine ⟨u, fun E => ⟨r E, C E, hr E, hC E, ?_⟩⟩
  filter_upwards [hMem, hCanonical, hSector E] with k hm hk hs
  have hw : data.weights (u k).val (u k).property = w k :=
    coefficientRgLogLiquidCoordinates_injective
      ((data.weights_coordinates _ _).trans (by simp only [u, dite_eq_left hm]))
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
