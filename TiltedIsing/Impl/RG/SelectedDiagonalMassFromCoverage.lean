-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedDiagonalMass
public import TiltedIsing.Impl.RG.CriticalFlowSectorMass
public import TiltedIsing.Impl.RG.RouteDDiagonalMassFromNormalization
import all TiltedIsing.Impl.RG.SelectedDiagonalMass
import TiltedIsing.Impl.RG.RouteDDiagonalFreeSector
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import all TiltedIsing.Impl.Transfer.HmsosCanonicalLawTwistedAlgebra
import TiltedIsing.Impl.Transfer.HmsosTunedLastModeGrid
import TiltedIsing.Impl.Transfer.HmsosCanonicalPressureFinite

/-! # Selected diagonal mass from joint boundary and normalization coverage -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Transfer
open scoped Topology

/-- A tuned zero-source boundary product and canonical normalization at the
same weight and pressure supply the diagonal mass. -/
theorem selected_of_joint_coverage
    (F : Family) (hF : Admissible F) (hksw : KSWDraft.Theorem1Statement)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K)
    (hCoverage : ∃ Cd cd B L c C : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ 0 ≤ L ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ Nb : ℕ,
      ∀ ξ : F.K, let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      let ρ := coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 ξ.val ξ.property)
      ∃ wn ∈ K, ∃ (setup : PhysicalDispersionSetup) (Δ : ℂ),
          let w := wn.toLiquidHoneycombWeights
          let p := hmsosTunedDressedPressure setup + Δ.re
          PhysicalPacketFiveTunedDispersionAt ρ w setup (B * coefficientRgMovingScale Cd cd β) ∧
          HmsosTunedBoundaryProductAt hb hξ w setup Nb L Cd cd Δ p ∧
          HmsosTunedBulkNormalizationAt hb hξ w Nb c C p) :
    SelectedDiagonalMass F := by
  unfold SelectedDiagonalMass
  let density := fun ξ : F.K =>
    coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 ξ.val ξ.property)
  have hCompact : IsCompact (Set.range density) := by
    let _ : CompactSpace F.K := isCompact_iff_compactSpace.mp hF.1.1
    exact isCompact_range (packet6SlopeDensityMap_continuousOnSlopesDiag F hF.1)
  obtain ⟨Cd, cd, B, L, c, C, hCd, hcd, hB, hL, hc, hC, hCover⟩ :=
    hCoverage
  obtain ⟨floor, hFloor, N, hSector⟩ := physicalPacketFive_tunedSectorMass_of_boundaryProduct
    hksw (Set.range density) hCompact F.D.shapeConstant L hL hCd hcd hB
  refine ⟨K, hK, floor / C, div_pos hFloor hC, ?_⟩
  filter_upwards [hCover, hSector] with β hCover hSector
  intro hb
  obtain ⟨Nb, hCover⟩ := hCover hb
  refine ⟨max N Nb, ?_⟩
  intro n a b hn ξ hx hd D T hT hξ
  let ρ := density ⟨ξ, hx⟩
  obtain ⟨wn, hwn, setup, Δ, hTune, hBoundary, hNorm⟩ := hCover ⟨ξ, hx⟩
  let w := wn.toLiquidHoneycombWeights
  have hSize : max N Nb ≤ (T.scale : ℕ) := by
    rw [coefficientRgSelectedDiagonalTorus_scale D n a b hd]
    exact hn
  obtain ⟨hCounts, hDensity⟩ := packet6_selectedDiagonalSector_density F hF β n a b hx hd
  have hShape := (D.bounded_shape T hT).trans (F.D.shapeConstant_bound β hb)
  have hρ : ρ ∈ Set.range density := ⟨⟨ξ, hx⟩, rfl⟩
  have hLower := hSector hρ hTune Δ Nb hBoundary T hT hSize hShape _ hCounts hDensity
  unfold hmsosCanonicalSourceNormalization at hLower
  rw [hmsosCanonicalBulkExponent_eq_of_tunedDispersion setup _ Δ
      (fun k _ => rgDressedFourierDispersion_projection setup k),
    ← coefficientRgCanonicalVolume_eq_periodDet T] at hLower
  obtain ⟨M, _⟩ := hCounts
  exact ⟨wn, hwn, ⟨M⟩, canonicalSectorEventMass_of_bulkNormalization_and_sectorFloor hb hξ hT w
    ⟨M⟩ _ ((le_max_right N Nb).trans hSize) hc hC hFloor hNorm hLower⟩

end TiltedIsing.Impl.RG.Weak51
