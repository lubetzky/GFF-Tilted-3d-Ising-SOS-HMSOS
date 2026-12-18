-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
public import TiltedIsing.Impl.RG.CriticalFlowTunedDeterminants
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
import TiltedIsing.Impl.RG.CriticalFlowNativeTunedParameterRange
import TiltedIsing.Impl.RG.CoefficientRgPrescribedSectorTunedChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Set Topology Transfer
open TiltedIsing.Impl.Reference.GMT17Printed

/-- One compact neighbourhood contains the finite winding densities eventually for
each sequence. Its choice precedes temperature, slope and winding sequence. -/
theorem s8ExactChartDensitySet_compactWindingNeighbourhood (F : Family) (hF : Admissible F) :
    ∃ Q : Set OpenDensitySimplex, IsCompact Q ∧ s8ExactChartDensitySet F hF ⊆ interior Q ∧
      ∀ β (ξ : F.K) (s : CoefficientRgSelectedSectorSequence (F.D.slice β) ξ.val.1 ξ.val.2),
        ∀ᶠ k in atTop, s.density k ∈ Q := by
  have hPos : IsOpen {ρ : Fin 3 → ℝ | ∀ i, 0 < ρ i} := by
    have hOpen (i : Fin 3) : IsOpen {ρ : Fin 3 → ℝ | 0 < ρ i} :=
      isOpen_lt continuous_const (continuous_apply i)
    convert isOpen_iInter_of_finite hOpen using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_iInter]
  have hSum : IsClosed {ρ : Fin 3 → ℝ | ∑ i, ρ i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  let _ : LocallyCompactSpace OpenDensitySimplex :=
    (hPos.isLocallyClosed.inter hSum.isLocallyClosed).locallyCompactSpace
  obtain ⟨Q, hQ, hInterior⟩ := exists_compact_superset (s8ExactChartDensitySet_compact F hF)
  refine ⟨Q, hQ, hInterior, fun β ξ s => ?_⟩
  have hx := hF.1.2 ξ.val ξ.property
  have hMem : coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 hx ∈ s8ExactChartDensitySet F hF := by
    unfold s8ExactChartDensitySet
    exact Set.mem_insert_of_mem _ ⟨ξ, rfl⟩
  exact (s.density_tendsto hx.1 hx.2).eventually (mem_interior_iff_mem_nhds.mp (hInterior hMem))

/-- The native matched solve gives the prescribed zeros and the prescribed
tolerance along each winding sequence (Proposition 5.40 [`prop:fixed-zero-tuning`]; the proof of Theorem 5.44 [`thm:fixed-sector-limit`]). -/
theorem physicalPacketFive_windingTunedDispersion_of_externalInputs
    (F : Family) (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hB : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (sites : ℕ ≃ HexCoord) :
    ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (_hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K)
        (s : CoefficientRgSelectedSectorSequence (F.D.slice β) ξ.val.1 ξ.val.2),
        ∀ᶠ k in atTop, ∃ (w : LiquidHoneycombWeights) (setup : PhysicalDispersionSetup),
          PhysicalPacketFiveTunedDispersionAt (s.density k) w setup δ := by
  obtain ⟨Q, hQ, _, hQevent⟩ := s8ExactChartDensitySet_compactWindingNeighbourhood F hF
  obtain ⟨W, support, scale, bound, P, w, degree, a, Cd, cd, C₁, C, β₀,
    _, hcd, _, _, _, hTune⟩ :=
    physicalPacketFive_nativeTunedMatch_on_parameterRange_of_externalInputs F.D Q hQ hL hP hB hPrinted
  intro δ hδ
  have hlim : Tendsto (coefficientRgMovingScale Cd cd) atTop (𝓝 0) :=
    firstBulkRate_tendsto_zero Cd cd hcd
  have hSmall : ∀ᶠ β : ℝ in atTop, C₁ * coefficientRgMovingScale Cd cd β < δ :=
    (by simpa only [mul_zero] using hlim.const_mul C₁ :
      Tendsto (fun β => C₁ * coefficientRgMovingScale Cd cd β) atTop (𝓝 0)).eventually
      (gt_mem_nhds hδ)
  filter_upwards [eventually_ge_atTop β₀, hSmall] with β hβ hδβ
  intro hb ξ s
  filter_upwards [hQevent β ξ s] with k hk
  obtain ⟨y, hw, _, hChart, hZeros, hDeviation, _⟩ :=
    hTune β hβ hb ξ.val (F.range ξ.property) ⟨s.density k, hk⟩ sites
  exact ⟨_, _, ⟨⟨_, hChart⟩, hZeros, fun j hj p hp => (hDeviation j hj p hp).trans hδβ.le⟩⟩

end TiltedIsing.Impl.RG.Weak51
