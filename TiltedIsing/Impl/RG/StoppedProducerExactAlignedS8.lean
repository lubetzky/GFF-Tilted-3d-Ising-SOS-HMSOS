-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerExactCompactChart

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartTunedProvider
import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingFromCompactPreparation
import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingGeometry
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Set Transfer Topology
open TiltedIsing.Impl.Reference.GMT17Printed

local notation "windowsFilter" => SProd.sprod
  (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))

/-- Build the exact-chart producer from the aligned S-8 comparison and the
tuned winding data. Each nonempty compact weight set uses one S-8 selection
at its pressure tolerance. -/
theorem packet10_stoppedProducersOn_exactChart_of_alignedS8Readouts_and_tunedNative
    (F : Family) (hF : Admissible F) (sites : ℕ ≃ HexCoord)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBrouwer : BrouwerFixedPointInput) (hPrinted : GMT17Proposition10Input)
    (hksw : KSWDraft.Theorem1Statement)
    (hReadouts : ∀ (W : CoefficientRgCompactLiquidWeightSet) (ε : {v : ℝ // 0 < v}),
      Nonempty W.weights →
      ∃ (S : S8Selection F W) (Buv rate : ℝ) (Nseed : ℝ → ℕ) (lower upper Cr : {v : ℝ // 0 < v})
        (r stopRadius error : Finset CoefficientRgEdge → ℝ),
        max 1 F.D.shapeConstant ≤ S.H.val ∧ (∀ E, 0 < r E) ∧ (∀ E, 0 < stopRadius E) ∧
        (∀ E, 0 < error E) ∧
        PacketFiveAlignedS8MemberReadouts S ε.val Buv rate Nseed lower upper Cr r stopRadius error sites)
    (hTunedNative :
      FreeLiquidLawExistenceInput → HoneycombTorusParitySignInput →
      BrouwerFixedPointInput → GMT17Proposition10Input →
      ∀ (Q : Set OpenDensitySimplex), IsCompact Q →
      ∃ (W : CoefficientRgCompactLiquidWeightSet) (support star : ℝ) (s : {v : ℝ // 0 < v})
        (P : VacuumPacketOneMember W support s star)
        (lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B : ℝ),
        0 < Cdet ∧ 0 ≤ A ∧ 0 ≤ S ∧ 0 < g ∧ S ≤ min (g / 2) (g ^ 2 / 8) ∧
        0 ≤ L ∧ 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ (∀ᶠ β : ℝ in atTop, ∃ N₀ : ℕ,
          ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) (density : Q),
            ∃ (i : W.weights)
              (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar) (Δ : ℂ)
              (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart (P.O i z)) false) j),
              PhysicalPacketFiveTunedDispersionAt density.val i.val (sourceFastSetup (P.fast i) z)
                (B * coefficientRgMovingScale Cd cd β) ∧
              PhysicalT3NativeZeroSourceAt hb (coefficientRgSlopeMemSlice F.range ξ.property β)
                P i z Δ u (max 1 F.D.shapeConstant) lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L N₀)) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.weights = s8PreparedWeightSet_exactChart F hF ∧ Nonempty D.weights.weights := by
  classical
  have hCompact (W : CoefficientRgCompactLiquidWeightSet) (ε : {v : ℝ // 0 < v}) :
      ∃ (Buv rate : ℝ) (Nseed : ℝ → ℕ) (error : Finset CoefficientRgEdge → ℝ) (d : ℝ → ℝ),
        (∀ E, 0 < error E) ∧
        ∃ P : PacketFiveCanonicalPreparedCompactSelection windowsFilter F W
          (max 1 F.D.shapeConstant) ε.val Buv rate Nseed,
          ∀ β hβ hb, ∃ N : Finset CoefficientRgEdge → ℕ, P.size β hβ hb = N ∅ ∧
            ∀ ξ w, (P.selected β hβ hb ξ w).HasWindows ∧
              (P.selected β hβ hb ξ w).HasSourceEstimate error N ∧
              (P.selected β hβ hb ξ w).HasStoppedReadout (ξ := ξ) (d β) := by
    by_cases hW : Nonempty W.weights
    · obtain ⟨S, Buv, rate, Nseed, lower, upper, Cr, r, stopRadius, error,
        hShape, hr, hStop, hError, hRows⟩ := hReadouts W ε hW
      obtain ⟨P, hP⟩ := physicalPacketFive_compactPreparation_of_alignedS8Readouts S hShape Nseed
        lower upper Cr r stopRadius error hr hStop sites hRows
      refine ⟨Buv, rate, Nseed, error, coefficientRgMovingScale S.Cd S.cd, hError, P, ?_⟩
      intro β hβ hb
      obtain ⟨N, hN, hAt⟩ := hP β hβ hb
      exact ⟨N, hN, fun ξ w => ⟨(hAt ξ w).1, (hAt ξ w).2.1, (hAt ξ w).2.2.2⟩⟩
    · let one : {v : ℝ // 0 < v} := ⟨1, one_pos⟩
      let P : PacketFiveCanonicalPreparedCompactSelection windowsFilter F W
          (max 1 F.D.shapeConstant) ε.val 0 1 (fun _ => 0) :=
        ⟨one, one, one, one, fun _ => 1, fun _ => one_pos, one,
          fun _ _ _ => 0, fun _ _ _ _ w => (hW ⟨w⟩).elim⟩
      exact ⟨0, 1, fun _ => 0, fun _ => 1, fun _ => 0, fun _ => one_pos, P,
        fun _ _ _ => ⟨fun _ => 0, rfl, fun _ w => (hW ⟨w⟩).elim⟩⟩
  choose Buv rate Nseed error d hError P hPrepared using hCompact
  obtain ⟨Q, hQ, hInterior, _⟩ := s8ExactChartDensitySet_compactWindingNeighbourhood F hF
  have hNeighbourhood (ξ : F.K) : Q ∈ 𝓝 (coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2
      (hF.1.2 _ ξ.property)) := by
    apply mem_interior_iff_mem_nhds.mp
    apply hInterior
    unfold s8ExactChartDensitySet
    exact Set.mem_insert_of_mem _ ⟨ξ, rfl⟩
  obtain ⟨W, support, star, s, M, lo, hi, ρ, Cdet, A, S, g, Cd, cd, Cr, Cu, Cq, K, L, B,
    hCdet, hA, hS, hg, hSmall, hL, hCd, hcd, hB, hNative⟩ :=
    hTunedNative hL hP hBrouwer hPrinted Q hQ
  have hTuned := physicalPacketFive_compactTunedNormalization_of_nativeProviders F W Q hQ hksw
    M lo hi ρ Cdet A S g Cd cd Cr Cu Cq K L B hCdet hA hS hg hSmall hL hCd hcd hB hNative
  let e : {v : ℝ // 0 < v} := ⟨1, one_pos⟩
  have hWinding := physicalPacketFive_tunedWindingReadouts_of_compactPreparation_and_jointZeroSource
    F hF W Q hNeighbourhood (P W e) (error W e) (hError W e)
    (fun β hβ hb => by
      obtain ⟨N, _, hAt⟩ := hPrepared W e β hβ hb
      exact ⟨N, fun ξ w => ⟨(hAt ξ w).1, (hAt ξ w).2.1⟩⟩) hTuned
  refine packet10_stoppedProducersOn_exactChart_of_compactPreparedReadouts F hF P error hError
    ?_ (fun W => d W ⟨1, one_pos⟩) ?_ hWinding
  · intro W ε β hβ hb
    obtain ⟨N, hN, hAt⟩ := hPrepared W ε β hβ hb
    exact ⟨N, hN, fun ξ w => ⟨(hAt ξ w).1, (hAt ξ w).2.1⟩⟩
  · intro W β hβ hb ξ w
    obtain ⟨_, _, hAt⟩ := hPrepared W ⟨1, one_pos⟩ β hβ hb
    exact (hAt ξ w).2.2

#check packet10_stoppedProducersOn_exactChart_of_alignedS8Readouts_and_tunedNative
#check Packet10SectorLawStoppedProducerInputsOn.toFullRange_of_scopedLaw

end TiltedIsing.Impl.RG.Weak51
