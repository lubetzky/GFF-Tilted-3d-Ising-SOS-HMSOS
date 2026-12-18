-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedCompactSelection
public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingSource
import TiltedIsing.Impl.RG.CoefficientRgCentralSectorAdmissibleCofinality

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Set Topology Transfer

/-- Use the compact-slope preparation directly in the winding readouts.
The source estimate and windows come from the same prepared point at the
tuned weight, with a support-indexed floor before the weight is passed. -/
theorem physicalPacketFive_tunedWindingReadouts_of_compactPreparation_and_jointZeroSource
    {L : Type} {l : Filter L} (F : Family) (hF : Admissible F)
    (W : CoefficientRgCompactLiquidWeightSet) (Q : Set OpenDensitySimplex)
    (hQ : ∀ ξ : F.K,
      Q ∈ 𝓝 (coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 _ ξ.property)))
    {εP Buv rate : ℝ} {Nseed : ℝ → ℕ}
    (S : PacketFiveCanonicalPreparedCompactSelection l F W (max 1 F.D.shapeConstant)
      εP Buv rate Nseed)
    (C : Finset CoefficientRgEdge → ℝ) (hC : ∀ E, 0 < C E)
    (hPrepared : ∀ β hβ hb, ∃ N : Finset CoefficientRgEdge → ℕ,
      ∀ ξ w, (S.selected β hβ hb ξ w).HasWindows ∧
        (S.selected β hβ hb ξ w).HasSourceEstimate C N)
    (hTuned : ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K),
      ∃ b c C₀ : ℝ, 0 < b ∧ 0 < c ∧ 0 < C₀ ∧ ∃ Ntuned : ℕ,
      ∀ density ∈ Q, ∃ (w : W.weights) (setup : PhysicalDispersionSetup) (Δ : ℂ),
        PhysicalPacketFiveTunedDispersionAt density w.val setup δ ∧
        let D := rgDressedFourierDispersion setup
        let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
        HmsosTunedBulkNormalizationAt hb hξ w.val Ntuned c C₀ (hmsosCanonicalBulkExponent D Δ) ∧
        ∀ (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori), Ntuned ≤ (T.scale : ℕ) →
          rgTorusShapeNorm T ≤ max 1 F.D.shapeConstant → ∀ counts : Fin 3 → ℕ,
          (∃ M : RGTorusPerfectEdgeMatching T, rgTorusPerfectMatchingOrientationCounts M = counts) →
          (∀ i, density.val i = (counts i : ℝ) / coefficientRgCanonicalVolume T) →
          b * hmsosCanonicalSourceNormalization T D Δ ≤ hmsosTunedSectorPartition hb hξ hT w.val counts) :
    ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K),
        ∃ b > (0 : ℝ), PacketFiveTunedWindingReadouts hb
          (coefficientRgSlopeMemSlice F.range ξ.property β) δ (max 1 F.D.shapeConstant) b := by
  intro δ hδ
  by_cases hK : F.K.Nonempty
  · filter_upwards [coefficientRgCentralSector_cofinal_of_admissible F hF hK,
      eventually_ge_atTop S.cold.val, hTuned δ hδ] with β hCofinal hβ hTuned
    intro hb ξ
    obtain ⟨T, hT, hScale⟩ := hCofinal
    obtain ⟨N, hAt⟩ := hPrepared β hβ hb
    obtain ⟨b, c, C₀, hbPos, hc, hC₀, Ntuned, hTuned⟩ := hTuned hb ξ
    obtain ⟨hx, hy⟩ := hF.1.2 ξ.val ξ.property
    have hShape (U : RGTorusShape) (hU : U ∈ (F.D.slice β).tori) :
        rgTorusShapeNorm U ≤ max 1 F.D.shapeConstant :=
      ((F.D.slice β).bounded_shape U hU).trans ((F.D.shapeConstant_bound β hb).trans (le_max_right ..))
    let N' (E : Finset CoefficientRgEdge) := max Ntuned (N E)
    refine ⟨b, hbPos, physicalPacketFive_tunedWindingReadouts_of_uniformDensityReadouts hb
      (coefficientRgSlopeMemSlice F.range ξ.property β) hx hy (hQ ξ) hShape
      (fun E => S.radius E / 2) C (fun E => half_pos (S.radius_pos E)) hC (C₀ := C₀) hc N' ?_⟩
    intro density hDensity
    obtain ⟨w, setup, Δ, hGeometry, hNorm, hSector⟩ := hTuned density hDensity
    let A := S.selected β hβ hb ξ w
    obtain ⟨hWindows, hSource⟩ := hAt ξ w
    obtain ⟨hRadius, hSourceAt⟩ := A.tunedSource_of_cofinal_normalization hWindows hSource
      (fun E => le_max_right Ntuned (N E)) S.radius_pos S.lower.property S.upper.property T hT hScale
      setup Δ hc hC₀ hNorm
    exact ⟨w.val, setup, Δ, A.response, hGeometry, hRadius,
      fun U hU hN => hNorm U hU ((le_max_left _ _).trans hN), hSourceAt,
      fun U hU hN => hSector U hU ((le_max_left _ _).trans hN)⟩
  · exact Eventually.of_forall (fun _ _ ξ => (hK ⟨ξ.val, ξ.property⟩).elim)

end TiltedIsing.Impl.RG.Weak51
