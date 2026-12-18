-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalLawAtRateScopedOn
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalFromT3
import TiltedIsing.Impl.Sector.FreeCentralSectorWindingParity

/-! # Compact-uniform canonical law from finite-source estimates -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Topology Transfer

/-- Common finite-source T3 constants and the matching zero-source floor
give the scoped canonical law. The finite singleton lower bounds supply the
interior-density field of the law; their constants may depend on the weight.
One size cutoff serves the entire slice and every cofinal sequence
(Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalPacketFive_canonicalLawAtRateScopedOn_of_source_and_orientationLower
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hK : K ⊆ F.parameterRange) (H : ℝ) (hH : F.shapeConstant ≤ H)
    (hsource : ∀ W : CoefficientRgCompactLiquidWeightSet,
      ∃ c Cr s₀ : ℝ, 0 < c ∧ 0 < Cr ∧ 0 < s₀ ∧
      ∃ r C : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < r E) ∧ (∀ E, 0 < C E) ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        let Fβ := F.slice β
        ∀ (hb : β ∈ Fβ.betaRange),
        ∃ N : Finset CoefficientRgEdge → ℕ,
        (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ Fβ.tori) ∧
          Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ K) (w : W.weights),
          let hξ' := coefficientRgMemSliceParameterRange F (hK hξ) β
          ∃ (D : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) → ℂ) (Δ : ℂ)
            (B : HmsosCanonicalAnalyticBulkResponse),
            B.C ≤ Cr ∧ s₀ ≤ B.s₀ ∧ (∀ E, r E ≤ (B.sourceFunctional E).radius) ∧
            PhysicalT3SourceAt hb hξ' w.val D Δ (fun E => (B.sourceFunctional E).limit) r C N H ∧
            (∀ (T : RGTorusShape) (hT : T ∈ Fβ.tori), N ∅ ≤ (T.scale : ℕ) →
              c * hmsosCanonicalSourceNormalization T D Δ ≤ ∑' M : RGTorusPerfectEdgeMatching T,
                interactingWitnessCanonicalWeight (Fβ.torusCoefficient β ξ T hT) w.val M) ∧
            ∃ (U : ℕ+ → RGTorusShape) (hU : ∀ k, U k ∈ Fβ.tori),
              Tendsto (fun k => ((U k).scale : ℕ)) atTop atTop ∧
              ∀ i : Fin 3, ∃ δ > (0 : ℝ), ∀ᶠ k : ℕ+ in atTop,
                δ ≤ coefficientRgCanonicalCylinderMass
                  (coefficientRgCanonicalLaw Fβ hb hξ' (U k) (hU k) w.val
                    (rgTorusPerfectEdgeMatching_nonempty (U k))) {blackVertex 0} (fun _ => i)) :
    CoefficientRgCanonicalLawAtRateScopedOn F K hK (1 / 2) := by
  intro W
  obtain ⟨c, Cr, s₀, hc, hCr, hs₀, r, C, hr, hC, β₀, hβ₀, hW⟩ := hsource W
  obtain ⟨Ngeo, hgeo⟩ := freeSectorQuotientNeighbor_injective_of_shape H
  refine ⟨Cr, s₀, hCr, hs₀, r, fun E => 4 * C E / c, hr, fun E => div_pos (mul_pos (by norm_num) (hC E)) hc,
    β₀, hβ₀, fun β hβle hb => ?_⟩
  obtain ⟨N, hN⟩ := hW β hβle hb
  refine ⟨fun E => max Ngeo (max (N ∅) (N E)), fun hcofinal ξ hξ w hw => ?_⟩
  let hξ' := coefficientRgMemSliceParameterRange F (hK hξ) β
  have hshape (T : RGTorusShape) (hT : T ∈ (F.slice β).tori) : rgTorusShapeNorm T ≤ H :=
    ((F.slice β).bounded_shape T hT).trans ((F.shapeConstant_bound β hb).trans hH)
  obtain ⟨D, Δ, B, hBr, hBs, hRad, hs, hden, U, hU, hscaleU, horient⟩ :=
    hN hcofinal ξ hξ ⟨w, hw⟩
  have hp := physicalPacketFive_canonicalPlaneLimit_of_source_and_denominator hb hξ' w
    D Δ B r C N H hr hshape hcofinal hc hden hs hgeo
  obtain ⟨ν, hmix, hν, R, hRC, hRs, _, hR⟩ :=
    physicalPacketFive_canonicalLawAt_of_planeLimit_and_orientationLower hb hξ' w B r _ _
      hr hRad hp U hU hscaleU horient
  exact ⟨ν, hmix, hν, R, hRC.trans_le hBr, hBs.trans_eq hRs.symm, hR⟩

end TiltedIsing.Impl.RG.Packet3
