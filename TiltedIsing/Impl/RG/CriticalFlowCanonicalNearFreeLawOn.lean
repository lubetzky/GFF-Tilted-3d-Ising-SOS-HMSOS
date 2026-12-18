-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowCanonicalLawAssemblyOn
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalizationTransport
public import TiltedIsing.Impl.Sector.FreeCentralSectorPressureGradient
import TiltedIsing.Impl.RG.CriticalFlowCanonicalCofinalOrientation
import all TiltedIsing.Impl.Transfer.HmsosInteractingCentralSector
import all TiltedIsing.Impl.RG.CriticalFlowCanonicalPressureGauge

/-! # Canonical law assembly with the orientation floor derived from pressure -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Set Topology Transfer

/-- The joint source comparison and near-free canonical normalization
supply the scoped half-rate law. The orientation floor is deduced on a
compact enlargement before applying the law construction. The same
physical partition and bulk exponent enter both bounds (Theorem 5.39 [`thm:canonical-local-limit`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]). -/
theorem physicalPacketFive_canonicalLawAtRateScopedOn_of_source_and_nearFreeNormalization
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (hRange : K ⊆ F.parameterRange) (H : ℝ) (hH : F.shapeConstant ≤ H)
    (hdata : ∀ W : CoefficientRgCompactLiquidWeightSet, ∀ ε > (0 : ℝ),
      ∃ c C₀ Cr s₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < Cr ∧ 0 < s₀ ∧
      ∃ r C : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < r E) ∧ (∀ E, 0 < C E) ∧
      ∃ β₀ > (0 : ℝ), ∀ β : ℝ, β₀ ≤ β →
        let Fβ := F.slice β
        ∀ hb : β ∈ Fβ.betaRange,
        ∃ N : Finset CoefficientRgEdge → ℕ,
        (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ Fβ.tori) ∧
          Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ K) (w : W.weights),
          let hξ' := coefficientRgMemSliceParameterRange F (hRange hξ) β
          ∃ (D : FourierTorus → ℂ) (Δ : ℂ) (B : HmsosCanonicalAnalyticBulkResponse),
            B.C ≤ Cr ∧ s₀ ≤ B.s₀ ∧ (∀ E, r E ≤ (B.sourceFunctional E).radius) ∧
            PhysicalT3SourceAt hb hξ' w.val D Δ (fun E => (B.sourceFunctional E).limit) r C N H ∧
            HmsosTunedBulkNormalizationAt hb hξ' w.val (N ∅) c C₀
              (hmsosCanonicalBulkExponent D Δ) ∧
            |hmsosCanonicalBulkExponent D Δ - Real.log w.val.a -
              freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w.val)| ≤ ε) :
    CoefficientRgCanonicalLawAtRateScopedOn F K hRange (1 / 2) := by
  classical
  apply physicalPacketFive_canonicalLawAtRateScopedOn_of_source_and_orientationLower F K hRange H hH
  intro W
  let K := coefficientRgLogLiquidCoordinates '' W.weights
  have hK : IsCompact K := by
    let X := coefficientRgLiquidWeightCoordinates '' W.weights
    have ha : ContinuousOn (fun v : Fin 3 → ℝ => v 0) X := (continuous_apply 0).continuousOn
    have hpos (v : Fin 3 → ℝ) (hv : v ∈ X) : 0 < v 0 ∧ 0 < v 1 ∧ 0 < v 2 := by
      obtain ⟨w, _, rfl⟩ := hv
      exact ⟨w.a_pos, w.b_pos, w.c_pos⟩
    have h₀ (v) (hv : v ∈ X) := (hpos v hv).1.ne'
    have h₁ := ((continuous_apply 1).continuousOn.div ha h₀).log
      (fun v hv => (div_pos (hpos v hv).2.1 (hpos v hv).1).ne')
    have h₂ := ((continuous_apply 2).continuousOn.div ha h₀).log
      (fun v hv => (div_pos (hpos v hv).2.2 (hpos v hv).1).ne')
    have hC : ContinuousOn pressureCoordinates X := h₁.prodMk h₂
    change IsCompact ((fun w => pressureCoordinates (coefficientRgLiquidWeightCoordinates w)) '' W.weights)
    simpa only [X, Set.image_image] using W.coordinates_compact.image_of_continuousOn hC
  have hKliq : K ⊆ freeSectorLogWeightLiquidDomain := by
    rintro _ ⟨w, _, rfl⟩
    exact pressureCoordinates_liquid w
  obtain ⟨W', ε, d, hε, hd, hW', hfloor⟩ :=
    coefficientRgCanonicalCofinalOrientationLower_of_bulkNormalization K hK hKliq
  obtain ⟨c, C₀, Cr, s₀, hc, hC₀, hCr, hs₀, r, C, hr, hC, β₀, hβ₀, hAll⟩ := hdata W' ε hε
  refine ⟨c, Cr, s₀, hc, hCr, hs₀, r, C, hr, hC, β₀, hβ₀, ?_⟩
  intro β hβle Fβ hb
  obtain ⟨N, hN⟩ := hAll β hβle hb
  refine ⟨N, ?_⟩
  intro ht ξ hξ w
  obtain ⟨T, hT, hscale⟩ := ht
  let hξ' := coefficientRgMemSliceParameterRange F (hRange hξ) β
  have hData (v : W'.weights) := hN ⟨T, hT, hscale⟩ ξ hξ v
  choose D Δ B hBC hBs hRad hSource hNorm hNear using hData
  let p (v : W'.weights) := hmsosCanonicalBulkExponent (D v) (Δ v)
  obtain ⟨Nfloor, _, hFloor⟩ := hfloor hb hξ' (N ∅) c C₀ hc hC₀ p hNorm hNear
  have hw : coefficientRgLogLiquidCoordinates w.val ∈ K := mem_image_of_mem _ w.property
  let v : W'.weights := ⟨w.val, hW' w.val hw⟩
  refine ⟨D v, Δ v, B v, hBC v, hBs v, hRad v, hSource v, ?_,
    T, hT, hscale, fun i => ⟨d, hd, ?_⟩⟩
  · intro U hU hUSize
    rw [coefficientRgCanonicalSourceNormalization_eq_exp_volume,
      ← canonicalPartition_eq_witnessSum hb hξ' hU w.val]
    exact (hNorm v U hU hUSize).1
  · filter_upwards [hscale.eventually_ge_atTop Nfloor] with k hk
    exact hFloor (T k) (hT k) hk w.val hw i

end TiltedIsing.Impl.RG.Packet3
