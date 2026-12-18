-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowStoppedChartWindingReadouts
public import TiltedIsing.Impl.RG.SectorLawFromScopedProducers
public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalPreparedCompactSelection
import TiltedIsing.Impl.RG.CriticalFlowStoppedChartExactImage
import TiltedIsing.Impl.RG.CoefficientRgCentralSectorAdmissibleCofinality

import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Lozenge Packet3 Set Transfer

/-- Assemble the chart on the exact S-8 image using the compact-slope
prepared points. The three scoped interface arguments allow this proof to
compile before the corresponding modules are copied. -/
theorem packet10_sectorLawChartInputsOn_exactChart_of_compactReadouts
    {L : Type} {l : Filter L} (F : Family) (hF : Admissible F)
    {ScopedLaw : Prop} {ChartInputs : Type} (weights : ChartInputs → CoefficientRgCompactLiquidWeightSet)
    (hLaw : (∀ W : CoefficientRgCompactLiquidWeightSet, ∀ ε > (0 : ℝ),
      ∃ c C₀ Cr s₀ : ℝ, 0 < c ∧ 0 < C₀ ∧ 0 < Cr ∧ 0 < s₀ ∧
      ∃ r C : Finset CoefficientRgEdge → ℝ, (∀ E, 0 < r E) ∧ (∀ E, 0 < C E) ∧
      ∃ β₀ > (0 : ℝ), ∀ β : ℝ, β₀ ≤ β →
        let Fβ := F.D.slice β
        ∀ hb : β ∈ Fβ.betaRange,
        ∃ N : Finset CoefficientRgEdge → ℕ,
        (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ Fβ.tori) ∧
          Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
        ∀ (ξ : ℝ × ℝ) (hξ : ξ ∈ F.K) (w : W.weights),
          let hξ' := coefficientRgMemSliceParameterRange F.D (F.range hξ) β
          ∃ (D : FourierTorus → ℂ) (Δ : ℂ) (B : HmsosCanonicalAnalyticBulkResponse),
            B.C ≤ Cr ∧ s₀ ≤ B.s₀ ∧ (∀ E, r E ≤ (B.sourceFunctional E).radius) ∧
            PhysicalT3SourceAt hb hξ' w.val D Δ (fun E => (B.sourceFunctional E).limit) r C N
              (max 1 F.D.shapeConstant) ∧
            HmsosTunedBulkNormalizationAt hb hξ' w.val (N ∅) c C₀
              (hmsosCanonicalBulkExponent D Δ) ∧
            |hmsosCanonicalBulkExponent D Δ - Real.log w.val.a -
              freeSectorLogWeightPressure (coefficientRgLogLiquidCoordinates w.val)| ≤ ε) → ScopedLaw)
    (hPressure : ∀ W : CoefficientRgCompactLiquidWeightSet, ScopedLaw →
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β → ∀ (hb : β ∈ (F.D.slice β).betaRange),
      (∃ T : ℕ+ → RGTorusShape, (∀ k, T k ∈ (F.D.slice β).tori) ∧
        Tendsto (fun k => ((T k).scale : ℕ)) atTop atTop) →
      ∀ ξ (hξ : ξ ∈ F.K) (NP : ℕ) (c C : ℝ), 0 < c → 0 < C →
      ∀ p : W.weights → ℝ,
      (∀ w : W.weights, HmsosTunedBulkNormalizationAt hb (coefficientRgMemSliceParameterRange F.D (F.range hξ) β)
        w.val NP c C (p w)) →
      ∀ U : Set (ℝ × ℝ), Convex ℝ U → U ⊆ interior (coefficientRgLogLiquidCoordinates '' W.weights) →
      ∃ data : CoefficientRgCanonicalPressureTailData (F.D.slice β) hb
        (coefficientRgMemSliceParameterRange F.D (F.range hξ) β) U NP,
        (∀ u hu, data.weights u hu ∈ W.weights) ∧
        data.pressure_error_constant ≤ |Real.log c| + |Real.log C|)
    (pack : ∀ (W : CoefficientRgCompactLiquidWeightSet) (H : ℝ), F.D.shapeConstant ≤ H →
      ScopedLaw → ∀ β₀ : ℝ, 0 < β₀ →
      ∀ chart : (β : ℝ) → β₀ ≤ β → (hb : β ∈ (F.D.slice β).betaRange) →
        (ξ : F.K) → Packet10SectorPressureChartAt W hb ξ.property,
      (∀ β hβ hb ξ, ∃ b > (0 : ℝ), PhysicalPacketFiveSectorSourceInputs
        (chart β hβ hb ξ).data H b) → {C : ChartInputs // weights C = W})
    {Buv rate : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → ℝ}
    {Nseed : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → ℝ → ℕ}
    (S : ∀ (V : CoefficientRgCompactLiquidWeightSet) (ε : {v : ℝ // 0 < v}),
      PacketFiveCanonicalPreparedCompactSelection l F V (max 1 F.D.shapeConstant) ε.val
        (Buv V ε) (rate V ε) (Nseed V ε))
    (error : CoefficientRgCompactLiquidWeightSet → {v : ℝ // 0 < v} → Finset CoefficientRgEdge → ℝ)
    (hError : ∀ V ε E, 0 < error V ε E)
    (hPrepared : ∀ V ε β hβ hb, ∃ N : Finset CoefficientRgEdge → ℕ,
      (S V ε).size β hβ hb = N ∅ ∧ ∀ ξ w,
        ((S V ε).selected β hβ hb ξ w).HasWindows ∧
        ((S V ε).selected β hβ hb ξ w).HasSourceEstimate (error V ε) N)
    (hWinding : ∀ δ > (0 : ℝ), ∀ᶠ β : ℝ in atTop,
      ∀ (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K),
        ∃ b > (0 : ℝ), PacketFiveTunedWindingReadouts hb
          (coefficientRgSlopeMemSlice F.range ξ.property β) δ (max 1 F.D.shapeConstant) b) :
    ∃ C : ChartInputs, weights C = s8PreparedWeightSet_exactChart F hF ∧
      Nonempty (weights C).weights := by
  classical
  let W := s8PreparedWeightSet_exactChart F hF
  let Q := s8ExactChartDensitySet F hF
  have hQ : IsCompact Q := s8ExactChartDensitySet_compact F hF
  have hNonempty : Q.Nonempty := by
    unfold Q s8ExactChartDensitySet
    exact ⟨_, Set.mem_insert _ _⟩
  have hDensity (ξ : F.K) :
      coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 _ ξ.property) ∈ Q := by
    unfold Q s8ExactChartDensitySet
    exact Set.mem_insert_of_mem _ ⟨ξ, rfl⟩
  obtain ⟨hW, r, hr, hCover⟩ := coefficientRgFixedZeroExactImage_logCover Q hQ hNonempty W
    (s8PreparedWeightSet_exactChart_weights F hF)
  have hScoped : ScopedLaw := by
    apply hLaw
    intro V ε hε
    let e : {v : ℝ // 0 < v} := ⟨ε, hε⟩
    let P := S V e
    refine ⟨P.lower, P.upper, P.responseConstant, P.sourceScale,
      P.lower.property, P.upper.property, P.responseConstant.property, P.sourceScale.property,
      fun E => P.radius E / 2, error V e, fun E => half_pos (P.radius_pos E), hError V e,
      P.cold, P.cold.property, ?_⟩
    intro β hβ Fβ hb
    obtain ⟨N, hSize, hAt⟩ := hPrepared V e β hβ hb
    refine ⟨N, fun _ ξ hξ w => ?_⟩
    let A := P.selected β hβ hb ⟨ξ, hξ⟩ w
    obtain ⟨hWindows, hSource⟩ := hAt ⟨ξ, hξ⟩ w
    obtain ⟨hNorm, hNear⟩ := A.normalization_of_windows hWindows
    exact ⟨A.dispersion, A.vacuum, A.response, A.responseConstant.le, A.sourceScale.ge,
      fun E => (half_lt_self (P.radius_pos E)).le.trans (A.sourceRadius E).symm.le,
      A.sourceEstimate_of_le_size P.radius_pos hSource (fun _ => le_rfl),
      (fun T hT hN => hNorm T hT (hSize.trans_le hN)), hNear⟩
  obtain ⟨δ, hδ, hReadouts⟩ :=
    physicalPacketFive_sectorSourceInputs_of_tunedWindingReadouts Q hQ r hr
  obtain ⟨β₁, hβ₁, hChart⟩ := hPressure W hScoped
  let P := S W ⟨1, one_pos⟩
  obtain ⟨β₂, hβ₂⟩ := eventually_atTop.mp (hWinding δ hδ)
  let β₀ := max P.cold.val (max β₁ (max β₂
    (if hK : F.K.Nonempty then (eventually_atTop.mp
      (coefficientRgCentralSector_cofinal_of_admissible F hF hK)).choose else 0)))
  have h₁ : β₁ ≤ β₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : β₂ ≤ β₀ := (le_max_left β₂ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAtSlope (β : ℝ) (hβ : β₀ ≤ β) (hb : β ∈ (F.D.slice β).betaRange) (ξ : F.K) :
      ∃ A : Packet10SectorPressureChartAt W hb ξ.property,
        ∃ b > (0 : ℝ), PhysicalPacketFiveSectorSourceInputs A.data (max 1 F.D.shapeConstant) b := by
    have hK : F.K.Nonempty := ⟨ξ.val, ξ.property⟩
    let hCold := eventually_atTop.mp (coefficientRgCentralSector_cofinal_of_admissible F hF hK)
    have h₃ : hCold.choose ≤ β₀ := by
      dsimp only [β₀]
      rw [dite_eq_left hK]
      exact (le_max_right β₂ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hξ := hF.1.2 _ ξ.property
    let U := Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights
      (coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 hξ))) r
    have hβP : P.cold.val ≤ β := (le_max_left _ _).trans hβ
    obtain ⟨N, _, hAt⟩ := hPrepared W ⟨1, one_pos⟩ β hβP hb
    let A (w : W.weights) := P.selected β hβP hb ξ w
    let pressure (w : W.weights) := hmsosCanonicalBulkExponent (A w).dispersion (A w).vacuum
    obtain ⟨data, hWeights, _⟩ := hChart β (h₁.trans hβ) hb
      (hCold.choose_spec β (h₃.trans hβ)) ξ.val ξ.property (P.size β hβP hb)
      P.lower P.upper P.lower.property P.upper.property pressure
      (fun w => ((A w).normalization_of_windows (hAt ξ w).1).1)
      U (convex_closedBall _ _) (hCover _ (hDensity ξ))
    obtain ⟨b, hbPos, hRaw⟩ := hβ₂ β (h₂.trans hβ) hb ξ
    have hShape (T : RGTorusShape) (hT : T ∈ (F.D.slice β).tori) :
        rgTorusShapeNorm T ≤ max 1 F.D.shapeConstant :=
      ((F.D.slice β).bounded_shape T hT).trans
        ((F.D.shapeConstant_bound β hb).trans (le_max_right _ _))
    exact ⟨⟨U, P.size β hβP hb, data, isCompact_closedBall _ _, hWeights⟩, b, hbPos,
      hReadouts hξ.1 hξ.2 (hDensity ξ) data Subset.rfl hShape hRaw⟩
  let chart β hβ hb (ξ : F.K) := (hAtSlope β hβ hb ξ).choose
  obtain ⟨C, hC⟩ := pack W (max 1 F.D.shapeConstant) (le_max_right _ _) hScoped
    β₀ (hβ₁.trans_le h₁) chart (fun β hβ hb ξ => (hAtSlope β hβ hb ξ).choose_spec)
  exact ⟨C, hC, hC.symm ▸ hW.to_subtype⟩

end TiltedIsing.Impl.RG.Weak51
