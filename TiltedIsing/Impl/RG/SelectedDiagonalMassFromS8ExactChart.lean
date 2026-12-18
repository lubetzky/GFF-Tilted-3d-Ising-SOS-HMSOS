-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromCoverage
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedEndpointExactChart
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTotalBudget
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalJointMemberInput
import TiltedIsing.Impl.RG.BulkFirstStepRates

public section

namespace TiltedIsing.Impl.RG.Weak51

open Dimers Filter Grassmann Lozenge Transfer Packet3 Packet3.PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local instance s8ExactChartMassOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Rows₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8ReceiverTuple.rows S x)
local notation "T₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

private noncomputable def s8PrescribedDensity (F : Family) (hF : Admissible F) (ξ : F.K) :
    OpenDensitySimplex :=
  coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 ξ.val ξ.property)

private noncomputable def s8ReferenceDensity : OpenDensitySimplex :=
  ⟨fun _ => 1 / 3, fun _ => by norm_num, by norm_num [Fin.sum_univ_succ]⟩

/-- The prescribed slope densities together with the reference density. -/
noncomputable def s8ExactChartDensitySet (F : Family) (hF : Admissible F) : Set OpenDensitySimplex :=
  insert s8ReferenceDensity (Set.range (s8PrescribedDensity F hF))

/-- The density chart can be selected uniformly on the entire prescribed set. -/
theorem s8ExactChartDensitySet_compact (F : Family) (hF : Admissible F) :
    IsCompact (s8ExactChartDensitySet F hF) := by
  let _ : CompactSpace F.K := isCompact_iff_compactSpace.mp hF.1.1
  exact (isCompact_range (packet6SlopeDensityMap_continuousOnSlopesDiag F hF.1)).insert _

/-- Compact weights from the exact chart on the prescribed density set of
the admissible family, fixed before selecting the S-8 member. -/
@[expose] noncomputable def s8PreparedWeightSet_exactChart (F : Family) (hF : Admissible F) :
    CoefficientRgCompactLiquidWeightSet :=
  fixedZeroExactChartWeightSet (s8ExactChartDensitySet F hF) (s8ExactChartDensitySet_compact F hF)

/-- The prepared set consists exactly of weights of the named chart on the prescribed set. -/
theorem s8PreparedWeightSet_exactChart_weights (F : Family) (hF : Admissible F) :
    (s8PreparedWeightSet_exactChart F hF).weights =
      Set.range (fixedZeroExactChartWeight (s8ExactChartDensitySet F hF)
        (s8ExactChartDensitySet_compact F hF)) :=
  rfl

/-- Produce the joint coverage at the prescribed-density endpoint of the
selected S-8 member, with the boundary product and normalization at its
common pressure. The long-native provider also receives the selected rate caps. -/
theorem s8JointCoverage_of_sectionInputs_exactChart_guarded
    (F : Family) (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hLongNative : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo → S8SelectedLongNativeCaps S p.val →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget)
    (hNativeOmission : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : ∃ K : Set NormalizedLiquidWeight, IsCompact K ∧
      ∃ Cd cd B L c C : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ 0 ≤ L ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ Nb : ℕ,
      ∀ ξ : F.K, let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      let ρ := coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 ξ.val ξ.property)
      ∃ wn ∈ K, ∃ (setup : PhysicalDispersionSetup) (Δ : ℂ),
        let w := wn.toLiquidHoneycombWeights
        let p := hmsosTunedDressedPressure setup + Δ.re
        PhysicalPacketFiveTunedDispersionAt ρ w setup (B * coefficientRgMovingScale Cd cd β) ∧
        HmsosTunedBoundaryProductAt hb hξ w setup Nb L Cd cd Δ p ∧
        HmsosTunedBulkNormalizationAt hb hξ w Nb c C p := by
  let Q := s8ExactChartDensitySet F hF
  let W := s8PreparedWeightSet_exactChart F hF
  let density (ξ : F.K) : Q := ⟨s8PrescribedDensity F hF ξ,
    Set.mem_insert_of_mem _ ⟨ξ, rfl⟩⟩
  let r := fixedZeroExactChartRadius Q (s8ExactChartDensitySet_compact F hF)
  let ω := fixedZeroExactChartCurve Q (s8ExactChartDensitySet_compact F hF)
  obtain ⟨geometryCap, hPrepare⟩ :=
    s8TunedEndpoint_on_member_of_trialBounds_exactChart F Q (s8ExactChartDensitySet_compact F hF)
      ⟨s8ReferenceDensity, Set.mem_insert _ _⟩ density hL hP hBrouwer hPrinted
  choose matchCap degree hSolve using hPrepare
  let extension : S8SelectionTrialExtension F W :=
    { scale := fun support rate => ⟨min geometryCap.val (matchCap support rate).val,
        lt_min geometryCap.property (matchCap support rate).property⟩
      parameter := geometryCap
      degree := degree
      Result := fun S =>
        ∃ (w : Q × DressedSourceParameter S.s.val S.b → W.weights) (C B : ℝ),
          0 < C ∧ 0 < B ∧
          (∀ (ρ : Q) (y : DressedSourceParameter S.s.val S.b),
            ∃ z : Metric.closedBall (0 : ℂ) r,
            (z : ℂ) = (S.s.val : ℂ) * y.val.1 ∧ w (ρ, y) = ω (ρ, z)) ∧
          S8TunedEndpointCoverage S density w C B S.Y
      certify := fun S hs hb hDegree ha hFast hEnvelope hRow hMarked =>
        hSolve S.support S.floorRate S rfl rfl hs hb hDegree ha hFast hEnvelope hRow hMarked }
  let H : Pos := ⟨max F.D.shapeConstant 1, zero_lt_one.trans_le (le_max_right ..)⟩
  obtain ⟨S, p, _, N, principalBudget, principalRate, lo, I, c₁, cΓ, _, a, shortBudget,
    hlo, ⟨w, C, Bgeom, hC, hBgeom, _, hTuned⟩, _, hLongCaps, _, _, _, _, _, _, _, _, _, hComparison, _, hGuards,
    hStopped, hShortCaps, hShortBudget, _, _, hReceiver, hPrice, hSite⟩ :=
    s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtensionWithLongNativeCaps
      F hF W hL hP hBulk hBrouwer hPrinted extension (fun _ _ => ⟨1, one_pos⟩) H (le_max_left ..)
  obtain ⟨hPrincipal, _, hReceive⟩ := hReceiver N le_rfl
  obtain ⟨omissionRate, omissionBudget, hOmission⟩ :=
    hNativeOmission S p N lo hlo hGuards hStopped hReceive hSite
  obtain ⟨nativeBudget, hNative⟩ :=
    hLongNative S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
  let budgets : Fin 6 → ℝ≥0 := Function.update (Function.update (fun _ => 0) 1 nativeBudget)
    4 omissionBudget
  let rates : Fin 6 → Pos := Function.update (fun _ => ⟨1, zero_lt_one⟩) 4 omissionRate
  obtain ⟨rate₀, _, hShort⟩ :=
    s8Selection_shortInput_of_shortFibrePrice S hShortCaps hShortBudget le_rfl
      (Function.update rates 2 principalRate) budgets (fun _ x => uvSectionS8ShortFiniteFibreAccounting_holds (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ) hPrice
  let budgets' := Function.update budgets 0 shortBudget.toNNReal
  let rates' := Function.update rates 0 rate₀
  let B := s8ComponentBudget S (Function.update budgets' 2 principalBudget)
  let R := s8ComponentRate S (Function.update rates' 2 principalRate)
  have hRate₀ : R 0 =
      s8ComponentRate S (Function.update (Function.update rates 2 principalRate) 0 rate₀) 0 := by
    simp [R, rates', s8ComponentRate]
  have hBudget₀ : B 0 = s8ComponentBudget S budgets' 0 := by
    simp [B, s8ComponentBudget]
  have hRate₁ : R 1 = s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1 := by
    simp [R, s8ComponentRate]
  have hBudget₁ : B 1 = (nativeBudget : ℝ) := by
    simp [B, budgets', budgets, s8ComponentBudget]
  have hRate₄ : R 4 = omissionRate.val := by
    simp [R, rates', rates, s8ComponentRate]
  have hBudget₄ : B 4 = (omissionBudget : ℝ) := by
    simp [B, budgets', budgets, s8ComponentBudget]
  have hShort' : ShortInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 0) (B 0) := by
    rw [hRate₀, hBudget₀]
    exact hShort
  have hNative' : S8LongNativeInputAfterFloor S N (R 1) (B 1) := by
    rw [hRate₁, hBudget₁]
    exact hNative
  have hOmission' : S8NativeOmissionInputAfterFloor S N (R 4) (B 4) := by
    rw [hRate₄, hBudget₄]
    exact hOmission
  obtain ⟨Buv, hBudget⟩ :=
    s8Selection_exists_strictTotalBudget S (Function.update budgets' 2 principalBudget)

  have hExceptional : ExceptionalInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 3) (B 3) := by
    have hB3 : B 3 = 0 := by simp [B, s8ComponentBudget]
    rw [hB3]
    exact physicalT3_uvSectionS8_jointMemberExceptionalInput_zero
      (F := fun β => F.D.slice β) S.P (S8ReceiverTuple S N)
      (fun _ x => (s8DatumOfTuple S x).toPhysicalDatum)
      (fun _ _ => Classical.decPred _) S.κ S.ρ S.Cd S.cd (R 3)
  obtain ⟨Cdet, A, U, g, Cr, Cu, Cq, K, L, hCdet, hA, hU, hg, _, _, _, _, _, hLpos, hProduct⟩ :=
    physicalT3_nativeZeroSource_on_s8Selection_of_sectionCaps_and_matchedEndpoint
      S N lo I c₁ cΓ hComparison principalBudget principalRate hPrincipal hReceive
      budgets' rates' Buv C criticalHistoryExponent hC.le (by norm_num [criticalHistoryExponent])
      (s8PositiveEvenReadback_of_outerInputs hL hP S N)
      hShort' hNative' hExceptional hOmission' hBudget
  let cLower := (Cdet * Real.exp 1)⁻¹ * (g^2/8)
  let CUpper := 4 * (Cdet * Real.exp 1 * ((A + U)^2 + U) + 1)
  refine ⟨_, packet6NormalizedWeightSet_compactOnSlopesDiag W, S.Cd.val, S.cd.val, Bgeom, L, cLower, CUpper, S.Cd.property, S.cd.property,
    hBgeom, hLpos, by dsimp [cLower]; positivity, by dsimp [CUpper]; positivity, ?_⟩
  filter_upwards [hProduct, hTuned] with β hProduct hTuned
  intro hb
  obtain ⟨Nb, _, hProduct⟩ := hProduct hb N
  refine ⟨Nb, ?_⟩
  intro ξ
  let sites : ℕ ≃ HexCoord := (Denumerable.eqv (ℤ × ℤ)).symm
  obtain ⟨y, hw, hy, hMatched, hGeom⟩ := hTuned hb ξ sites
  let i := w (density ξ, y)
  obtain ⟨hw', hComparisonAt⟩ := hProduct ξ i y sites hy
  have hAt := hComparisonAt (show S8NativeMatchedAt hb ξ i y sites hw' C criticalHistoryExponent
    from hMatched)
  obtain ⟨_, _, hNorm, hBoundary⟩ := hAt
  let V := s8NativeKernel hb ξ i y sites hw'
  let u := PhysicalT2BulkHistory.state (movingNativeChart (S.P.O i y)) V
  let Δ := physicalT3NativeVacuumDensity (F.D.slice β) β ξ.val S.P i y V u S.ρ
    (lastMode_physicalShellGramCost S.H I lo c₁ cΓ)
  refine ⟨packet6NormalizedWeightOnSlopesDiag i.val, ⟨i.val, i.property, rfl⟩,
    sourceFastSetup (S.P.fast i) y, Δ, ?_⟩
  dsimp only
  rw [packet6NormalizedWeight_toLiquidOnSlopesDiag]
  exact ⟨hGeom, hBoundary, hNorm⟩

/-- Produce the joint coverage at the prescribed-density endpoint of the
selected S-8 member, with the boundary product and normalization at its
common pressure. -/
theorem s8JointCoverage_of_sectionInputs_exactChart
    (F : Family) (hF : Admissible F)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hLongNative : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget)
    (hNativeOmission : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : ∃ K : Set NormalizedLiquidWeight, IsCompact K ∧
      ∃ Cd cd B L c C : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ 0 ≤ L ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in atTop, ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ Nb : ℕ,
      ∀ ξ : F.K, let hξ := coefficientRgSlopeMemSlice F.range ξ.property β
      let ρ := coefficientRgOpenDensityOfSlopes ξ.val.1 ξ.val.2 (hF.1.2 ξ.val ξ.property)
      ∃ wn ∈ K, ∃ (setup : PhysicalDispersionSetup) (Δ : ℂ),
        let w := wn.toLiquidHoneycombWeights
        let p := hmsosTunedDressedPressure setup + Δ.re
        PhysicalPacketFiveTunedDispersionAt ρ w setup (B * coefficientRgMovingScale Cd cd β) ∧
        HmsosTunedBoundaryProductAt hb hξ w setup Nb L Cd cd Δ p ∧
        HmsosTunedBulkNormalizationAt hb hξ w Nb c C p :=
  s8JointCoverage_of_sectionInputs_exactChart_guarded F hF hL hP hBulk hBrouwer hPrinted
    (fun S p N lo hlo hGuards hStopped hReceive hSite _ =>
      hLongNative S p N lo hlo hGuards hStopped hReceive hSite) hNativeOmission

/-- Apply the input to the joint coverage produced at the selected weight. -/
theorem selectedDiagonalMass_of_s8SectionInputs_exactChart
    (F : Family) (hF : Admissible F)
    (hksw : KSWDraft.Theorem1Statement)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hLongNative : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget)
    (hNativeOmission : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : SelectedDiagonalMass F := by
  obtain ⟨K, hK, hCoverage⟩ :=
    s8JointCoverage_of_sectionInputs_exactChart F hF hL hP hBulk hBrouwer hPrinted hLongNative hNativeOmission
  exact selected_of_joint_coverage F hF hksw K hK hCoverage

/-- Apply the input to the joint coverage produced with the selected long-native caps. -/
theorem selectedDiagonalMass_of_s8SectionInputs_exactChart_guarded
    (F : Family) (hF : Admissible F)
    (hksw : KSWDraft.Theorem1Statement)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hLongNative : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo → S8SelectedLongNativeCaps S p.val →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget)
    (hNativeOmission : ∀ (S : S8Selection F (s8PreparedWeightSet_exactChart F hF)) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : SelectedDiagonalMass F := by
  obtain ⟨K, hK, hCoverage⟩ :=
    s8JointCoverage_of_sectionInputs_exactChart_guarded F hF hL hP hBulk hBrouwer hPrinted
      hLongNative hNativeOmission
  exact selected_of_joint_coverage F hF hksw K hK hCoverage

end TiltedIsing.Impl.RG.Weak51
