-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromCoverage
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTunedEndpointExactChart
public import TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
import all TiltedIsing.Impl.RG.SelectedDiagonalMassFromS8ExactChart
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionGuardedCarrierMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Data
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8StoppedPointwiseSelectionInverseWithOmissionCaps
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeUniformFamilyMass
public import TiltedIsing.External.FreeLiquidLawExistence
public import TiltedIsing.External.HoneycombTorusParitySign
public import TiltedIsing.External.WeightedBulkLocalStatistics
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTotalBudget
import all TiltedIsing.Impl.RG.WitnessMovingOnSlopesDiagTail
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalJointMemberInput
import TiltedIsing.Impl.RG.BulkFirstStepRates

public section

open Filter
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

local instance s8ExactChartMassOccurrenceOrderGuardedX109Caps : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Rows₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8ReceiverTuple.rows S x)
local notation "T₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- Produce the joint coverage at the prescribed-density endpoint of the
selected S-8 member, with the boundary product and normalization at its
common pressure. The long-native provider also receives the selected rate caps. -/
theorem s8JointCoverage_of_sectionInputs_exactChart_guardedX109Caps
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
      S8SelectedLongNativeCaps S p.val →
      S.A.val ≤ p.val / 16 →
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 →
      UVSectionLongNativeFamilyMassInputs S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : ∃ K : Set NormalizedLiquidWeight, IsCompact K ∧
      ∃ Cd cd B L c C : ℝ, 0 < Cd ∧ 0 < cd ∧ 0 < B ∧ 0 ≤ L ∧ 0 < c ∧ 0 < C ∧
      ∀ᶠ β : ℝ in Filter.atTop, ∀ hb : β ∈ (F.D.slice β).betaRange, ∃ Nb : ℕ,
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
  have hW : Nonempty W.weights := by
    change Nonempty (Set.range
      (fixedZeroExactChartWeight Q (s8ExactChartDensitySet_compact F hF)))
    exact ⟨⟨fixedZeroExactChartWeight Q (s8ExactChartDensitySet_compact F hF)
      (⟨⟨s8ReferenceDensity, Set.mem_insert _ _⟩,
        ⟨0, by
          change dist (0 : ℂ) 0 ≤ _
          simpa using (fixedZeroExactChartRadius_pos Q
            (s8ExactChartDensitySet_compact F hF)).le⟩⟩),
      Set.mem_range_self _⟩⟩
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
  obtain ⟨S, p, ext, lo, I, c₁, cΓ, C, a, Cflow, N₀, principalBudget, principalRate, hlo,
    hFree, hHEq, hAEq, hRatio, hASmall, hExtension, hMarked, hGuards, hShortCaps,
    _, _, hExplicit, _, _, _, hStopped, _, _, _, _, _, hComparison, hC, hMatch, hLongCaps,
    hcd, hcdp, _, hEntry⟩ :=
    s8Selection_exists_withStoppedComparisonInverseAndPointwiseShellsAndOmissionCaps
      F hF W hW hL hP hBulk hBrouwer hPrinted extension (fun _ _ => ⟨1, one_pos⟩) H
      (le_max_right ..) (le_max_left ..) ⟨2, by norm_num⟩ (by norm_num)
  obtain ⟨w, Cgeom, Bgeom, hCgeom, hBgeom, hCurve, hTuned⟩ := hExtension
  obtain ⟨shortBudget, Nshort, hShortBudget, hPrice⟩ :=
    s8Selection_shortFibrePrice_and_rootedSum S hShortCaps
  let N := max N₀ Nshort
  obtain ⟨hPrincipal, _, hReceive⟩ := hEntry N (le_max_left N₀ Nshort)
  have hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo := by
    intro M σ hM hσ hσp
    obtain ⟨Bsite, hBsite, hSiteEvent⟩ :=
      s8Selection_nativeSiteBudget_afterPressureFloor S hL hP N p.property
        hM hσ hσp hFree hcd hcdp
    refine ⟨Bsite, hBsite, ?_⟩
    filter_upwards [hSiteEvent] with β hSiteEvent
    intro hβ
    obtain ⟨Npressure, hPressure⟩ := hSiteEvent hβ
    obtain ⟨Nlo, hNlo⟩ := exists_nat_ge (lo / (S.s.val / 2))
    refine ⟨max Npressure Nlo, ?_⟩
    intro Nseed hSeed
    have hN : N ≤ Nseed :=
      (le_max_left N (max Npressure Nlo)).trans hSeed
    have hNpressure : Npressure ≤ Nseed :=
      (le_max_left Npressure Nlo).trans ((le_max_right N (max Npressure Nlo)).trans hSeed)
    have hOld : max N Npressure ≤ Nseed := max_le hN hNpressure
    have hSize : lo ≤ ((max Npressure Nlo : ℕ) : ℝ) * (S.s.val / 2) :=
      (div_le_iff₀ (half_pos S.s.property)).mp
        (hNlo.trans (by exact_mod_cast le_max_right Npressure Nlo))
    refine ⟨le_trans (le_max_right N (max Npressure Nlo)) hSeed, ?_⟩
    intro x
    exact ⟨(hPressure Nseed hOld).2 x,
      s8DatumOfTuple_longNativeStencilCaps hStopped hSize x⟩
  let hCarrierMass := uvSectionLongNativeFamilyMassInputs_of_guardedSelectedContracts
    (hL := hL) (hP := hP) F hF S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
  obtain ⟨omissionRate, omissionBudget, hOmission⟩ :=
    hNativeOmission S p N lo hlo hGuards hStopped hReceive hSite hLongCaps hASmall hRatio hCarrierMass
  obtain ⟨nativeBudget, hNative⟩ :=
    hLongNative S p N lo hlo hGuards hStopped hReceive hSite hLongCaps
  let budgets : Fin 6 → ℝ≥0 := Function.update (Function.update (fun _ => 0) 1 nativeBudget)
    4 omissionBudget
  let rates : Fin 6 → Pos := Function.update (fun _ => ⟨1, zero_lt_one⟩) 4 omissionRate
  have hPrice' : ∀ᶠ β : ℝ in Filter.atTop, ∀ n : ℕ, N ≤ n →
      ∀ x : S8ReceiverTuple S n β,
        let d := (s8DatumOfTuple S x).toPhysicalDatum
        ∃ price : ∀ k, UVSmallTupleCarrier (F.D.slice β) d.T k → ℝ≥0∞,
          UVSectionS8ShortFibrePrice d S.κ S.ρ price ∧
          (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (shortBudget * coefficientRgMovingScale S.Cd S.cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt (d.T.scale * (S.s.val / 2))) / 2) := by
    filter_upwards [hPrice] with β hβ
    intro n hn x d
    exact hβ n x ((le_max_right N₀ Nshort).trans (hn.trans x.p.size))
  obtain ⟨rate₀, _, hShort⟩ :=
    s8Selection_shortInput_of_shortFibrePrice S hShortCaps hShortBudget le_rfl
      (Function.update rates 2 principalRate) budgets
      (fun _ x => uvSectionS8ShortFiniteFibreAccounting_holds
        (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ) hPrice'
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
      budgets' rates' Buv Cgeom criticalHistoryExponent hCgeom.le
      (by norm_num [criticalHistoryExponent])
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
  have hAt := hComparisonAt (show S8NativeMatchedAt hb ξ i y sites hw' Cgeom criticalHistoryExponent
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

/-- Apply the input after threading the selected long-native caps and family mass into
  the native-omission callback. -/
theorem selectedDiagonalMass_of_s8SectionInputs_exactChart_guardedX109Caps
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
      S8SelectedLongNativeCaps S p.val →
      S.A.val ≤ p.val / 16 →
      S.ρ * Real.sqrt (S.s.val / 2) ≤ 3 / 4 →
      UVSectionLongNativeFamilyMassInputs S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget)
    : SelectedDiagonalMass F := by
  obtain ⟨K, hK, hCoverage⟩ :=
    s8JointCoverage_of_sectionInputs_exactChart_guardedX109Caps F hF hL hP hBulk hBrouwer hPrinted
      hLongNative hNativeOmission
  exact selected_of_joint_coverage F hF hksw K hK hCoverage

end TiltedIsing.Impl.RG.Weak51
