-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceStoppedSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumChartMass
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartUVPlaneMemberMassFactorial
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartImageMemberProduction

/-! # Sourced-prefix ceilings on the stopped S-8 selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local instance s8SourcedPrefixOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}

/-- The three scale ceilings for running the sourced prefix at the selected pressure. -/
structure S8SelectedSourcedPrefixScaleCaps {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (hL : FreeLiquidLawExistenceInput)
    (hP : HoneycombTorusParitySignInput) (p : Pos) : Prop where
  chartScale : S.s.val ≤ (vacuumPlanarAbsorbedChartMass_of_supportBound
    S.support.val p.val S.support.property p.property).choose
  bareScale : S.s.val ≤ (physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree
    F W hL hP S.support.property).choose
  productionScale : S.s.val ≤ (physicalT3_uvBulkSource_eq_bareImage_of_memberCaps
    F W hL hP S.support.property).choose

private noncomputable def s8SourcedPrefixScaleCap (F : Family) (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (support p : Pos) : Pos :=
  let chart := vacuumPlanarAbsorbedChartMass_of_supportBound
    support.val p.val support.property p.property
  let bare := physicalFieldBarePlanar_summable_of_memberCaps_at_positive_degree F W hL hP support.property
  let production := physicalT3_uvBulkSource_eq_bareImage_of_memberCaps F W hL hP support.property
  ⟨min chart.choose (min bare.choose production.choose),
    lt_min chart.choose_spec.1 (lt_min bare.choose_spec.1 production.choose_spec.1)⟩

/-- Select the stopped member with the sourced-prefix ceilings at its pressure
and the physical reserves on the sampled calculus witness. -/
theorem s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andSourcedPrefixCaps
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p cap : Pos) (N : ℕ) (budget : ℝ≥0) (rate : Pos)
      (lo I c₁ cΓ C a shortBudget : ℝ), ∃ hlo : 0 < lo,
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedLongNativeCaps S p.val ∧
      S8SelectedSourcedPrefixScaleCaps S hexistence hparity p ∧ S8SelectedStoppedSampledReserve S lo I ∧
      S.H = H ∧ S.s.val ≤ cap.val ∧ 0 < budget ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
      S8SelectedNativeComparison S lo I c₁ cΓ ∧ S8SelectedCausalMatch S C ∧
      S8SelectedReceiverGuards S p ∧ S8SelectedStoppedPreflight S hexistence hparity p lo hlo ∧
      S8SelectedShortCaps S a p.val ∧ 0 < shortBudget ∧
      rate.val ≤ a / (2 * Real.sqrt (24 * H.val)) ∧
      (∀ ξ : F.K, ∀ᶠ β : ℝ in atTop, ∀ n : ℕ, ∃ T ∈ (F.D.slice β).tori, n ≤ T.scale) ∧
      (∀ Nseed ≥ N, LongPrincipalInput S.P (fun β (x : S8ReceiverTuple S Nseed β) => x.p.T)
        (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd rate budget ∧
        S8PhysicalEntryWithPrincipal S Nseed budget rate ∧
        S8NativeSectionReceiver S Nseed) ∧
      (∀ᶠ β : ℝ in atTop, ∀ (Nseed : ℕ) (_ : N ≤ Nseed) (x : S8ReceiverTuple S Nseed β),
        let d := (s8DatumOfTuple S x).toPhysicalDatum
        ∃ price : ∀ k, UVSmallTupleCarrier (F.D.slice β) d.T k → ℝ≥0∞,
          UVSectionS8ShortFibrePrice d S.κ S.ρ price ∧
          (∑' k, ∑' z, price k z) ≤ ENNReal.ofReal (shortBudget * coefficientRgMovingScale S.Cd S.cd β *
            Real.exp (-(a / (2 * Real.sqrt (24 * S.H.val))) *
              Real.sqrt (d.T.scale * (S.s.val / 2))) / 2)) ∧
      ∀ (M σ : ℝ), 0 ≤ M → 0 ≤ σ → σ ≤ p.val / 4 →
        ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ _ : β ∈ (F.D.slice β).betaRange,
          ∃ Nsite : ℕ, ∀ Nseed, max N Nsite ≤ Nseed →
            UVSectionLongNativeSeedFloor Nsite Nseed ∧
            ∀ x : S8ReceiverTuple S Nseed β,
              UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) M σ B ∧
              UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo (p.val / 16)
                S.H.property hlo (by positivity [p.property]) := by
  obtain ⟨S, p, cap, N, budget, rate, lo, I, c₁, cΓ, C, a, shortBudget, hlo, hExt, hPositiveMarked, hLong, hs, h⟩ :=
    s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtensionWithLongNativeCaps
      F hF W hexistence hparity hbulk hBrouwer hPrinted extension
      (s8SourcedPrefixScaleCap F W hexistence hparity) H hShape
  exact ⟨S, p, cap, N, budget, rate, lo, I, c₁, cΓ, C, a, shortBudget, hlo, hExt, hPositiveMarked, hLong,
    ⟨hs.trans (min_le_left ..),
      (hs.trans (min_le_right ..)).trans (min_le_left ..),
      (hs.trans (min_le_right ..)).trans (min_le_right ..)⟩, h⟩

end TiltedIsing.Impl.RG.Packet3
