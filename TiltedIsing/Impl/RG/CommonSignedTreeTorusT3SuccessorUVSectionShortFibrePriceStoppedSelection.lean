-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceSelection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8SiteBudget

import TiltedIsing.Impl.Transfer.CoefficientRgWeakSanity

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local notation "Pos" => {x : ℝ // 0 < x}

/-- Export the retained stencil scale cap and the size bound at the pressure floor. -/
theorem s8DatumOfTuple_longNativeStencilCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} {S : S8Selection F W}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    {p : Pos} {lo : ℝ} {hlo : 0 < lo} {Nsite Nseed : ℕ} {β : ℝ}
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hSize : lo ≤ (Nsite : ℝ) * (S.s.val / 2)) (x : S8ReceiverTuple S Nseed β) :
    UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo (p.val / 16)
      S.H.property hlo (by positivity [p.property]) :=
  ⟨hStopped.longNativeStencil, hSize⟩

/-- One member supplies the short price, native receiver, site budget and
stopped-prefix reserves. The common seed is chosen before temperature. -/
theorem s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtensionWithLongNativeCaps
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W) (stoppedScale : Pos → Pos → Pos)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p cap : Pos) (N : ℕ) (budget : ℝ≥0) (rate : Pos)
      (lo I c₁ cΓ C a shortBudget : ℝ), ∃ hlo : 0 < lo,
      extension.Result S ∧ S8SelectedPositiveMarkedRadius S ∧ S8SelectedLongNativeCaps S p.val ∧
      S.s.val ≤ (stoppedScale S.support p).val ∧ S8SelectedStoppedSampledReserve S lo I ∧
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
  obtain ⟨S, _, cap, _, _, _, a, p, _, _, N, budget, rate, hExtended, hPositiveMarked, hNativeCaps, hShort, hH, _, hCap, _, _, _,
    hp, _, _, _, hs, _, _, _, _, _, _, hcd, hcdp, hExp, _, _, _, hBudget, hRate, _, hEntry,
    hp', hsStopCap, ⟨⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, hStopped, hComparison, hSampled⟩, ⟨C, hC, hMatch⟩⟩, hGuards⟩ :=
    s8Selection_exists_withLongPrincipal_andTrialExtension
      F hF W hexistence hparity hbulk hBrouwer hPrinted extension stoppedScale H hShape
  obtain ⟨Nframe, hNframe, hReceivers⟩ :=
    s8NativeSectionReceiver_afterFloor_of_selectedGuards S ⟨p, hp'⟩ N hGuards
  obtain ⟨shortBudget, Nshort, hShortBudget, hPrice⟩ :=
    s8Selection_shortFibrePrice_and_rootedSum S hShort
  obtain ⟨Nlo, hNlo⟩ := exists_nat_ge (lo / (S.s.val / 2))
  refine ⟨S, ⟨p, hp'⟩, ⟨cap, hCap⟩, max Nframe Nshort, budget, rate, lo, I, c₁, cΓ, C, a,
    shortBudget, hlo, hExtended, hPositiveMarked, hNativeCaps, hsStopCap, hSampled, hH, hs, hBudget, hI, hc₁, hcΓ, hC, hComparison, hMatch, hGuards,
    hStopped, hShort, hShortBudget, hRate, ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact eventually_exists_torus_ge_scale hF.1 ⟨ξ.val, ξ.property⟩ hF.2.2.2
  · intro Nseed hSeed
    have hFrame : Nframe ≤ Nseed := (le_max_left ..).trans hSeed
    obtain ⟨hPrincipal, hPhysical⟩ := hEntry Nseed (hNframe.trans hFrame)
    exact ⟨hPrincipal, hPhysical, hReceivers Nseed hFrame⟩
  · filter_upwards [hPrice] with β hPrice
    intro Nseed hSeed x
    exact hPrice Nseed x ((le_max_right ..).trans (hSeed.trans x.p.size))
  · intro M σ hM hσ hσp
    obtain ⟨B, hB, hSite⟩ := s8Selection_nativeSiteBudget_afterPressureFloor S hexistence hparity
      (max Nframe Nshort) hp hM hσ hσp (fun i => (hExp i).1) hcd hcdp
    refine ⟨B, hB, ?_⟩
    filter_upwards [hSite] with β hSite
    intro hβ
    obtain ⟨Npressure, hBudget⟩ := hSite hβ
    have hSize : lo ≤ ((max Npressure Nlo : ℕ) : ℝ) * (S.s.val / 2) :=
      (div_le_iff₀ (half_pos S.s.property)).mp
        (hNlo.trans (by exact_mod_cast le_max_right Npressure Nlo))
    refine ⟨max Npressure Nlo, fun Nseed hSeed => ⟨(le_max_right ..).trans hSeed, ?_⟩⟩
    have hOld : max (max Nframe Nshort) Npressure ≤ Nseed :=
      (max_le_max le_rfl (le_max_left ..)).trans hSeed
    intro x
    exact ⟨(hBudget Nseed hOld).2 x, s8DatumOfTuple_longNativeStencilCaps hStopped hSize x⟩

/-- The joint stopped selection with its original producer interface. -/
theorem s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtension
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (extension : S8SelectionTrialExtension F W)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p cap : Pos) (N : ℕ) (budget : ℝ≥0) (rate : Pos)
      (lo I c₁ cΓ C a shortBudget : ℝ), ∃ hlo : 0 < lo,
      extension.Result S ∧ S.H = H ∧ S.s.val ≤ cap.val ∧ 0 < budget ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧ 0 < C ∧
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
  obtain ⟨S, p, cap, N, budget, rate, lo, I, c₁, cΓ, C, a, shortBudget, hlo, hExt, _, _, _, _, h⟩ :=
    s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtensionWithLongNativeCaps
      F hF W hexistence hparity hbulk hBrouwer hPrinted extension (fun _ _ => ⟨1, one_pos⟩) H hShape
  exact ⟨S, p, cap, N, budget, rate, lo, I, c₁, cΓ, C, a, shortBudget, hlo, hExt, h⟩

/-- Select the native receiver and stopped preflight with the fixed-weight match. -/
theorem s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andShortAndStoppedPreflight
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (p cap : Pos) (N : ℕ) (budget : ℝ≥0) (rate : Pos)
      (lo I c₁ cΓ C a shortBudget : ℝ), ∃ hlo : 0 < lo,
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
  simpa only [S8SelectionTrialExtension.trivial, true_and] using
    s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andTrialExtension
      F hF W hexistence hparity hbulk hBrouwer hPrinted (S8SelectionTrialExtension.trivial F W) H hShape

end TiltedIsing.Impl.RG.Packet3
