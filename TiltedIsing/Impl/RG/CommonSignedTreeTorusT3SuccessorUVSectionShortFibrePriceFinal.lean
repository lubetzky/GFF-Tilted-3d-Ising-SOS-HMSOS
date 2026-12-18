-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8P3Remaining
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceInput
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceStoppedSelection
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTotalBudget

/-! # S-8 comparison on one stopped selection -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal Topology

local instance s8FinalOccurrenceOrder : LinearOrder FieldOccurrence :=
  inferInstanceAs (LinearOrder (Fin 4 ×ₗ (ℤ ×ₗ ℤ)))

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Rows₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8ReceiverTuple.rows S x)
local notation "T₈[" S "," N "]" =>
  (fun β (x : S8ReceiverTuple S N β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- Site pressure bounds and stencil caps on all receivers above the site floor. -/
abbrev S8SelectedSiteBudgetWithStencil {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo) : Prop :=
  ∀ (M σ : ℝ), 0 ≤ M → 0 ≤ σ → σ ≤ p.val / 4 →
    ∃ B > (0 : ℝ), ∀ᶠ β : ℝ in atTop, ∀ _ : β ∈ (F.D.slice β).betaRange,
      ∃ Nsite : ℕ, ∀ Nseed, max N Nsite ≤ Nseed →
        UVSectionLongNativeSeedFloor Nsite Nseed ∧
        ∀ x : S8ReceiverTuple S Nseed β,
          UVSectionLongNativeSiteBudget (s8DatumOfTuple S x) (p.val / 16) M σ B ∧
          UVSectionLongNativeStencilCaps (s8DatumOfTuple S x) Nsite lo (p.val / 16)
            S.H.property hlo (by positivity [p.property])

/-- The matched native comparison, bulk normalization and boundary product
use the receiver, the marked datum and all six budgets on one stopped member.
The long-native and omission site thresholds are taken after temperature. -/
theorem physicalT3_nativeZeroSource_of_s8SectionInputs
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hBulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (hAccounting : ∀ (S : S8Selection F W) (N : ℕ) (β : ℝ) (x : S8ReceiverTuple S N β),
      UVSectionS8ShortFiniteFibreAccounting (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ)
    (hLongNative : ∀ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ budget : ℝ≥0, S8LongNativeInputAfterFloor S N
        (s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1) budget)
    (hNativeOmission : ∀ (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo),
      S8SelectedReceiverGuards S p → S8SelectedStoppedPreflight S hL hP p lo hlo →
      S8NativeSectionReceiver S N →
      S8SelectedSiteBudgetWithStencil S p N lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0), S8NativeOmissionInputAfterFloor S N rate budget) :
    ∃ (S : S8Selection F W) (Nseed : ℕ) (C lo I c₁ cΓ Cdet A U g Cr Cu Cq K L : ℝ),
      0 ≤ C ∧ 0 < lo ∧ 1 ≤ I ∧ 0 < c₁ ∧ 0 < cΓ ∧
      0 < Cdet ∧ 0 ≤ A ∧ 0 < U ∧ 0 < g ∧ U ≤ min (g/2) (g^2/8) ∧
      0 < Cr ∧ 0 < Cu ∧ 0 ≤ Cq ∧ 0 ≤ K ∧ 0 ≤ L ∧
    ∀ᶠ β : ℝ in atTop,
    ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ N₀ : ℕ, Nseed ≤ N₀ ∧
    ∀ (ξ : F.K) (i : W.weights) (sites : ℕ ≃ HexCoord),
    ∃ (y : DressedSourceParameter S.s.val S.b) (hw : S8MarkedAt hβ ξ i y sites),
      ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β ∧
      S8NativeMatchedAt hβ ξ i y sites hw C criticalHistoryExponent ∧
      S8NativeComparisonAt S hβ ξ i y sites hw lo I c₁ cΓ Cdet A U g Cr Cu Cq K L N₀ := by
  let H : Pos := ⟨max F.D.shapeConstant 1, zero_lt_one.trans_le (le_max_right ..)⟩
  obtain ⟨S, p, _, N, principalBudget, principalRate, lo, I, c₁, cΓ, C, a, shortBudget,
    hlo, _, _, _, hI, hc₁, hcΓ, hC, hComparison, hMatch, hGuards, hStopped,
    hShortCaps, hShortBudget, _, _, hReceiver, hPrice, hSite⟩ :=
    s8Selection_exists_withNativeReceiverAndLongNativeSiteBudget_andShortAndStoppedPreflight
      F hF W hL hP hBulk hBrouwer hPrinted H (le_max_left ..)
  obtain ⟨hPrincipal, _, hReceive⟩ := hReceiver N le_rfl
  obtain ⟨omissionRate, omissionBudget, hOmission⟩ :=
    hNativeOmission S p N lo hlo hGuards hStopped hReceive hSite
  obtain ⟨nativeBudget, hNative⟩ :=
    hLongNative S p N lo hlo hGuards hStopped hReceive hSite
  let budgets : Fin 6 → ℝ≥0 := Function.update (Function.update (fun _ => 0) 1 nativeBudget)
    4 omissionBudget
  let rates : Fin 6 → Pos := Function.update (fun _ => ⟨1, zero_lt_one⟩) 4 omissionRate
  obtain ⟨rate₀, _, hShort⟩ :=
    s8Selection_shortInput_of_shortFibrePrice S hShortCaps hShortBudget le_rfl
      (Function.update rates 2 principalRate) budgets (hAccounting S N) hPrice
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
  refine ⟨S, N, C, ?_⟩
  obtain ⟨lo, I, c₁, cΓ, Cdet, A, U, g, Cr, Cu, Cq, K, L, hlo, hI, hc₁, hcΓ,
    hCdet, hA, hU, hg, hUg, hCr, hCu, hCq, hK, hProduct, hConclusion⟩ :=
    physicalT3_nativeZeroSource_on_s8Selection_of_remainingSectionCaps
      hL hP S N principalBudget principalRate C hC.le hMatch
      ⟨lo, I, c₁, cΓ, hlo, hI, hc₁, hcΓ, hComparison⟩ hPrincipal hReceive
      budgets' rates' Buv hShort' hNative' hOmission' hBudget
  exact ⟨lo, I, c₁, cΓ, Cdet, A, U, g, Cr, Cu, Cq, K, L, hC.le, hlo, hI, hc₁, hcΓ,
    hCdet, hA, hU, hg, hUg, hCr, hCu, hCq, hK, hProduct, hConclusion⟩

end TiltedIsing.Impl.RG.Packet3
