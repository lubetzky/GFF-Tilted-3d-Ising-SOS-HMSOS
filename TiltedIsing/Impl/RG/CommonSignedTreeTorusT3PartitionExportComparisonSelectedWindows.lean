-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonWindows
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyAtReserves
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceFinal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromFamilyInputs
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSiteBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionShortFibrePriceTotalBudget
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionExceptionalJointMemberInput

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical ENNReal NNReal

local notation "Pos" => {x : ℝ // 0 < x}

/-- Assemble the six receiving rows at one stopped cutoff. The omission profiles
use the same raised receiving floor as the short fibre price on the
pressure chart’s compact weight set. -/
theorem s8Stopped_nativeWindows_of_selectedContracts_and_omissionWithCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (S : S8Selection F W)
    (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val)
    (hcd : S.cd.val ≤ F.D.c₀) (hcdp : S.cd.val ≤ (3 * p.val / 32) * F.D.c₀)
    (hLongCaps : S8SelectedLongNativeCaps S p.val)
    {a : ℝ} (hShortCaps : S8SelectedShortCaps S a p.val)
    (principalBudget : ℝ≥0) (principalRate : Pos)
    (hReceive : ∀ n ≥ N, S8NativeSectionReceiver S n)
    (hPrincipal : ∀ n ≥ N, LongPrincipalInput S.P
      (fun β (x : S8ReceiverTuple S n β) => x.p.T)
      (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (hOmissionProfiles : ∀ n ≥ N, S8NativeSectionReceiver S n →
      S8SelectedSiteBudgetWithStencil S p n lo hlo →
      S8SelectedLongNativeCaps S p.val → UVSectionLongNativeFamilyMassInputs S p n lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0),
        S8SelectedOmissionProfileAtReserves S n p lo hlo hStopped rate budget)
    : ∃ Buv : ℝ, ∃ rate : Pos,
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites,
            S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate.val := by
  obtain ⟨shortBudget, Nshort, hShortBudget, hPrice⟩ :=
    s8Selection_shortFibrePrice_and_rootedSum S hShortCaps
  let n := max N Nshort
  have hn : N ≤ n := le_max_left ..
  have hReceiver := hReceive n hn
  have hSite : S8SelectedSiteBudgetWithStencil S p n lo hlo :=
    s8Stopped_siteBudgetWithStencil_of_pressureCaps S hL hP p hStopped hFree hcd hcdp
  obtain ⟨hFamily⟩ :=
    uvSectionLongNativeFamilyMassInputs_of_selectedContracts S p n lo hlo
      hGuards hLongCaps hSite
  obtain ⟨nativeBudget, hNative⟩ :=
    uvSectionS8LongNativeInputAfterFloor_of_familyInputs S p n lo hlo hFamily
  obtain ⟨omissionRate, omissionBudget, hOmission⟩ :=
    uvSectionS8NativeOmissionInputAfterFloor_of_profileAtReserves_and_binder
      S n p lo hlo hGuards hStopped hReceiver hSite
      (hOmissionProfiles n hn hReceiver hSite hLongCaps hFamily)
  let budgets : Fin 6 → ℝ≥0 :=
    Function.update (Function.update (fun _ => 0) 1 nativeBudget) 4 omissionBudget
  let rates : Fin 6 → Pos := Function.update (fun _ => ⟨1, zero_lt_one⟩) 4 omissionRate
  obtain ⟨rate₀, _, hShort⟩ :=
    s8Selection_shortInput_of_shortFibrePrice S hShortCaps hShortBudget (N := n) (Nseed := n) le_rfl
      (Function.update rates 2 principalRate) budgets
      (fun _ x => uvSectionS8ShortFiniteFibreAccounting_holds
        (s8DatumOfTuple S x).toPhysicalDatum S.κ S.ρ)
      (by
        filter_upwards [hPrice] with β hPrice
        intro k hk x
        exact hPrice k x ((le_max_right N Nshort).trans (hk.trans x.p.size)))
  let budgets' := Function.update budgets 0 shortBudget.toNNReal
  let rates' := Function.update rates 0 rate₀
  obtain ⟨Buv, hTotal⟩ :=
    s8Selection_exists_strictTotalBudget S (Function.update budgets' 2 principalBudget)
  let B := s8ComponentBudget S (Function.update budgets' 2 principalBudget)
  let R := s8ComponentRate S (Function.update rates' 2 principalRate)
  have hRate₀ : R 0 = s8ComponentRate S
      (Function.update (Function.update rates 2 principalRate) 0 rate₀) 0 := by
    simp [R, rates', s8ComponentRate]
  have hBudget₀ : B 0 = s8ComponentBudget S budgets' 0 := by
    simp [B, s8ComponentBudget]
  have hRate₁ : R 1 = s8ComponentRate S (fun _ => ⟨1, zero_lt_one⟩) 1 := by
    simp [R, rates', s8ComponentRate]
  have hBudget₁ : B 1 = (nativeBudget : ℝ) := by
    simp [B, budgets', budgets, s8ComponentBudget]
  have hBudget₃ : B 3 = 0 := by
    simp [B, budgets', budgets, s8ComponentBudget]
  have hRate₄ : R 4 = omissionRate.val := by
    simp [R, rates', rates, s8ComponentRate]
  have hBudget₄ : B 4 = (omissionBudget : ℝ) := by
    simp [B, budgets', budgets, s8ComponentBudget]
  refine ⟨Buv, s8CommonRate S (Function.update rates' 2 principalRate), ?_⟩
  apply s8NativeWindowsAt_of_receiver_and_sectionCaps S n hReceiver principalBudget principalRate
    (hPrincipal n hn) budgets' rates' Buv (s8PositiveEvenReadback_of_outerInputs hL hP S n)
  · change ShortInput S.P (fun β (x : S8ReceiverTuple S n β) => x.p.T)
      (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd (R 0) (B 0)
    rw [hRate₀, hBudget₀]
    exact hShort
  · change S8LongNativeInputAfterFloor S n (R 1) (B 1)
    rw [hRate₁, hBudget₁]
    exact hNative
  · change ExceptionalInput S.P (fun β (x : S8ReceiverTuple S n β) => x.p.T)
      (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd (R 3) (B 3)
    rw [hBudget₃]
    exact physicalT3_uvSectionS8_jointMemberExceptionalInput_zero
      (F := fun β => F.D.slice β) S.P (S8ReceiverTuple S n)
      (fun _ x => (s8DatumOfTuple S x).toPhysicalDatum)
      (fun _ _ => Classical.decPred _) S.κ S.ρ S.Cd S.cd (R 3)
  · change S8NativeOmissionInputAfterFloor S n (R 4) (B 4)
    rw [hRate₄, hBudget₄]
    exact hOmission
  · exact hTotal

/-- Assemble the receiving rows from omission profiles that hold at every guarded cutoff. -/
theorem s8Stopped_nativeWindows_of_selectedContracts_and_omission
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (S : S8Selection F W)
    (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hFree : ∀ i : W.weights, p.val ≤ freeDimerPressure i.val)
    (hcd : S.cd.val ≤ F.D.c₀) (hcdp : S.cd.val ≤ (3 * p.val / 32) * F.D.c₀)
    (hLongCaps : S8SelectedLongNativeCaps S p.val)
    {a : ℝ} (hShortCaps : S8SelectedShortCaps S a p.val)
    (principalBudget : ℝ≥0) (principalRate : Pos)
    (hReceive : ∀ n ≥ N, S8NativeSectionReceiver S n)
    (hPrincipal : ∀ n ≥ N, LongPrincipalInput S.P
      (fun β (x : S8ReceiverTuple S n β) => x.p.T)
      (fun _ x => x.rows S) S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (hOmissionProfiles : ∀ n ≥ N, S8NativeSectionReceiver S n →
      S8SelectedSiteBudgetWithStencil S p n lo hlo →
      ∃ (rate : Pos) (budget : ℝ≥0),
        S8SelectedOmissionProfileAtReserves S n p lo hlo hStopped rate budget)
    : ∃ Buv : ℝ, ∃ rate : Pos,
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
        ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites,
            S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv rate.val := by
  exact s8Stopped_nativeWindows_of_selectedContracts_and_omissionWithCaps S p N lo hlo hGuards hStopped
    hFree hcd hcdp hLongCaps hShortCaps principalBudget principalRate hReceive hPrincipal
    (fun n hn hReceiver hSite _ _ => hOmissionProfiles n hn hReceiver hSite)

end TiltedIsing.Impl.RG.Packet3
