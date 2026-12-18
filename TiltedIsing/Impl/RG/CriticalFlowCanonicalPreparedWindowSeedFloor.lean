-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonSelectedWindows
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3PartitionExportComparisonWindowBudget

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Lozenge Weak51
open scoped Classical NNReal

local notation "Pos" => {x : ℝ // 0 < x}

/-- Fix a nonnegative UV budget, the receiving rate and a common seed floor
before the prepared selector uses them. The receiving windows hold at every
larger floor on the same marked endpoint, uniformly in the compact slope and
weight sets. -/
theorem s8Stopped_preparedWindowSeedFloor_of_selectedContracts_and_omission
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
    : ∃ (Buv : ℝ) (rate : Pos) (Nseed : ℝ → ℕ), 0 ≤ Buv ∧
      ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange),
        ∀ (N' : ℕ), Nseed β ≤ N' → ∀ (ξ : F.K) (i : W.weights)
          (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
          ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
          ∀ hw : S8MarkedAt hβ ξ i y sites,
            S8NativeWindowsAt hβ ξ i y sites hw N' Buv rate.val := by
  obtain ⟨Buv, rate, hWindows⟩ :=
    s8Stopped_nativeWindows_of_selectedContracts_and_omissionWithCaps S p N lo hlo hGuards
      hStopped hFree hcd hcdp hLongCaps hShortCaps principalBudget principalRate hReceive
      hPrincipal hOmissionProfiles
  let Nseed : ℝ → ℕ := fun β =>
    if hβ : β ∈ (F.D.slice β).betaRange then
      if h : ∃ n : ℕ, ∀ (ξ : F.K) (i : W.weights)
           (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
           ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
           ∀ hw : S8MarkedAt hβ ξ i y sites,
             S8NativeWindowsAt hβ ξ i y sites hw n Buv rate.val
      then h.choose else 0
    else 0
  refine ⟨max 0 Buv, rate, Nseed, le_max_left .., ?_⟩
  filter_upwards [hWindows] with β hWindows
  intro hβ N' hN ξ i y sites hy hw
  have hFloor : Nseed β = (hWindows hβ).choose := by
    simp only [Nseed, dite_eq_left hβ, dite_eq_left (hWindows hβ)]
  have hAt : S8NativeWindowsAt hβ ξ i y sites hw (hWindows hβ).choose Buv rate.val :=
    (hWindows hβ).choose_spec ξ i y sites hy hw
  have hAt' :
      S8NativeWindowsAt hβ ξ i y sites hw (hWindows hβ).choose (max 0 Buv) rate.val :=
    hAt.mono_budget (le_max_right 0 Buv)
  intro T hT hSize hShape G hTwist
  exact hAt' hT ((hFloor ▸ hN).trans hSize) hShape G hTwist

end TiltedIsing.Impl.RG.Packet3
