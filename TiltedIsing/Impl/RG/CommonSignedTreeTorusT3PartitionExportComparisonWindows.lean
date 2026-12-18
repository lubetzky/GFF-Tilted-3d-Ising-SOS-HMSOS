-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8P3

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Lozenge Weak51
open scoped NNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- Build the receiving windows before the native comparison is applied.
The marked parameter and its history can be supplied by an earlier selection, and the site floors are fixed before the receiving torus. -/
theorem s8NativeWindowsAt_of_receiver_and_sectionCaps
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    (S : S8Selection F W) (N : ℕ) (hReceivers : S8NativeSectionReceiver S N)
    (principalBudget : ℝ≥0) (principalRate : {x : ℝ // 0 < x})
    (hPrincipal : LongPrincipalInput S.P T₈[S,N] Rows₈[S,N]
      S.κ S.ρ S.Cd S.cd principalRate principalBudget)
    (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → {x : ℝ // 0 < x})
    (Buv : ℝ) :
    let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
    let rates' := Function.update rates 2 principalRate
    let R := s8ComponentRate S rates'
    S8PositiveEvenReadback S N →
    ShortInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
    S8LongNativeInputAfterFloor S N (R 1) (B 1) →
    ExceptionalInput S.P T₈[S,N] Rows₈[S,N] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
    S8NativeOmissionInputAfterFloor S N (R 4) (B 4) →
    (∑ l, B l) < Buv →
    ∀ᶠ β : ℝ in atTop, ∀ (hβ : β ∈ (F.D.slice β).betaRange), ∃ Nwin : ℕ,
    ∀ (ξ : F.K) (i : W.weights) (y : DressedSourceParameter S.s.val S.b) (sites : ℕ ≃ HexCoord),
    ‖y.val‖ ≤ S.Y * coefficientRgMovingScale S.Cd S.cd β →
    ∀ hw : S8MarkedAt hβ ξ i y sites,
      S8NativeWindowsAt hβ ξ i y sites hw Nwin Buv (s8CommonRate S rates').val := by
  intro B rates' R hReadback hShort hLong hExceptional hOmission hCB
  have hPrincipal' : LongPrincipalInput S.P T₈[S,N] Rows₈[S,N]
      S.κ S.ρ S.Cd S.cd (R 2) (B 2) := by
    simpa [R, B, rates', s8ComponentRate, s8ComponentBudget] using hPrincipal
  filter_upwards [hReceivers, hReadback, hShort, hLong, hPrincipal',
    hExceptional, hOmission, s8PlaneExitInput S N] with β hReceivers hReadback hShort hLong
      hPrincipal hExceptional hOmission hExit
  intro hβ
  obtain ⟨Nsite, hLong⟩ := hLong hβ
  obtain ⟨Nomission, hOmission⟩ := hOmission hβ
  refine ⟨max (max N Nsite) (max N Nomission), ?_⟩
  intro ξ i y sites hy hw T hT hSize hShape G hTwist
  have hRaised : max N Nsite ≤ T.scale := (le_max_left ..).trans hSize
  have hOmissionFloor : max N Nomission ≤ T.scale := (le_max_right ..).trans hSize
  have hFloor : N ≤ T.scale := (le_max_left ..).trans hRaised
  obtain ⟨frame, hf, hyf, m, ix, rUV, plane, row, hSigned, hExhaust⟩ :=
    hReceivers hβ ξ i y sites hy hw hT hFloor hShape G hTwist
  let p : S8SelectorPoint S N β :=
    ⟨hβ, ξ, i, y, hy, sites, T, hT, hFloor, hShape, G, hTwist, frame, hf, hyf, m, ix⟩
  refine ⟨frame, hf, hyf, p.nativeUVReceivingWindows_of_mass S hCB hw rUV plane row hSigned hExhaust ?_⟩
  intro h₀
  let x : S8ReceiverTuple S N β := ⟨p, hw, h₀, ⟨(rUV, plane, row), hSigned⟩⟩
  refine x.mass_of_componentCaps S (Function.update budgets 2 principalBudget) rates' (hReadback x) ?_
  intro l
  fin_cases l
  · exact hShort x
  · exact hLong (x.withTorusFloor S hRaised)
  · exact hPrincipal x
  · exact hExceptional x
  · exact hOmission (x.withTorusFloor S hOmissionFloor)
  · exact hExit x

end TiltedIsing.Impl.RG.Packet3
