-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionS8Entry

/-! # Receiving windows from the physical S-8 entry -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Filter Grassmann Lozenge Transfer Weak51 PhysicalT3Successor
open scoped Classical NNReal FirstSourceGaussianBanach Topology

local notation "Pos" => {x : ℝ // 0 < x}
local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T
local notation "𝓕" => SProd.sprod (atTop : Filter ℕ) (atTop : Filter (Finset HexVertex))
local notation "Rows₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8ReceiverTuple.rows sel x)
local notation "T₈[" sel "," n "]" =>
  (fun β (x : S8ReceiverTuple sel n β) => S8SelectorPoint.T (S8ReceiverTuple.p x))

/-- Build the receiving windows from the mass at each finite point of one receiver. -/
theorem S8SelectorPoint.nativeUVReceivingWindows_of_mass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    {Nseed : ℕ} {β budget rate Buv : ℝ} (hCB : budget < Buv)
    (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
    (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra p.G.modes)
    (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ)
    (hSigned : p.ReceivingSigned hw r plane row)
    (hExhaust : ∀ h₀ k j, Tendsto (fun t =>
      physicalT3UVSectionDerivativeComparison p.cert S.P p.i p.y p.sites p.hT p.G p.frame
        p.ix (r h₀) (fun w => uvFieldPlanarSectionSites p.sites w.1) t k j -
      physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame
        p.ix (r h₀) t k j) 𝓕 (𝓝 0))
    (hMass : ∀ h₀ : p.Finite hw,
      let x : S8ReceiverTuple S Nseed β := ⟨p, hw, h₀, ⟨(r, plane, row), hSigned⟩⟩
      PhysicalT3UVSectionS8Mass Γ[p.T] S.κ S.ρ (S.s.val / 2) p.T.scale
        budget rate (coefficientRgMovingScale S.Cd S.cd β) (x.comparison S)) :
    PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
      (S.P.O p.i p.y) (S.P.cut p.i) (p.kernel hw) (sourceFastSetup (S.P.fast p.i) p.y)
      S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv
      rate (coefficientRgMovingScale S.Cd S.cd β) := by
  have hδ : 0 < coefficientRgMovingScale S.Cd S.cd β :=
    mul_pos S.Cd.property (Real.exp_pos _)
  refine physicalT3_nativeUVReceivingWindows_of_derivativeLimits_and_sectionS8Mass
    p.cert S.P p.i p.y p.sites p.hT p.G p.frame p.ix (p.kernel hw)
    S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) hCB hδ
    (fun w => uvFieldPlanarSectionSites p.sites w.1) r plane row hSigned hExhaust ?_
  intro h₀
  rw [uvPlaneExit_infraredScale_zero_member S.P p.i p.y]
  exact hMass h₀

/-- The S-8 assembly gives receiving windows on the supplied selection and torus floor. -/
theorem physicalT3_nativeUVReceivingWindows_on_s8Selection
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet} (S : S8Selection F W)
    (Nseed : ℕ) (principalBudget : ℝ≥0) (principalRate : Pos)
    (hEntry : S8PhysicalEntryWithPrincipal S Nseed principalBudget principalRate) :
      ∀ (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos),
      let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
      let rates' := Function.update rates 2 principalRate
      let R := s8ComponentRate S rates'
      S8PositiveEvenReadback S Nseed →
      ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
      LongNativeInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 1) (B 1) →
      ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
      NativeOmissionInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 4) (B 4) →
      ∀ (Buv : ℝ), (∑ l, B l) < Buv →
      ∀ᶠ β : ℝ in atTop, ∀ (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
        (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra p.G.modes)
        (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ),
      p.ReceivingSigned hw r plane row →
      (∀ h₀ k j, Tendsto (fun t =>
        physicalT3UVSectionDerivativeComparison p.cert S.P p.i p.y p.sites p.hT p.G p.frame
          p.ix (r h₀) (fun w => uvFieldPlanarSectionSites p.sites w.1) t k j -
        physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame
          p.ix (r h₀) t k j) 𝓕 (𝓝 0)) →
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        (S.P.O p.i p.y) (S.P.cut p.i) (p.kernel hw) (sourceFastSetup (S.P.fast p.i) p.y)
        S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv
        (s8CommonRate S rates').val (coefficientRgMovingScale S.Cd S.cd β) := by
  intro budgets rates B rates' R hReadback hShort hLong hExceptional hOmission Buv hCB
  filter_upwards [hEntry budgets rates hReadback hShort hLong hExceptional hOmission]
    with β hMass
  intro p hw r plane row hSigned hExhaust
  exact p.nativeUVReceivingWindows_of_mass S hCB hw r plane row hSigned hExhaust
    (fun h₀ => hMass ⟨p, hw, h₀, ⟨(r, plane, row), hSigned⟩⟩)

/-- The physical S-8 entry supplies the mass in the derivative-window receiving contract.
The signed limits and the section exhaustion are taken at the same native radius. -/
theorem physicalT3_nativeUVReceivingWindows_of_selectedSectionCaps
    (F : Family) (hF : Admissible F) (W : CoefficientRgCompactLiquidWeightSet)
    (hexistence : FreeLiquidLawExistenceInput) (hparity : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hBrouwer : BrouwerFixedPointInput)
    (hPrinted : TiltedIsing.Impl.Reference.GMT17Printed.GMT17Proposition10Input)
    (H : Pos) (hShape : F.D.shapeConstant ≤ H.val) :
    ∃ (S : S8Selection F W) (N : ℕ) (principalBudget : ℝ≥0) (principalRate : Pos),
      S.H = H ∧
      (∀ _ξ : F.K, ∀ᶠ β : ℝ in atTop, ∃ T ∈ (F.D.slice β).tori, N ≤ T.scale) ∧
      ∀ (Nseed : ℕ), N ≤ Nseed →
      ∀ (budgets : Fin 6 → ℝ≥0) (rates : Fin 6 → Pos),
      let B := s8ComponentBudget S (Function.update budgets 2 principalBudget)
      let rates' := Function.update rates 2 principalRate
      let R := s8ComponentRate S rates'
      S8PositiveEvenReadback S Nseed →
      ShortInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 0) (B 0) →
      LongNativeInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 1) (B 1) →
      ExceptionalInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 3) (B 3) →
      NativeOmissionInput S.P T₈[S,Nseed] Rows₈[S,Nseed] S.κ S.ρ S.Cd S.cd (R 4) (B 4) →
      ∀ (Buv : ℝ), (∑ l, B l) < Buv →
      ∀ᶠ β : ℝ in atTop, ∀ (p : S8SelectorPoint S Nseed β) (hw : p.Marked)
        (r : p.Finite hw → ℝ) (plane : p.Finite hw → ℕ → Algebra p.G.modes)
        (row : p.Finite hw → ℕ → FiniteVolumeJetIndex Γ[p.T] → ℂ),
      p.ReceivingSigned hw r plane row →
      (∀ h₀ k j, Tendsto (fun t =>
        physicalT3UVSectionDerivativeComparison p.cert S.P p.i p.y p.sites p.hT p.G p.frame
          p.ix (r h₀) (fun w => uvFieldPlanarSectionSites p.sites w.1) t k j -
        physicalT3UVSignedDerivativeWindow p.cert S.P p.i p.y p.sites p.hT p.G p.frame
          p.ix (r h₀) t k j) 𝓕 (𝓝 0)) →
      PhysicalT3NativeUVReceivingWindows 𝓕 (F.D.slice β) β p.ξ.val p.hT p.G p.frame
        (S.P.O p.i p.y) (S.P.cut p.i) (p.kernel hw) (sourceFastSetup (S.P.fast p.i) p.y)
        S.κ.property.le (lt_of_lt_of_le (by norm_num) S.rho) Buv
        (s8CommonRate S rates').val (coefficientRgMovingScale S.Cd S.cd β) := by
  obtain ⟨S, _, _, _, _, _, _, _, _, _, N, principalBudget, principalRate, hH, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTori, _, _, _, hEntry⟩ :=
    s8Selection_exists_equalChartHalves_withLongPrincipal F hF W hexistence hparity hbulk
      hBrouwer hPrinted H hShape
  exact ⟨S, N, principalBudget, principalRate, hH, hTori, fun Nseed hN =>
    physicalT3_nativeUVReceivingWindows_on_s8Selection S Nseed principalBudget principalRate
      (hEntry Nseed hN).2⟩

end TiltedIsing.Impl.RG.Packet3
