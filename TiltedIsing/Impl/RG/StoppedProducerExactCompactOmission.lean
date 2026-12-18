-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.StoppedProducerExactCompactReadouts
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionMixedScaleProfile
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionFinalAssemblyFromInputs
import Mathlib.Tactic

public section

open Classical Filter TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Transfer TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.RG.Packet3

local notation "Pos" => {x : ℝ // 0 < x}

/-- The mixed-scale carrier and exceptional profiles on an arbitrary compact
weight family, with the receiving floor and the stopped compensation rate. -/
theorem s8SelectedOmissionProfileAtReserves_of_carrierClosedMass
    {F : Family} {W : CoefficientRgCompactLiquidWeightSet}
    {hL : FreeLiquidLawExistenceInput} {hP : HoneycombTorusParitySignInput}
    (S : S8Selection F W) (p : Pos) (N : ℕ) (lo : ℝ) (hlo : 0 < lo)
    (hGuards : S8SelectedReceiverGuards S p)
    (hStopped : S8SelectedStoppedPreflight S hL hP p lo hlo)
    (hReceive : S8NativeSectionReceiver S N)
    (hSite : S8SelectedSiteBudgetWithStencil S p N lo hlo)
    (hLongCaps : S8SelectedLongNativeCaps S p.val)
    (hA : S.A.val ≤ p.val / 16) :
    ∃ (rate : Pos) (budget : ℝ≥0),
      S8SelectedOmissionProfileAtReserves S N p lo hlo hStopped rate budget := by
  classical
  let hWithExtBound :=
    uvSectionLongNativeFamilyMassInputs_of_selectedContracts_withExtBound
      S p N lo hlo hGuards hLongCaps hSite
  let C : UVSectionLongNativeFamilyMassInputs S p N lo hlo :=
    Classical.choose hWithExtBound
  have hCExist := Classical.choose_spec hWithExtBound
  let extBound : ℝ := Classical.choose hCExist
  have hCapsAndEq := Classical.choose_spec hCExist
  rcases hCapsAndEq with ⟨hDiagonalAt, hCext⟩
  have hDiagonalAtC : S8SelectedLongNativeCapsDiagonalAt S p.val C.extBound := by
    rw [hCext]
    exact hDiagonalAt
  have hρ : 0 < S.ρ := lt_of_lt_of_le (by norm_num) S.rho
  have hsc : 0 < S.s.val / 2 := by positivity [S.s.property]
  rcases Classical.choose_spec hStopped.compensated with
    ⟨_, _, hCompEta, _hCompCi, _hCompCg, hCompA,
      _hCompRho, _hCompKernel⟩
  let η : ℝ := Classical.choose hStopped.compensated
  have hEtaPos : 0 < η := by
    simpa only [η] using hCompEta
  have hScaleNonneg : 0 ≤ 4 * S.κ.val * Real.sqrt S.s.val :=
    mul_nonneg (mul_nonneg (by norm_num) S.κ.property.le) (Real.sqrt_nonneg _)
  have hEtaLePressure : η ≤ p.val / 16 := by
    calc
      η ≤ 4 * S.κ.val * Real.sqrt S.s.val + η :=
        by linarith [hScaleNonneg]
      _ ≤ S.A.val := by simpa only [η] using hCompA
      _ ≤ p.val / 16 := hA
  let rateValue : ℝ := min (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val))
  have hRateValue : 0 < rateValue := by
    dsimp [rateValue]
    apply lt_min
    · positivity [p.property]
    · positivity [S.κ.property, S.H.property]
  let Nexc : ℕ := ⌈(4 * rateValue^2 * (S.s.val / 2)) /
    (η^2 * F.D.cstar^2)⌉₊
  have hNexc : (4 * rateValue^2 * (S.s.val / 2)) /
      (η^2 * F.D.cstar^2) ≤ (Nexc : ℝ) := by
    dsimp only [Nexc]
    exact Nat.le_ceil _
  let rate : Pos := ⟨rateValue, hRateValue⟩
  let Abar : ℝ := 3 * C.extBound
  have hAbar : 0 < Abar := by dsimp [Abar]; positivity [C.hExt]
  have hCarrierRatio :
      (S.ρ * Real.sqrt (S.s.val / 2)) *
        (Abar / (4 * S.ρ * Real.sqrt (S.s.val / 2) * C.extBound)) < 1 := by
    have hroot : Real.sqrt (S.s.val / 2) ≠ 0 := (Real.sqrt_pos.2 hsc).ne'
    have hρne : S.ρ ≠ 0 := hρ.ne'
    have hCne : C.extBound ≠ 0 := ne_of_gt C.hExt
    rw [show Abar = 3 * C.extBound by rfl]
    field_simp [hroot, hρne, hCne]
    norm_num
  obtain ⟨carrierBudget, Kroot, tRoot, Ncarrier, hCarrierBudget,
      hKrootEq, htRootEq, hKroot, htRoot, hProfileRatio, hCarrierProfile⟩ :=
    uvSectionS8SelectedCarrierProfileAfterFloor_of_familyInputs
      S p N lo hlo hGuards hStopped hReceive hSite hLongCaps C Abar hAbar hCarrierRatio
  have hKsize : 0 ≤ 2 * C.legBound * C.Bsite / Abar := by
    exact div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) C.hLegBound) C.hBsite.le) hAbar.le
  let Ksize : ℝ := 2 * C.legBound * C.Bsite / Abar
  have hExceptionalRaw := consultSelectedProfileAndReserve_afterFloor_of_mass
    S p N lo hlo C hGuards hDiagonalAtC (rate := rate.val) rate.property.le
  have hExceptional' : ∀ᶠ β : ℝ in atTop,
      ∀ _hβ : β ∈ (F.D.slice β).betaRange,
        ∃ k : ℕ, ∀ Nseed : ℕ, max N k ≤ Nseed →
          ∀ x : S8ReceiverTuple S Nseed β,
            S8ExceptionalReceiverProfile S β Nseed (p.val / 16) Abar tRoot Ksize
              (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
            S8ExceptionalReceiverReserve S β Nseed (p.val / 16) rate.val x := by
    filter_upwards [hExceptionalRaw] with β hβ
    intro hβrange
    rcases hβ hβrange with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    intro Nseed hFloor x
    rcases hk Nseed hFloor x with ⟨hProfile, hReserve⟩
    have hProfile' : S8ExceptionalReceiverProfile S β Nseed (p.val / 16)
        Abar tRoot Ksize (coefficientRgMovingScale S.Cd.val S.cd.val β) x := by
      simpa only [Abar, Ksize, ← htRootEq] using hProfile
    have hReserve' : S8ExceptionalReceiverReserve S β Nseed (p.val / 16)
        rateValue x := by
      simpa only [rate] using hReserve
    exact ⟨hProfile', hReserve'⟩
  let q : ℝ := (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot)
  have hq0 : 0 ≤ q := by dsimp [q]; positivity [S.rho]
  have hq1 : q < 1 := hProfileRatio
  let geom : ℝ := q^2 * (2 - q) / (1 - q)^2
  have hGeom : 0 ≤ geom := by
    dsimp [geom]
    apply div_nonneg
    · exact mul_nonneg (sq_nonneg q) (by linarith)
    · exact sq_nonneg (1 - q)
  let budgetReal : ℝ :=
    ((Abar⁻¹ * Kroot + Ksize) * (S.s.val / 2)⁻¹^2 * geom) +
      (Ksize * (S.s.val / 2)⁻¹^2 * geom)
  have hBudgetReal : 0 ≤ budgetReal := by
    dsimp [budgetReal]
    positivity [hKroot, hKsize, hGeom, hAbar.le]
  let budget : ℝ≥0 := ⟨budgetReal, hBudgetReal⟩
  let NpinFloor (β : ℝ) (k : ℕ) : Prop :=
    ∀ hβ : β ∈ (F.D.slice β).betaRange,
      ∀ Nseed : ℕ, max N k ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8ExceptionalReceiverProfile S β Nseed η Abar tRoot Ksize
            (coefficientRgMovingScale S.Cd.val S.cd.val β) x ∧
          S8ExceptionalReceiverReserve S β Nseed η rateValue x
  have hExceptionalFloor : ∀ᶠ β : ℝ in atTop, ∃ k : ℕ, NpinFloor β k := by
    filter_upwards [hExceptional'] with β hβ
    by_cases hRange : ∃ hβ : β ∈ (F.D.slice β).betaRange, True
    · let hβ₀ : β ∈ (F.D.slice β).betaRange := Classical.choose hRange
      obtain ⟨k, hk⟩ := hβ hβ₀
      refine ⟨max k Nexc, ?_⟩
      intro hβ' Nseed hSeed x
      have hEq : hβ' = hβ₀ := Subsingleton.elim _ _
      subst hβ'
      have hkSeed : max N k ≤ Nseed :=
        (max_le_max le_rfl (le_max_left k Nexc)).trans hSeed
      have hNexcSeed : Nexc ≤ Nseed :=
        (le_trans (le_max_right k Nexc)
          (le_max_right N (max k Nexc))).trans hSeed
      have hAtPressure := hk Nseed hkSeed x
      have hProfile := s8ExceptionalReceiverProfile_mono_eta
        hEtaLePressure hAtPressure.1
      have hSeed' : (4 * rateValue^2 * (S.s.val / 2)) /
          (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ) :=
        hNexc.trans (by exact_mod_cast hNexcSeed)
      have hReserve := selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
        S Nseed hEtaPos hRateValue.le hSeed' β x
      simpa only [η, Ksize, Abar, rateValue] using ⟨hProfile, hReserve⟩
    · refine ⟨0, ?_⟩
      intro hβ' Nseed hSeed x
      exact (hRange ⟨hβ', trivial⟩).elim
  let Npin : ℝ → ℕ := fun β =>
    if h : ∃ k : ℕ, NpinFloor β k then Classical.choose h else 0
  let Nsite : ℝ → ℕ := fun β => max (Ncarrier β) (Npin β)
  have hPinAt : ∀ᶠ β : ℝ in atTop, NpinFloor β (Npin β) := by
    filter_upwards [hExceptionalFloor] with β hβ
    dsimp [Npin]
    rw [dite_eq_left hβ]
    exact Classical.choose_spec ⟨Classical.choose hβ, hβ.choose_spec⟩
  have hInputs : ∀ᶠ β : ℝ in atTop,
      ∀ Nseed : ℕ, max N (Nsite β) ≤ Nseed →
        ∀ x : S8ReceiverTuple S Nseed β,
          S8SelectedOmissionProfileInputs S β η rateValue Kroot Ksize Abar tRoot
            (s8DatumOfTuple S x).toPhysicalDatum := by
    filter_upwards [hCarrierProfile, hPinAt] with β hCarrierβ hPinβ
    intro Nseed hNseed x
    have hNcarrier : max N (Ncarrier β) ≤ Nseed := by
      exact (max_le_max le_rfl (le_max_left (Ncarrier β) (Npin β))).trans hNseed
    have hNpin : max N (Npin β) ≤ Nseed := by
      exact (max_le_max le_rfl (le_max_right (Ncarrier β) (Npin β))).trans hNseed
    have hCarrierHere := hCarrierβ Nseed hNcarrier x
    have hPinHere := hPinβ x.p.hβ Nseed hNpin x
    rcases hPinHere with ⟨hExceptionalProfile, hExceptionalReserve⟩
    let d := s8DatumOfTuple S x
    rcases s8SelectedOmissionReserveControls_of_diagonalAt
        S p C.extBound hGuards hDiagonalAtC d with
      ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
        hInverse, hShellLong, hShellDiag, hsOne, hκ₀, hκ₁,
        hCoeffZero, hCoeffOne, hSmall, hRadius, hColumnRaw⟩
    have hColumn : uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar :=
      hColumnRaw
    have hLongReserve := s8SelectedOmissionLongReserve_of_receiver S x
      (min_le_right (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val)))
    have hSizeProfile : S8ExceptionalReceiverProfile S β Nseed η Abar tRoot
        Ksize (coefficientRgMovingScale S.Cd.val S.cd.val β) x :=
      hExceptionalProfile
    have hLongReserve' :
        Real.exp (-((S.κ.val * Real.sqrt (48 * S.H.val ^ 2)) *
          Real.sqrt ((S.s.val / 2) * (vacuumTreeSystole d.toPhysicalDatum.T / 4)))) ≤
        Real.exp (-rateValue * Real.sqrt
          ((d.toPhysicalDatum.T.scale : ℝ) * (S.s.val / 2))) := by
      simpa only [d] using hLongReserve
    have hExceptionalReserve' :
        Real.exp (-(η / 2) *
          ((F.D.slice β).cstar * (d.toPhysicalDatum.T.scale : ℝ))) ≤
        Real.exp (-rateValue * Real.sqrt
          ((d.toPhysicalDatum.T.scale : ℝ) * (S.s.val / 2))) := by
      dsimp only [S8ExceptionalReceiverReserve, d] at hExceptionalReserve
      convert hExceptionalReserve using 1 <;> congr 1 <;> ring
    unfold S8SelectedOmissionProfileInputs
    exact ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
      hInverse, hShellLong, hShellDiag, hsOne, hCoeffZero,
      hCoeffOne, hSmall, hRadius, hColumn, hCarrierHere, hSizeProfile,
      hLongReserve', hExceptionalReserve'⟩
  refine ⟨rate, budget, s8SelectedOmissionProfileAtReserves_of_uniformInputs
    S N p lo hlo hStopped rate budget Nsite Kroot Ksize Abar tRoot
    hKroot hKsize hAbar htRoot hProfileRatio ?_ hInputs⟩
  change budgetReal ≤ budgetReal
  exact le_rfl

end TiltedIsing.Impl.RG.Packet3

namespace TiltedIsing.Impl.RG.Weak51

open Packet3
open TiltedIsing.Impl.Reference.GMT17Printed

/-- Supply the compact S-8 omission callback on the selected stopped contracts. -/
theorem packetFiveCompactS8Omission_of_carrierClosedMass
    (F : Family) (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput) :
    PacketFiveCompactS8Omission F hL hP := by
  intro W _hW S p N lo hlo hGuards hStopped _hRatio hA hReceive hSite hLongCaps _hFamilyMass
  exact s8SelectedOmissionProfileAtReserves_of_carrierClosedMass S p N lo hlo
    hGuards hStopped hReceive hSite hLongCaps hA

/-- The stopped exact-chart producer from inputs, using the
carrier-closed omission estimates on each compact selection. -/
theorem packet10_stoppedProducersOn_exactChart_of_approvedInputs
    (F : Family) (hF : Admissible F) (sites : ℕ ≃ HexCoord)
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hbulk : WeightedBulkLocalStatisticsInput) (hB : BrouwerFixedPointInput)
    (hPrinted : GMT17Proposition10Input) (hksw : KSWDraft.Theorem1Statement) :
    ∃ D : Packet10SectorLawStoppedProducerInputsOn F,
      D.weights = s8PreparedWeightSet_exactChart F hF ∧ Nonempty D.weights.weights :=
  packet10_stoppedProducersOn_exactChart_of_compactOmission
    F hF sites hL hP hbulk hB hPrinted hksw (packetFiveCompactS8Omission_of_carrierClosedMass F hL hP)

#check packet10_stoppedProducersOn_exactChart_of_approvedInputs

end TiltedIsing.Impl.RG.Weak51
