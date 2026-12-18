-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersAtomicInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionLongNativeSelectionInputs
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVSectionSelectedOmissionProfileAtReserves
import Mathlib.Tactic

/-! # Omission callback with the mixed-scale exceptional profile -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
open scoped ENNReal NNReal

/-- Combine the exceptional profile at its actual scales with the carrier on the same chart.
The compensated receiving exponent and its torus floor are supplied by the stopped preflight. -/
theorem packet10RemergeY102Inputs_of_mixedScaleExceptional
    (hL : FreeLiquidLawExistenceInput) (hP : HoneycombTorusParitySignInput)
    (hExceptional : Packet10AtomicExceptional) : Packet10RemergeY102Inputs hL hP := by
  intro F hF S p N lo hlo hGuards hStopped _hRatio hA hReceive hSite hLongCaps _hFamilyMass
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
  let rate : P188.Pos := ⟨rateValue, hRateValue⟩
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
  let Ksize : ℝ := 2 * C.legBound * C.Bsite / Abar
  have hKsize : 0 ≤ Ksize := by
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) C.hLegBound) C.hBsite.le)
      hAbar.le
  have hDiagonalAtC : S8SelectedLongNativeCapsDiagonalAt S p.val C.extBound :=
    hCext.symm ▸ hDiagonalAt
  have hExtMass : S.P.C.externalMass ≤ C.extBound := by
    obtain ⟨_, _, _, _, _, _, hExtMass, _⟩ := hDiagonalAtC
    exact hExtMass
  have hExceptional' := hExceptional S p N lo hlo C hExtMass hRateValue.le
  let Nexc : ℕ := ⌈(4 * rateValue^2 * (S.s.val / 2)) / (η^2 * F.D.cstar^2)⌉₊
  have hNexc : (4 * rateValue^2 * (S.s.val / 2)) / (η^2 * F.D.cstar^2) ≤ (Nexc : ℝ) :=
    Nat.le_ceil _
  let q : ℝ := (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot)
  have hq : q = (S.ρ * Real.sqrt (S.s.val / 2)) * (Abar / tRoot) := rfl
  have hq0 : 0 ≤ q := by dsimp [q]; positivity [S.rho]
  have hq1 : q < 1 := by simpa only [q, hq] using hProfileRatio
  have hqDen : 0 < 1 - q := by linarith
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
    by_cases hRange : β ∈ (F.D.slice β).betaRange
    · obtain ⟨k, hk⟩ := hβ hRange
      refine ⟨max k Nexc, fun _ Nseed hSeed x => ?_⟩
      have hkSeed : max N k ≤ Nseed :=
        (max_le_max le_rfl (le_max_left k Nexc)).trans hSeed
      have hNexcSeed : Nexc ≤ Nseed :=
        (le_trans (le_max_right k Nexc) (le_max_right N (max k Nexc))).trans hSeed
      have hProfile := s8ExceptionalReceiverProfile_mono_eta hEtaLePressure
        (hk Nseed hkSeed x).1
      have hSeed' : (4 * rateValue^2 * (S.s.val / 2)) /
          (η^2 * F.D.cstar^2) ≤ (Nseed : ℝ) :=
        hNexc.trans (by exact_mod_cast hNexcSeed)
      have hReserve := selectedOmissionExceptionalReserve_pointwise_of_scaleFloor
        S Nseed hEtaPos hRateValue.le hSeed' β x
      rw [htRootEq]
      exact ⟨hProfile, hReserve⟩
    · exact ⟨0, fun hb => (hRange hb).elim⟩
  let Npin : ℝ → ℕ := fun β =>
    if h : ∃ k : ℕ, NpinFloor β k then Classical.choose h else 0
  let Nsite : ℝ → ℕ := fun β => max (Ncarrier β) (Npin β)
  have hPinAt : ∀ᶠ β : ℝ in atTop, NpinFloor β (Npin β) := by
    filter_upwards [hExceptionalFloor] with β hβ
    dsimp [Npin]
    rw [dite_eq_left ⟨Classical.choose hβ, hβ.choose_spec⟩]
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
        S p extBound hGuards hDiagonalAt d with
      ⟨R, κ', s', Cint, Cgram, κ, s, c₁, cΓ, κ₀, κ₁,
        hInverse, hShellLong, hShellDiag, hsOne, hκ₀, hκ₁,
        hCoeffZero, hCoeffOne, hSmall, hRadius, hColumnRaw⟩
    have hColumn : uvExternalL1 d.T (S.P.cut d.i) d.G.twist *
        uvReceivingColumnConst c₁ s κ₀ κ₁ ≤ Abar := by
      calc
        _ ≤ 3 * extBound := hColumnRaw
        _ = Abar := by
          dsimp [Abar]
          rw [hCext]
    have hLongReserve := s8SelectedOmissionLongReserve_of_receiver S x
      (min_le_right (p.val / 4) (S.κ.val * Real.sqrt (2 * S.H.val)))
    have hRateBound : rateValue ≤ S.κ.val * Real.sqrt (2 * S.H.val) := by
      dsimp [rateValue]
      exact min_le_right _ _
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
      hCoeffOne, hSmall, hRadius, hColumn, hCarrierHere, hExceptionalProfile,
      hLongReserve', hExceptionalReserve'⟩
  refine ⟨Nsite, rate, budget, Kroot, Ksize, Abar, tRoot,
    hKroot, hKsize, hAbar, htRoot, hProfileRatio, ?_, hInputs⟩
  change budgetReal ≤ budgetReal
  exact le_rfl

end TiltedIsing.Impl.RG.Weak51
