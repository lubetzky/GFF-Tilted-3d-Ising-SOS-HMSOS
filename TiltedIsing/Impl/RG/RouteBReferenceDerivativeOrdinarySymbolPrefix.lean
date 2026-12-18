-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceDerivativeOrdinaryContacts
import TiltedIsing.Impl.RG.RouteBReferenceBulkSupport
import TiltedIsing.Impl.RG.RouteBReferenceBulkReceivingFinite
import all TiltedIsing.Impl.RG.RouteBReferenceCompactDiagonalZero
import TiltedIsing.Impl.Reference.W4BulkFlavorNeutral
import TiltedIsing.Impl.Reference.NativeColumnCarry
import TiltedIsing.Impl.Reference.NativeSeedTransfer

/-! # Sampled ordinary symbols along the derivative-labelled prefix -/

public section

open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3

/-- The one-step ordinary symbol theorem propagates the initial invariant
on the derivative-labelled track, giving both the incoming and untrimmed
symbols at every depth at the same plane and lattice weights. -/
theorem packet9RouteB_derivativeOrdinarySymbols_of_seed_and_activity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (ν : ℂ → OrdinaryEndpoint) (v : NativePositionWords packet9RouteBDerivativeSeedBase.2),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let base := packet9RouteBDerivativeSeedBase
      let L k := (nativePositionTrackLabels base k).2
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let G := sourceRGIntegration D (criticalComplexShells D z true)
      let B := bulk D ν g
      let K j := G.integration j (B j)
      let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
      let Inv k := PlaneLeafSymbolInv D ((L k).degree 0) ((L k).colors 0) ((L k).directions 0)
        (Y k 0) k c (B k)
      ∀ {κ A κK ρK c₁ cΓ : ℝ}, 0 < κ → κ ≤ κ₀ →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        0 < κK → 0 < ρK → (2 : ℝ) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρK) ≤ 1 →
        (∀ j, ‖z j‖ ≤ 1/2) →
        (∀ j, let ζ := nativeDivisor D g (j+1); ζ ≠ 0 ∧ ‖ζ⁻¹‖ ≤ 2) →
        (∀ j,
          let E := nativeJetPlaneFamilyMass (m := 0)
            ((L j).degree 0) κ A (R j) (R j) ((L j).directions 0) (Y j 0)
          E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
        (∀ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D z true j))
          κK (infraredScale D.shell j) c₁ cΓ)) →
        (∀ j, (B j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          (B j).FiniteAt κK ρK (infraredScale D.shell j) ∧
          (c₁ / cΓ) * ((B j).normAt κK ρK (infraredScale D.shell j)).toReal ≤ 1 ∧
          (B j).ReferenceFlavorNeutral) →
        (∀ j, let t := infraredScale D.shell (j+1)
          let ζ := nativeDivisor D g (j+1)
          (K j).FiniteAt κK ρK t ∧ ((K j).normalize ζ).FiniteAt κK ρK t ∧
            (((K j).normalize ζ).trim D.shell (j+1)).FiniteAt κK ρK t) →
        (∀ j l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) →
        Inv 0 →
        ∀ j, Inv j ∧
          PlaneLeafSymbolInv D
            (nativePositionOrdinaryUntrimmedDegree ((L j).degree 0) ((L j).colors 0))
            (nativePositionOrdinaryUntrimmedColors ((L j).degree 0) ((L j).colors 0))
            (nativePositionOrdinaryUntrimmedDirections ((L j).degree 0) ((L j).colors 0)
              ((L j).directions 0))
            (nativePositionOrdinaryUntrimmedRows ((L j).degree 0) ((L j).colors 0) D g j
              ((L j).directions 0) (Y j 0)) j c (K j) := by
  obtain ⟨θ,Γ,κ₀,a,hθ,hΓ,hκ₀,ha,hStep⟩ :=
    packet9RouteB_derivativeOrdinarySymbol_succ_of_activity P
  refine ⟨θ,Γ,κ₀,a,hθ,hΓ,hκ₀,ha,?_⟩
  intro i g ν v D z base L Y R sampling G B K c Inv κ A κK ρK c₁ cΓ
    hκ hCap hA hCarry hGram hκK hρK hReserve hz hDiv hAct hShell hIn hOut hNeutral hSeed
  have step (j : ℕ) (h : Inv j) :=
    hStep i g j ν v hκ hCap hA hCarry hGram hκK hρK hReserve
      (hz j) (hDiv j).1 (hDiv j).2 (hAct j) (hShell j).some
      (hIn j).1 (hIn j).2.1 (hIn j).2.2.1 (hIn j).2.2.2
      (hOut j).1 (hOut j).2.1 (hOut j).2.2 (hNeutral j) h
  have incoming (j : ℕ) : Inv j := by
    induction j with
    | zero => exact hSeed
    | succ j ih => exact (step j ih).2
  exact fun j => ⟨incoming j, (step j (incoming j)).1⟩

/-- The compact sampled bulk bounds supply the lattice prices and support
for the ordinary symbol prefix on the derivative-labelled plane track. -/
theorem packet9RouteB_derivativeOrdinarySymbols_of_seed_and_compactBounds
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember W support s b) :
    ∃ θ Γ κ₀ a : ℝ, 0 < θ ∧ 1 ≤ Γ ∧ 0 < κ₀ ∧ 0 < a ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ)
      (v : NativePositionWords packet9RouteBDerivativeSeedBase.2) (C : JetFlowConstants),
      let D := packet7C3SelectedChart P i
      let z := nativeStepRatio D g
      let base := packet9RouteBDerivativeSeedBase
      let L k := (nativePositionTrackLabels base k).2
      let Y := nativePositionPlaneTrack base D g 1 0 v
      let R (k : ℕ) := ((2 : ℝ)^k)⁻¹
      let B := bulk D (selectedOrdinaryUVEndpoint P i) g
      let c (n : ℕ) := (packet7C3SeedPhysicalFactor D n : ℂ)
      let _ : JetSamplingKernel := jetF54SamplingKernel D
      let K j := (sourceRGIntegration D (criticalComplexShells D z true)).integration j (B j)
      let Inv k := PlaneLeafSymbolInv D ((L k).degree 0) ((L k).colors 0) ((L k).directions 0)
        (Y k 0) k c (B k)
      ∀ {κ A : ℝ}, 0 < κ → κ ≤ κ₀ →
        a + 4 * Real.sqrt Γ ≤ A → a + A/4 ≤ A → Γ ≤ (A/4)^2 →
        50 * Real.sqrt C.cΓ ≤ C.ρ →
        (∀ j, let σ := infraredScale D.shell j
          ‖z j‖ ≤ 1/201 ∧ SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) ∧
          (B j).FiniteAt C.κ C.ρ σ ∧ (C.c₁/C.cΓ) * ((B j).normAt C.κ C.ρ σ).toReal ≤ 1/2) →
        (packet7C3SampledOrdinarySeed D (selectedOrdinaryUVEndpoint P i g) (1 + z 0)).ExactMomentumSupport
          (jetEnlargedSamplingRadius D 0) →
        (∀ j,
          let E := nativeJetPlaneFamilyMass (m := 0)
            ((L j).degree 0) κ A (R j) (R j) ((L j).directions 0) (Y j 0)
          E < ⊤ ∧ ENNReal.ofReal θ * E ≤ 1/2) →
        (∀ j l, PlaneFlavourNeutral D ((L j).colors 0 l) ∨ Y j 0 l = 0) →
        Inv 0 → ∀ j, Inv j ∧
          (B j).ExactMomentumSupport (jetEnlargedSamplingRadius D j) ∧
          let t := infraredScale D.shell (j+1)
          let ζ := nativeDivisor D g (j+1)
          (K j).FiniteAt C.κ C.ρ t ∧ ((K j).normalize ζ).FiniteAt C.κ C.ρ t ∧
            (((K j).normalize ζ).trim D.shell (j+1)).FiniteAt C.κ C.ρ t := by
  obtain ⟨θ,Γ,κ₀,a,hθ,hΓ,hκ₀,ha,hPrefix⟩ :=
    packet9RouteB_derivativeOrdinarySymbols_of_seed_and_activity P
  refine ⟨θ,Γ,κ₀,a,hθ,hΓ,hκ₀,ha,?_⟩
  intro i g v C D z base L Y R B c sampling K Inv κ A
    hκ hCap hA hCarry hΓA hGram hBounds hSeed hAct hNeutral hZero
  have hρ : 0 < C.ρ := zero_lt_one.trans_le C.rho_ge_one
  obtain ⟨_, hSharp⟩ := compactDiagonal_gramReserves hρ hGram
  have hReserve : (2 : ℝ)^(-(1/2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    simpa only [norm_one, mul_one] using hSharp (1 : ℂ) (by simp)
  have hz (j : ℕ) : ‖z j‖ ≤ 1/201 := (hBounds j).1
  have hShell (j : ℕ) := (hBounds j).2.1.1.2
  have hFin (j : ℕ) := (hBounds j).2.2.1
  have hSmall (j : ℕ) := (hBounds j).2.2.2.trans (show (1/2 : ℝ) ≤ 1 by norm_num)
  let q := C.c₁ / C.cΓ
  have hq : 0 < q := div_pos C.c₁_pos C.cΓ_pos
  let x := (1/2)/q
  have hx : 0 ≤ x := div_nonneg (by norm_num) hq.le
  have hqx : q*x ≤ 1 := by
    dsimp only [x]
    rw [mul_comm, div_mul_cancel₀ _ hq.ne']
    norm_num
  have hNorm (j : ℕ) : (B j).normAt C.κ C.ρ (infraredScale D.shell j) ≤ ENNReal.ofReal x := by
    rw [← ENNReal.ofReal_toReal (hFin j).ne]
    apply ENNReal.ofReal_le_ofReal
    exact (le_div_iff₀ hq).mpr (by rw [mul_comm]; exact (hBounds j).2.2.2)
  have hExact (j : ℕ) := (routeB_bulk_exactMomentumSupport_of_shellBounds D
    (selectedOrdinaryUVEndpoint P i) g C.κ_pos hρ hx hqx hSeed hz hSharp hShell hNorm j).1
  have hOut (j : ℕ) := routeB_bulk_integration_finiteAt_succ_of_bounds D
    (selectedOrdinaryUVEndpoint P i) g j C.κ C.ρ C.c₁ C.cΓ C.κ_pos hρ C.c₁_pos C.cΓ_pos
    ((hz (j+1)).trans (by norm_num)) hSharp (hShell j).some (hFin j) (hFin (j+1)) (hSmall j)
  have hDiv (j : ℕ) : nativeDivisor D g (j+1) ≠ 0 ∧ ‖(nativeDivisor D g (j+1))⁻¹‖ ≤ 2 := by
    have hsmall : ‖nativeStepRatio D g (j+1)‖ ≤ 1/2 := (hz (j+1)).trans (by norm_num)
    exact ⟨nativeDivisor_ne_zero_of_stepRatio_le D g (j+1) hsmall,
      (nativeDivisor_inv_norm_le_of_smallStepRatio D g (j+1) (hz (j+1))).trans (by norm_num)⟩
  intro j
  refine ⟨?_, hExact j, hOut j⟩
  exact (hPrefix i g (selectedOrdinaryUVEndpoint P i) v hκ hCap hA hCarry hΓA C.κ_pos hρ hReserve
    (fun k => (hz k).trans (by norm_num)) hDiv hAct hShell
    (fun k => ⟨hExact k,hFin k,hSmall k,bulk_selectedOrdinaryUVEndpoint_referenceFlavorNeutral P i g k⟩)
    hOut hNeutral hZero j).1

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
