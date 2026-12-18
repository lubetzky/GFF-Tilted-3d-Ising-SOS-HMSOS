-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminal
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceWordBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSignedMember
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGuards
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import all TiltedIsing.Impl.Transfer.LastModeMovingInitialLog
import all TiltedIsing.Impl.Transfer.LastModeMovingCoefficientAssembly
import Mathlib.Tactic

/-! # Identification with the native empty-source witness -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local instance nativeSourceWitnessTopRing : IsTopologicalRing (Algebra 2) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra 2) inferInstance

/-- The raw transfer factor times the zero-source augmentation is the
provider's signed prefactor. This uses the explicit scalar formula, which
still identifies the factor when the empty-source Berezin value vanishes. -/
theorem physicalT3_sourcePrefactor_eq_of_signedVacuum
    {ι : Type*} [Fintype ι] (jet : ι → ℂ) (hJet : ∀ i, jet i ≠ 0)
    {raw aug phase field det kinetic ℓ volume Δ : ℂ}
    (hRaw : raw = phase * field * det * Complex.exp kinetic)
    (hAug : aug = (∏ i, jet i) * Complex.exp ℓ) :
    raw * aug = phase * Complex.exp (volume * Δ) * field * det *
      Complex.exp ((∑ i, Complex.log (jet i)) + ℓ + kinetic - volume * Δ) := by
  rw [hRaw, hAug]
  have hProd : (∏ i, jet i) = Complex.exp (∑ i, Complex.log (jet i)) := by
    rw [Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Complex.exp_log (hJet i)).symm
  rw [hProd, show (∑ i, Complex.log (jet i)) + ℓ + kinetic - volume * Δ =
    ((∑ i, Complex.log (jet i)) + ℓ + kinetic) + (-(volume * Δ)) by ring]
  rw [Complex.exp_add, Complex.exp_add, Complex.exp_add, Complex.exp_neg]
  field_simp [Complex.exp_ne_zero]

/-- Apply the empty-source prefactor bound to the sourced transfer factor
before any Berezin functional is evaluated. -/
theorem physicalT3_sourcePrefactorBound_of_emptySourceWitness
    {T : RGTorusShape} {y : Fin 3 → ℂ} {D : FourierTorus → ℂ} {Δ Z₀ : ℂ} {ρ Cdet : ℝ}
    (data : WitnessLastModeZeroSource T y D Δ Z₀ ρ) (hCdet : 0 < Cdet)
    {raw aug : ℂ} (hSame : raw * aug = data.prefactor)
    (hDet :
      let det := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        D data.plusMode data.minusMode
      let scale := (T.scale : ℝ)^2 * Real.exp (rgTorusVolume T * dispersionPressure D)
      Cdet⁻¹ * scale ≤ ‖det‖ ∧ ‖det‖ ≤ Cdet * scale) :
    PhysicalT3NativePrefactorBound T D Δ (raw * aug) (Cdet * Real.exp ρ) := by
  rw [hSame]
  exact physicalT3_nativePrefactorBound_of_witness data hCdet hDet.1 hDet.2

/-- The provider's even connected action gives the canonical stopped
logarithm of the empty-source array. -/
theorem physicalT3_sourceStoppedAction_eq_of_emptySourceExp
    {W₀ H : Algebra 2} (hEven : GrassmannEven H) (hScalar : grassmannScalarPart 2 H = 0)
    (hExp : (grassmannScalarPart 2 W₀)⁻¹ • W₀ = NormedSpace.exp H) :
    physicalT3SourceStoppedAction W₀ = H := by
  have hn : IsNilpotent H := ⟨_, grassmannEven_zeroScalar_pow H hEven hScalar⟩
  let rat : NormedAlgebra ℚ (Algebra 2) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [physicalT3SourceStoppedAction, hExp, lastMode_exp_eq_nilpotent H hn]
  exact finiteVolumeConnectedInteraction_nilpotentExp H hn

/-- The two bare coefficients and the total interaction correction give a
uniform norm bound for the empty-source stopped action used in the comparison. -/
theorem physicalT3_sourceStoppedAction_bound_of_emptySourceReadout
    {W₀ : Algebra 2} {aPlus aMinus uPlus uMinus v : ℂ} {A S : ℝ}
    (hPlus : ‖aPlus‖ ≤ A) (hMinus : ‖aMinus‖ ≤ A)
    (hCorrections : ‖uPlus‖ + ‖uMinus‖ + ‖v‖ ≤ S)
    (hReadout : (grassmannScalarPart 2 W₀)⁻¹ • W₀ = NormedSpace.exp
      ((aPlus + uPlus) • pair 0 0 + (aMinus + uMinus) • pair 1 1 + v • (pair 0 0 * pair 1 1))) :
    ‖physicalT3SourceStoppedAction W₀‖ ≤
      max ‖pair (n := 2) 0 0‖ (max ‖pair (n := 2) 1 1‖ ‖pair (n := 2) 0 0 * pair 1 1‖) *
        (2 * A + S) := by
  rw [physicalT3_sourceStoppedAction_eq_of_emptySourceExp
    (lastMode_pairs_even _ _ _) (lastMode_pairs_scalar _ _ _) hReadout]
  let C := max ‖pair (n := 2) 0 0‖
    (max ‖pair (n := 2) 1 1‖ ‖pair (n := 2) 0 0 * pair 1 1‖)
  have hC : 0 ≤ C := (norm_nonneg _).trans (le_max_left _ _)
  change _ ≤ C * (2 * A + S)
  calc
    _ ≤ ‖(aPlus + uPlus) • pair (n := 2) 0 0‖ + ‖(aMinus + uMinus) • pair (n := 2) 1 1‖ +
        ‖v • (pair (n := 2) 0 0 * pair 1 1)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖aPlus + uPlus‖ * ‖pair (n := 2) 0 0‖ + ‖aMinus + uMinus‖ * ‖pair (n := 2) 1 1‖ +
        ‖v‖ * ‖pair (n := 2) 0 0 * pair 1 1‖ :=
      add_le_add (add_le_add
        ((FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le _ _)
        ((FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le _ _))
        ((FirstSourceGaussianBanach.externalAlgebra 2).norm_smul_le _ _)
    _ ≤ ‖aPlus + uPlus‖ * C + ‖aMinus + uMinus‖ * C + ‖v‖ * C :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _)) (norm_nonneg _)))
        (mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _)) (norm_nonneg _))
    _ = C * (‖aPlus + uPlus‖ + ‖aMinus + uMinus‖ + ‖v‖) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hC
      linarith [norm_add_le aPlus uPlus, norm_add_le aMinus uMinus]

/-- The sourced unnormalized native stop of the matched packet has the
inverse physical Fourier Jacobian as its phase. The unselected guards
come from the exact zero set and the common cold quartic budget.
The two wave-function factors cancel even when a selected symbol is
zero. The only determinant guard is on the deleted product. -/
theorem physicalT3_rgBerezin_source_eq_signedNativeStop_on_member_of_quarticBound
    (support : ℝ) (hsupport : 0 < support) :
    ∃ cap e₀ : ℝ, 0 < cap ∧ 0 < e₀ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ cap →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let O := P.O i y
        let A := movingNativeChart O
        let setup := sourceFastSetup (P.fast i) y
        let D := rgDressedFourierDispersion setup
        let p w := rgFourierProjection (A.shell.p w)
        (∀ k, D k = 0 ↔ k = p 0 ∨ k = p 1) →
        ∀ (V : JetKernel A.shell.p)
          (u : (j : ℕ) → KernelState (physicalKernelChart A false) j),
        PhysicalT3ReferenceHistory A V u →
        ∀ e : ℝ, 0 ≤ e → e ≤ e₀ →
        (∀ j, ‖((u j).1 (Fin.last j)).1.2.2‖ ≤ e) →
        ∀ (H : ℝ), 0 < H →
        ∀ {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
          (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
          {T : RGTorusShape} (hT : T ∈ F.tori),
        rgTorusShapeNorm T ≤ H →
        ∀ (G : CoefficientRgSampledPhysicalGrid T) (hy : IsUnitTwist G.twist)
          (frame : LastModeMovingCoordinates T G.twist)
          (r : ℝ) (selected : Fin 2 → Fin G.modes) (J : ℕ) (lo hi : ℝ),
        sourceFastSetup frame.family frame.member = setup →
        r ≠ 0 → PhysicalT3TerminalGeometry G A u selected J lo hi →
        let mode w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
        let Dt := deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
          D (mode 0) (mode 1)
        Dt ≠ 0 →
        let z j := KernelChart.z (u j).1
        let Z := criticalComplexCumulativeNormalization z
        let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
        let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
          physicalT3NativeSelectedKineticResidual G A z Z J selected
        ZJ ≠ 0 ∧ (ZJ^2)⁻¹ * (ZJ / (T.scale : ℂ))^2 = ((T.scale : ℂ)^2)⁻¹ ∧
          ∀ (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E),
          let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites E X
          rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1
              (torusFirstStepProjectSources T E X) =
            (torusFirstStepConvolutionFourierJacobian T G.twist)⁻¹ *
              (ZJ^2)⁻¹ * (ZJ / (T.scale : ℂ))^2 * Dt * Complex.exp kinetic *
              berezin 2 (physicalT3NativeStoppedPolynomial G A u J selected UV) := by
  obtain ⟨capRatio, e₀, C, hcapRatio, he₀, _, hRatio⟩ :=
    physicalT3_nativeReferenceRatio_le_of_quarticBound support hsupport
  obtain ⟨capGuard, hcapGuard, hGuard⟩ :=
    physicalT3_nativeUnselectedGuards_of_zeroSet_and_ratios support hsupport
  refine ⟨min capRatio capGuard, e₀, lt_min hcapRatio hcapGuard, he₀, ?_⟩
  intro W s b P hs i y O A setup D p hZero V u hHistory e he he₀ hQuartic
    H hH Ξ _ F β hβ ξ hξ T hT hShape G hy frame r selected J lo hi hSetup hr hGeo mode Dt hDt
    z Z ZJ kinetic
  have hz (j : ℕ) : ‖z j‖ ≤ 1 / 4 :=
    ((hRatio W s b P (hs.trans (min_le_left _ _)) i y V u hHistory e he he₀ hQuartic j).2.trans
      (by norm_num)).le
  have hChart := P.chart i y
  have hp : O.shell.p = physicalDispersionPointCoordinates (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact hChart.2.1
  have hχ : adaptedInfraredCutoff O 0 =
      physicalDispersionAdaptedCutoff (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact physicalTorusUVOuterCutoff_eq_of_physicalChart (P.fast i) y O hChart
  have hD : O.shell.D = physicalDressedDispersion (sourceFastSetup frame.family frame.member) := by
    rw [hSetup]
    exact funext hChart.2.2.1
  have hweight : (P.cut i).cutoff.weights = i.val := by rw [P.cut_eq i]; rfl
  have hbare : (sourceFastSetup frame.family frame.member).mu =
      kasteleynSymbol (P.cut i).cutoff.weights := by
    rw [hSetup, hweight]
    funext q
    exact kasteleynBareDispersion_plane i.val q
  have hplateau k (hk : physicalDispersionCutoff (sourceFastSetup frame.family frame.member) k ≠ 0) :
      firstStepFamilyPeriodicExternal (P.cut i).cutoff.weights (P.cut i).profile.toFun
        (2 * (P.cut i).cutoff.d.val) k = 1 := by
    rw [hSetup] at hk
    exact physicalT3_nativeExteriorPlateau_on_member P i y k hk
  have hDet : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T G.twist)
      (rgDressedFourierDispersion (sourceFastSetup frame.family frame.member)) (mode 0) (mode 1) ≠ 0 := by
    rw [hSetup]
    exact hDt
  obtain ⟨hDen, hSmall, _⟩ := hGuard W s b P (hs.trans (min_le_right _ _)) i y hZero
    V u hHistory hz H hH hShape G selected J lo hi hGeo
  have hZ (j : ℕ) : Z j ≠ 0 := by
    induction j with
    | zero => simp [Z, criticalComplexCumulativeNormalization]
    | succ j ih =>
      have hζ : 1 + z (j+1) ≠ 0 :=
        norm_pos_iff.mp (by linarith [norm_one_add_ge (x := z (j+1)), hz (j+1)])
      change criticalComplexCumulativeNormalization z (j+1) ≠ 0
      rw [criticalComplexCumulativeNormalization]
      exact mul_ne_zero ih hζ
  have hZJ : ZJ ≠ 0 := by
    change criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J ≠ 0
    rw [hHistory.scalar_normalization J J le_rfl]
    exact hZ J
  refine ⟨hZJ, physicalT3_nativeFieldJacobian_cancel_of_nonzero hZJ, ?_⟩
  intro E X UV
  have hRaw := physicalT3_rgBerezin_source_eq_signedNativeStop_of_geometry F β hβ ξ hξ hT
    G hy frame O (P.cut i) r hr E X hHistory hGeo hp hχ hD hbare hplateau hDet
      (fun j _ => hz j) hDen hSmall
  rw [hweight, hSetup] at hRaw
  exact hRaw

end

end TiltedIsing.Impl.RG.Packet3
