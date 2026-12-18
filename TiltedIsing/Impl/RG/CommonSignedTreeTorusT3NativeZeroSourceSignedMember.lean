-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSignedRaw
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceCausalRatio
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGuards
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceScalar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVChartReserve
import TiltedIsing.Impl.RG.FirstStepFamilyMovingData
import Mathlib.Tactic

/-! # The signed unnormalized native stop on the supplied packet -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Dimers Grassmann Lozenge Transfer Weak51

noncomputable section

/-- The packet's static exterior profile is one on the entire support
of its moving physical cutoff, including its periodic translates. -/
theorem physicalT3_nativeExteriorPlateau_on_member
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (y : DressedSourceParameter s.val b) (k : ℝ × ℝ)
    (hk : physicalDispersionCutoff (sourceFastSetup (P.fast i) y) k ≠ 0) :
    firstStepFamilyPeriodicExternal (P.cut i).cutoff.weights (P.cut i).profile.toFun
      (2 * (P.cut i).cutoff.d.val) k = 1 := by
  obtain ⟨t, m, n, hk', ht⟩ := firstStepFamilyMoving_support_lift (P.fast i) y k hk
  have hscale : firstStepFamilyMovingSupportConstant (P.fast i).source * (P.fast i).s₀.val = P.d :=
    ((congrArg (· * s.val) (P.support_eq i)).trans P.d_eq.symm)
  rw [hscale] at ht
  have hchart : (P.fast i).source.chart = kasteleynFamilyChart i.val := rfl
  have hp : Complex.equivRealProd ((P.fast i).source.chart.p 0) = liquidRootPlus i.val := by
    simp [hchart, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  have hm : Complex.equivRealProd ((P.fast i).source.chart.p 1) = liquidRootMinus i.val := by
    simp [hchart, kasteleynFamilyChart, kasteleynFamilyPoint, physicalPlaneToComplex, Complex.equivRealProd]
  rw [hp, hm] at ht
  have ht' : ‖t - liquidRootPlus i.val‖ ≤ 2 * P.d ∨ ‖t - liquidRootMinus i.val‖ ≤ 2 * P.d :=
    ht.imp (fun h => by linarith [P.d_pos]) (fun h => by linarith [P.d_pos])
  rw [P.cut_eq i, P.profile_eq i, hk']
  change firstStepFamilyPeriodicExternal i.val firstParametersProfile.toFun (2 * P.d) _ = 1
  exact firstStepFamilyPeriodicExternal_one_of_lift i.val
    firstParametersProfile.support firstParametersProfile.plateau
    (by positivity [P.d_pos]) (P.small i) (by linarith [P.sep i]) t m n ht'

/-- The actual unnormalized native stop of the matched packet has the
inverse physical Fourier Jacobian as its phase. The unselected guards
come from the exact zero set and the common cold quartic budget.
The two wave-function factors cancel even when a selected symbol is
zero. The only determinant guard is on the deleted product. -/
theorem physicalT3_rgBerezin_zero_eq_signedNativeStop_on_member_of_quarticBound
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
        let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G frame O (P.cut i) r G.sites
          (∅ : Finset CoefficientRgEdge) 0
        let z j := KernelChart.z (u j).1
        let Z := criticalComplexCumulativeNormalization z
        let ZJ := criticalComplexCumulativeNormalization (physicalShellRatio (u J).1) J
        let kinetic := (∑ j ∈ Finset.range J, ∑ i, physicalT3NativeGridKineticLog G A z Z j i) -
          physicalT3NativeSelectedKineticResidual G A z Z J selected
        ZJ ≠ 0 ∧ (ZJ^2)⁻¹ * (ZJ / (T.scale : ℂ))^2 = ((T.scale : ℂ)^2)⁻¹ ∧
          rgBerezin F β hβ ξ hξ T hT i.val G.twist hy.1 (fun _ => 0) =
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
    UV z Z ZJ kinetic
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
  have hRaw := physicalT3_rgBerezin_zero_eq_signedNativeStop_of_geometry F β hβ ξ hξ hT
    G hy frame O (P.cut i) r hr hHistory hGeo hp hχ hD hbare hplateau hDet (fun j _ => hz j) hDen hSmall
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
  rw [hweight, hSetup] at hRaw
  exact hRaw

end

end TiltedIsing.Impl.RG.Packet3
