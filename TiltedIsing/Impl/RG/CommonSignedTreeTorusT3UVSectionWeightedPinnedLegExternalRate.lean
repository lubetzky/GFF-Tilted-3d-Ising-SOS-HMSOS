-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3UVSectionWeightedPinnedLegMemberCap
public import TiltedIsing.Impl.RG.FirstStepFamilyExternalUniform
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialExternalImage
import Mathlib.Tactic

/-! # Uniform external mass for the actual pinned-leg estimate

The first-integration Gevrey estimate supplies a volume-independent external mass. Its required
rate is recorded explicitly against the actual external cutoff scale. -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "Γ[" T "]" => torusFirstStepModePeriodLattice T

/-- The selected packet's actual external quotient inherits its weighted mass from the same
member's external row. The estimate is uniform in the torus and the admitted twist. -/
theorem uvActualExternalQuotient_weightedMass_le_of_packetMember
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (q : DressedSourceParameter s.val b)
    {T : RGTorusShape} (y : Fin 3 → ℂ) {a : ℝ} (ha : 0 ≤ a)
    (haExp : a ≤ P.C.externalExponent) :
    firstStepTorusWeightedNorm Γ[T] a
      (torusFirstStepActualExternalQuotientValue (T := T) (P.cut i) y 0) ≤
      P.C.externalMass := by
  let K := P.K i
  have hsmall : 2 * P.C.scale < firstIntegrationBoundaryScale K.weights := by
    change 2 * P.C.scale < firstIntegrationBoundaryScale (P.K i).weights
    rw [P.scale_eq, P.weight_eq i]
    exact P.small i
  have hprofile (k : ℝ × ℝ) : K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun
        (2 * P.C.scale) k := by
    change (P.K i).externalMultiplier q k =
      firstStepFamilyPeriodicExternal (P.K i).weights firstParametersProfile.toFun
        (2 * P.C.scale) k
    rw [P.weight_eq i]
    exact P.external_eq i q k
  have hd : 0 < 2 * P.C.scale := by
    rw [P.scale_eq]
    exact mul_pos (by norm_num) P.d_pos
  have hboundFourier (z : HexCoord) : K.externalKernel q z =
      firstIntegrationExternalKernel K.weights firstParametersProfile.toFun
        (2 * P.C.scale) 0 z := by
    rw [K.external_fourier q z, funext hprofile]
    have hFour := firstStepFamily_periodicExternal_fourier K.weights
      firstParametersProfile.support hd (by linarith) (0 : Fin 2) z
    simpa [pow_zero] using hFour.symm
  have hcutD : (P.cut i).cutoff.d.1 = P.d := by
    have h := congrArg (fun C : FirstIntegrationCutoff => C.d.1) (P.cut_eq i)
    simpa [firstParametersCutoff] using h
  have hcutScale : (P.cut i).cutoff.d.1 = P.C.scale := hcutD.trans P.scale_eq.symm
  have hcutWeights : (P.cut i).cutoff.weights = K.weights := by
    have h := congrArg (fun C : FirstIntegrationCutoff => C.weights) (P.cut_eq i)
    exact h.trans (P.weight_eq i).symm
  have hcutProfile : (P.cut i).profile.toFun = firstParametersProfile.toFun := by
    exact congrArg FirstParametersProfile.toFun (P.profile_eq i)
  have hkernel (z : HexCoord) : K.externalKernel q z =
      firstIntegrationExternalKernel (P.cut i).cutoff.weights (P.cut i).profile.toFun
        (2 * (P.cut i).cutoff.d.1) 0 z := by
    rw [hboundFourier, hcutWeights, hcutProfile, hcutScale]
  have hbig : Summable (fun z : HexCoord =>
      firstIntegrationSpatialWeight P.C.externalExponent z * ‖K.externalKernel q z‖) :=
    K.external_summable q
  have hpoint (z : HexCoord) : firstIntegrationSpatialWeight a z ≤
      firstIntegrationSpatialWeight P.C.externalExponent z := by
    unfold firstIntegrationSpatialWeight
    exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right haExp (Real.sqrt_nonneg _))
  have hsmallMass : Summable (fun z : HexCoord =>
      firstIntegrationSpatialWeight a z *
        ‖firstIntegrationExternalKernel (P.cut i).cutoff.weights
          (P.cut i).profile.toFun (2 * (P.cut i).cutoff.d.1) 0 z‖) := by
    apply hbig.of_nonneg_of_le
    · intro z
      exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
    · intro z
      rw [← hkernel z]
      exact mul_le_mul_of_nonneg_right (hpoint z) (norm_nonneg _)
  have hplanarMass : firstStepPlanarWeightedNorm a
      (firstIntegrationExternalKernel (P.cut i).cutoff.weights
        (P.cut i).profile.toFun (2 * (P.cut i).cutoff.d.1) 0) ≤ P.C.externalMass := by
    rw [firstStepPlanarWeightedNorm]
    calc
      _ ≤ ∑' z : HexCoord, firstIntegrationSpatialWeight P.C.externalExponent z *
          ‖K.externalKernel q z‖ := hsmallMass.tsum_le_tsum (fun z => by
            rw [← hkernel z]
            exact mul_le_mul_of_nonneg_right (hpoint z) (norm_nonneg _)) hbig
      _ ≤ P.C.externalMass := by
        simpa [K, firstIntegrationExternalWeightedL1] using (P.K i).external_mass q
  have hExt := uvActualExternalQuotient_weightedMass_le_of_planeMass (T := T)
    (P.cut i) y ha hsmallMass
  exact hExt.trans hplanarMass

/-- The actual selected pinned leg has the weighted `hBw` form. The two rate conditions
separate its external first-integration profile from the selected-member resolvent columns. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_packetMember_caps
    {W : CoefficientRgCompactLiquidWeightSet} {support : ℝ}
    {s : {x : ℝ // 0 < x}} {b : ℝ}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ Γ[T])) (r : ℝ)
    {κ s' Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl
      (sourceRGShellPairing O (movingNativeCorrectionSymbol O)) κ s' Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b' ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s' b' ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s')
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s')
    {Rinv : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O Rinv)
    {a : ℝ} (hr : r ≠ 0) (ha : 0 ≤ a)
    (hFastRate : Real.rpow 2 (1 / 4 : ℝ) * a ≤ κ)
    (hExternalRate : a * Real.sqrt (s' / 2) ≤ P.C.externalExponent)
    (hs : 0 < s') (hs1 : s' ≤ 1) (hCint : 0 ≤ Cint)
    (q : DressedSourceParameter s.val b) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix (P.cut i) r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s' / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * P.C.externalMass *
        (Real.exp a * (10 + 12 * Cint))) := by
  have hroot : Real.sqrt (Real.sqrt 2) = Real.rpow 2 (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hcolumnRate : a * Real.sqrt (Real.sqrt 2) ≤ κ := by
    rw [hroot]
    nlinarith [hFastRate]
  have hExt := uvActualExternalQuotient_weightedMass_le_of_packetMember
    (T := T) P i q G.twist (a := a * Real.sqrt (s' / 2))
      (mul_nonneg ha (Real.sqrt_nonneg _)) hExternalRate
  exact uvPinnedLegNorm_weighted_tsum_le_of_memberCaps_and_externalMass G S O ix
    (P.cut i) r hC hCaps hCi' hscale hy hR hr ha hcolumnRate hs hs1 hCint hExt
      P.C.externalMass_pos.le

/-- The fixed external mass constant furnished by the uniform first-integration estimate. -/
noncomputable def uvSectionExternalMassConstant : ℝ :=
  Classical.choose (firstIntegrationExternalKernel_bounds_uniform
    firstParametersProfile.gevrey firstParametersProfile.support)

/-- The fixed external decay rate furnished by the uniform first-integration estimate. -/
noncomputable def uvSectionExternalRateConstant : ℝ :=
  Classical.choose (Classical.choose_spec (firstIntegrationExternalKernel_bounds_uniform
    firstParametersProfile.gevrey firstParametersProfile.support))

theorem uvSectionExternalConstants_spec :
    0 < uvSectionExternalMassConstant ∧ 0 < uvSectionExternalRateConstant ∧
      ∀ (w : LiquidHoneycombWeights) (d : ℝ), 0 < d → d ≤ 1 →
        ∀ (j : Fin 2) (a : ℝ), a ≤ uvSectionExternalRateConstant * Real.sqrt d / 2 →
          (∀ x, ‖firstIntegrationExternalKernel w firstParametersProfile.toFun d j x‖ ≤
            uvSectionExternalMassConstant * d ^ ((j : ℕ) + 2) *
              Real.exp (-uvSectionExternalRateConstant *
                Real.sqrt (d * momentumNorm (x.1, x.2)))) ∧
          Summable (fun x => firstIntegrationSpatialWeight a x *
            ‖firstIntegrationExternalKernel w firstParametersProfile.toFun d j x‖) ∧
          firstIntegrationExternalWeightedL1 a
            (firstIntegrationExternalKernel w firstParametersProfile.toFun d j) ≤
              uvSectionExternalMassConstant * d ^ (j : ℕ) := by
  exact Classical.choose_spec (Classical.choose_spec (firstIntegrationExternalKernel_bounds_uniform
    firstParametersProfile.gevrey firstParametersProfile.support))

/-- For the fixed Gevrey profile, the actual pinned leg has a uniform weighted mass whenever the
external exponent fits the external cutoff scale. -/
theorem uvPinnedLegNorm_weighted_tsum_le_of_memberCaps_and_externalRate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    {m : ℕ} (ix : Fin m ≃ JetLeg × ((ℤ × ℤ) ⧸ Γ[T]))
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {κ s Cint Cgram : ℝ}
    (hC : JetKernelTreeShellControl (sourceRGShellPairing O (movingNativeCorrectionSymbol O))
      κ s Cint Cgram)
    {ε : ConditionalRGDegreeParameter} {b ρ δ Cg Ci' Cg' Cp' : ℝ}
    (hCaps : VacuumPlanarMemberScaleCaps ε s b ρ δ Cint Cg Ci' Cg' Cp')
    (hCi' : 0 ≤ Ci') (hscale : (sourceFastSetup S.family S.member).s0.val = s)
    (hy : ‖(sourceFastSetup S.family S.member).y‖ ≤ s)
    {Rinv a : ℝ} (hR : VacuumPlanarMemberInverseReserves
      (sourceFastSetup S.family S.member) O Rinv)
    (hprofile : cut.profile = firstParametersProfile)
    (hr : r ≠ 0) (ha : 0 ≤ a)
    (hcolumnRate : a * Real.sqrt (Real.sqrt 2) ≤ κ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hCint : 0 ≤ Cint)
    (hExternalRate : a * Real.sqrt (s / 2) ≤
      uvSectionExternalRateConstant * Real.sqrt (2 * cut.cutoff.d.1) / 2) :
    (∑' x : QuotientHexVertex (rgPeriodLattice T.basis),
      ENNReal.ofReal (uvPinnedLegNorm G S O ix cut r x) *
        ENNReal.ofReal (Real.exp (a * Real.sqrt ((s / 2) *
          (uvSectionOwnerDist T 0 x.1 + 1))))) ≤
      ENNReal.ofReal (2 * Fintype.card JetLeg * uvSectionExternalMassConstant *
        (Real.exp a * (10 + 12 * Cint))) := by
  obtain ⟨hC₀, hc₀, hbound⟩ := uvSectionExternalConstants_spec
  have hfun : cut.profile.toFun = firstParametersProfile.toFun :=
    congrArg FirstParametersProfile.toFun hprofile
  have hdpos : 0 < 2 * cut.cutoff.d.1 := by
    exact mul_pos (by norm_num) cut.cutoff.d.2
  have hdle : 2 * cut.cutoff.d.1 ≤ 1 := by nlinarith [cut.radius_le_half]
  let ρext := a * Real.sqrt (s / 2)
  have hexternal := hbound cut.cutoff.weights (2 * cut.cutoff.d.1) hdpos hdle
    (0 : Fin 2) ρext (by simpa [ρext] using hExternalRate)
  have hplanarMass : firstStepPlanarWeightedNorm ρext
      (firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun
        (2 * cut.cutoff.d.1) 0) ≤ uvSectionExternalMassConstant := by
    simpa [ρext, hfun, firstStepPlanarWeightedNorm, firstIntegrationExternalWeightedL1] using
      hexternal.2.2
  have hplanarSummable : Summable (fun z : ℤ × ℤ =>
      firstIntegrationSpatialWeight ρext z *
        ‖firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun
          (2 * cut.cutoff.d.1) 0 z‖) := by
    simpa [ρext, hfun] using hexternal.2.1
  have hExt := uvActualExternalQuotient_weightedMass_le_of_planeMass (T := T) cut G.twist
    (by positivity : 0 ≤ ρext) hplanarSummable
  have hExt' : firstStepTorusWeightedNorm Γ[T] ρext
      (torusFirstStepActualExternalQuotientValue (T := T) cut G.twist 0) ≤
        uvSectionExternalMassConstant := by
    calc
      _ ≤ firstStepPlanarWeightedNorm ρext
          (firstIntegrationExternalKernel cut.cutoff.weights cut.profile.toFun
            (2 * cut.cutoff.d.1) 0) := hExt
      _ ≤ uvSectionExternalMassConstant := hplanarMass
  have hmass := uvPinnedLegNorm_weighted_tsum_le_of_memberCaps_and_externalMass
    G S O ix cut r hC hCaps hCi' hscale hy hR hr ha hcolumnRate hs hs1 hCint
    hExt' (by positivity)
  simpa [uvSectionExternalMassConstant] using hmass

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
