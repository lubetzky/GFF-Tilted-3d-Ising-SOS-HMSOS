-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeNativeBudget
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumSpatialSelectedLines
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumMemberScale
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2Proposal
public import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorUVPrincipalLegBound
import Mathlib.Tactic

/-! # Uniform shell constants, leg constant and the smallness premises of the principal family

The line and Gram constants of the section diagonal are chosen from the support bound alone, and
every smallness premise of the principal long mass holds once the scale `s₀` of the source family is
small enough relative to constants fixed before `s₀`. -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Filter

/-- The scale of the section setup is the scale of the family. -/
theorem uvPrincipal_sourceFastSetup_s0 (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) :
    (sourceFastSetup F z).s0.val = F.s₀.val := rfl

/-- The chart parameter of the section setup is the parameter of the family member. -/
theorem uvPrincipal_sourceFastSetup_y (F : DressedDispersionSourceFastFamily)
    (z : DressedSourceParameter F.s₀.val F.bStar) :
    (sourceFastSetup F z).y = z.val := rfl

/-- Uniform shell control of the section diagonal. The exponent `κ` and the line and Gram constants
`Ci`, `Cg` depend only on the support bound, not on the scale `s₀`, the radius `bStar`, the
member, or the adapted cutoff data. -/
theorem uvPrincipal_shellControl_uniform (bound : ℝ) (hbound : 0 < bound) :
    ∃ cap κ Ci Cg : ℝ, 0 < cap ∧ 0 < κ ∧ 0 < Ci ∧ 0 < Cg ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ bound → F.s₀.val ≤ cap →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          Nonempty (JetKernelTreeShellControl
            (sourceRGShellPairing O (vacuumPlanarSectionDiagonal O 0)) κ
            (sourceFastSetup F z).s0.val Ci Cg) := by
  obtain ⟨cap, κ, Ci, Cg, Co, Cn, Gn, Cp, hcap, hκ, hCi, hCg, -, -, -, -, h⟩ :=
    physicalVacuumFirstChange_pairingBudgets_of_supportBound bound hbound
  refine ⟨cap, κ, Ci, Cg, hcap, hκ, hCi, hCg, ?_⟩
  intro w F hw hF hcapF z O hO
  obtain ⟨⟨⟨hC⟩, -⟩, -⟩ := h w F hw hF hcapF z O hO
  have hs : infraredScale O.shell 0 = (sourceFastSetup F z).s0.val := by
    rw [uvPrincipal_sourceFastSetup_s0]
    have := congrArg Subtype.val hO.1
    simpa [infraredScale] using this
  rw [vacuumPlanarSpatial_sectionDiagonal_zero]
  exact ⟨hs ▸ hC⟩

/-- The three smallness premises of the principal long mass that do not involve the outer
parameters hold for every family of small scale: the member parameter has norm at most `bStar * s₀`
and `bStar ≤ 1`, so each premise is a linear bound on `s₀` with constants fixed beforehand. -/
theorem uvPrincipalFamily_smallness_of_scale
    (N Ci Cg E pr bound : ℝ) (hN : 0 ≤ N) (hCi : 0 ≤ Ci) (hCg : 0 ≤ Cg) (_hE : 0 ≤ E)
    (hpr : 0 < pr) (hbound : 0 < bound) :
    ∃ sStar : ℝ, 0 < sStar ∧
      ∀ F : DressedDispersionSourceFastFamily,
        firstStepFamilyMovingSupportConstant F.source ≤ bound → F.s₀.val ≤ sStar →
        ∀ z : DressedSourceParameter F.s₀.val F.bStar,
          (3 / 2 : ℝ) * (6 * N * Ci * ‖(sourceFastSetup F z).y‖) ≤ 1 / 2 ∧
          firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ Real.pi * pr / 1024 ∧
          Cg * F.s₀.val * (512 * (N * E) ^ 2) ≤ 7 * (pr / 16) ^ 2 := by
  have h1 : 0 < 18 * N * Ci + 1 := by positivity
  have h3 : 0 < 512 * (N * E) ^ 2 * Cg + 1 := by positivity
  have hpi := Real.pi_pos
  refine ⟨min (min (1 / (18 * N * Ci + 1)) (Real.pi * pr / (1024 * bound)))
    (7 * (pr / 16) ^ 2 / (512 * (N * E) ^ 2 * Cg + 1)), by positivity, ?_⟩
  intro F hF hs z
  have hs0 : 0 < F.s₀.val := F.s₀.property
  have hb1 : F.bStar ≤ 1 := F.bStar_small.trans (dressedSourceFastScale_spec F.source).2.2.2.2
  have hy : ‖(sourceFastSetup F z).y‖ ≤ F.s₀.val := by
    rw [uvPrincipal_sourceFastSetup_y]
    calc ‖z.val‖ ≤ physicalChartParameterNorm z.val := vacuumPlanar_memberParameter_norm_le _
      _ ≤ F.bStar * F.s₀.val := z.property
      _ ≤ 1 * F.s₀.val := mul_le_mul_of_nonneg_right hb1 hs0.le
      _ = F.s₀.val := one_mul _
  have hsA : F.s₀.val ≤ 1 / (18 * N * Ci + 1) := hs.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsB : F.s₀.val ≤ Real.pi * pr / (1024 * bound) :=
    hs.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsC : F.s₀.val ≤ 7 * (pr / 16) ^ 2 / (512 * (N * E) ^ 2 * Cg + 1) :=
    hs.trans (min_le_right _ _)
  refine ⟨?_, ?_, ?_⟩
  · have h : F.s₀.val * (18 * N * Ci + 1) ≤ 1 := by
      rwa [le_div_iff₀ h1] at hsA
    have hNC : 0 ≤ N * Ci := mul_nonneg hN hCi
    have hy' : 6 * N * Ci * ‖(sourceFastSetup F z).y‖ ≤ 6 * N * Ci * F.s₀.val :=
      mul_le_mul_of_nonneg_left hy (by positivity)
    nlinarith [mul_nonneg hNC hs0.le]
  · have h : F.s₀.val * (1024 * bound) ≤ Real.pi * pr := by
      rwa [le_div_iff₀ (by positivity)] at hsB
    have hm : firstStepFamilyMovingSupportConstant F.source * F.s₀.val ≤ bound * F.s₀.val :=
      mul_le_mul_of_nonneg_right hF hs0.le
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 1024)]
    nlinarith
  · have h : F.s₀.val * (512 * (N * E) ^ 2 * Cg + 1) ≤ 7 * (pr / 16) ^ 2 := by
      rwa [le_div_iff₀ h3] at hsC
    have hE2 : 0 ≤ 512 * (N * E) ^ 2 * Cg := by positivity
    nlinarith [mul_nonneg hs0.le hE2]

/-- The inverse adaptation in Euclidean coordinates is controlled by the inverse of the adapted
linear map. -/
theorem uvPrincipal_adaptedInverse_norm_le (O : AdaptedInfraredCutoffData) :
    ‖jetAdaptedMomentumInverse O‖ ≤ 2 * ‖O.A.symm.toContinuousLinearMap‖ := by
  unfold jetAdaptedMomentumInverse
  have h1 : ‖Complex.equivRealProdCLM.toContinuousLinearMap‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
    rw [one_mul]
    change ‖(z.re, z.im)‖ ≤ ‖z‖
    rw [Prod.norm_def, max_le_iff]
    exact ⟨Complex.abs_re_le_norm z, Complex.abs_im_le_norm z⟩
  have h2 : ‖Complex.equivRealProdCLM.symm.toContinuousLinearMap‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun p => ?_
    change ‖(⟨p.1, p.2⟩ : ℂ)‖ ≤ 2 * ‖p‖
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hp1 : |p.1| ≤ ‖p‖ := (norm_fst_le p)
    have hp2 : |p.2| ≤ ‖p‖ := (norm_snd_le p)
    change |p.1| + |p.2| ≤ 2 * ‖p‖
    linarith
  calc _ ≤ ‖Complex.equivRealProdCLM.symm.toContinuousLinearMap‖ *
        ‖O.A.symm.toContinuousLinearMap.comp Complex.equivRealProdCLM.toContinuousLinearMap‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 2 * (‖O.A.symm.toContinuousLinearMap‖ * ‖Complex.equivRealProdCLM.toContinuousLinearMap‖) := by
        refine mul_le_mul h2 (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) (by norm_num)
    _ ≤ 2 * (‖O.A.symm.toContinuousLinearMap‖ * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) (by norm_num)
    _ = _ := by ring

/-- The leg constant of the principal rows is bounded uniformly over all physical charts of the
families with a fixed support bound and small scale. -/
theorem uvPrincipal_legConstant_uniform (B : ℝ) (hB : 0 < B) :
    ∃ S Ebar : ℝ, 0 < S ∧ 0 ≤ Ebar ∧
      ∀ (w : LiquidHoneycombWeights) (F : DressedDispersionSourceFastFamily),
        F.source.chart = kasteleynFamilyChart w →
        firstStepFamilyMovingSupportConstant F.source ≤ B → F.s₀.val ≤ S →
        ∀ (z : DressedSourceParameter F.s₀.val F.bStar) (O : AdaptedInfraredCutoffData),
          S2PhysicalChart F z O →
          PhysicalT3Successor.uvPrincipalLegConstant O ≤ Ebar := by
  obtain ⟨I, M, S, A, R, E, Q, hI, -, hS, -, -, -, -, h⟩ :=
    movingNativeCorrection_physicalJets_of_supportBound B hB
  refine ⟨S, (2 * (2 * max 1 (2 * I)) ^ 2) ^ 4, hS, by positivity, ?_⟩
  intro w F hw hF hs z O hO
  have hinv := (h w F hw hF hs z O hO).1
  have h2 := (uvPrincipal_adaptedInverse_norm_le O).trans (mul_le_mul_of_nonneg_left hinv (by norm_num))
  unfold PhysicalT3Successor.uvPrincipalLegConstant
  have hm : max 1 ‖jetAdaptedMomentumInverse O‖ ≤ max 1 (2 * I) := max_le_max le_rfl h2
  have hm0 : 0 ≤ max 1 ‖jetAdaptedMomentumInverse O‖ := (zero_le_one).trans (le_max_left _ _)
  refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hm (by norm_num)) 2) (by norm_num)) 4

end TiltedIsing.Impl.RG.Packet3
