-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgFixedZeroC3ReferenceBounds
import TiltedIsing.Impl.RG.GeneralFamilyMovingChartPhysicalJets
import TiltedIsing.Impl.RG.InfraredCovarianceTaylorRemainder
import Mathlib.Tactic

/-! # A common quadratic remainder for the moving native trial charts -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

/-- A common Hessian and inverse-chart bound control the Taylor remainder
on the actual native annulus. The scale cap pays for the curvature
relative to the linear kinetic term in the continuity argument.
Manuscript Lemma 5.27 [`lem:moving-first-integration`]. -/
theorem physicalPacketFive_c3TrialCurvature_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S G : ℝ, 0 < S ∧ 0 < G ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : C3FirstStepMember W support s b), s.val ≤ S →
      G * s.val ≤ 1/8 ∧
      ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
        let D := P.O i y
        ∀ j w q, q ∈ adaptedInfraredMomentumAnnulus D j →
          ‖localDispersion D.shell w q - linearDispersion D.shell w q‖ ≤
            G * infraredScale D.shell j ^ 2 := by
  obtain ⟨I,_,T,_,_,E,_,hI,_,hT,_,_,hE,_,hJet⟩ :=
    movingC3Correction_physicalJets_of_supportBound support hsupport
  let G := 4 * E * (2 * I)^2
  have hG : 0 < G := by dsimp only [G]; positivity
  refine ⟨min T (1/(8*G)),G,lt_min hT (by positivity),hG,?_⟩
  intro W s b P hs
  constructor
  · have h := (le_div_iff₀ (show 0 < 8*G by positivity)).mp (hs.trans (min_le_right _ _))
    change G * s.val ≤ 1/8
    nlinarith only [h]
  intro i y D j w q hq
  let O := P.O i y
  have hBare : (P.source i).chart.D = kasteleynBareDispersion i.val := by
    change (P.source i).toDressedDispersionSourceData.chart.D = _
    rw [P.source_eq]
    rfl
  have hProfile : (P.source i).chart.chi = Reference.GMT17NativeShell.unitProfile := by
    change (P.source i).toDressedDispersionSourceData.chart.chi = _
    rw [P.source_eq]
    rfl
  obtain ⟨hInv,_,hDeriv,_⟩ := hJet i.val (P.fast i) hBare hProfile (P.support_eq i).le
    (hs.trans (min_le_left _ _)) y O (P.chart i y)
  have hess (p : ℝ × ℝ) : ‖iteratedFDeriv ℝ 2 D.shell.D p‖ ≤ 4*E := by
    change ‖iteratedFDeriv ℝ 2 O.shell.D p‖ ≤ 4*E
    have h := hDeriv 0 p
    norm_num [Nat.factorial] at h
    linarith only [h]
  have hTaylor := infrared_quadratic_taylor_bound D.shell.D_gevreyTwo.1 (4*E)
    (by positivity) hess (D.shell.p w) q
  rw [D.shell.zero w, sub_zero, (D.shell.hasDifferential w).fderiv] at hTaylor
  have hqA := D.A.symm.toContinuousLinearMap.le_opNorm (D.A q)
  change ‖D.A.symm (D.A q)‖ ≤ ‖D.A.symm.toContinuousLinearMap‖ * ‖D.A q‖ at hqA
  rw [D.A.symm_apply_apply] at hqA
  have hInv' : ‖D.A.symm.toContinuousLinearMap‖ ≤ I := hInv
  have hq' : ‖q‖ ≤ I * (2 * infraredScale D.shell j) :=
    hqA.trans (mul_le_mul hInv' ((momentumProductNorm_le _).trans hq.2) (norm_nonneg _) hI.le)
  calc
    _ ≤ (4*E) * ‖q‖^2 := hTaylor
    _ ≤ (4*E) * (I * (2 * infraredScale D.shell j))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hq' 2) (by positivity)
    _ = _ := by dsimp only [G]; ring

end TiltedIsing.Impl.RG.Packet3
