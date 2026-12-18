-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DressedDispersionFamilyNodeGlobalZeros
public import TiltedIsing.Impl.RG.MovingFirstIntegrationFermiPoints
import TiltedIsing.Impl.RG.ReferenceLatticeFlavorExchange
import TiltedIsing.Impl.RG.ReferenceLatticeGMT20Bridge
import Mathlib.Tactic

/-! # Moving infrared data at the scale of the first integration -/

public section

namespace TiltedIsing.Impl.RG

/-- A punctured closed ball free of other zeros gives a lower bound for the
canonical local radius. The absolute lower bound for the symbol away from
the zero follows from compactness. -/
private theorem shellLocalRadius_ge_of_no_other_zeros
    (B : ShellDispersionData) (ω : Fin 2) {R : ℝ} (hR : 0 < R)
    (hnonzero : ∀ q ∈ Metric.closedBall (0 : ℝ × ℝ) R,
      q ≠ 0 → B.D (B.p ω + q) ≠ 0) :
    min 1 R / 2 ≤ shellLocalRadius B ω := by
  obtain ⟨r, c, hr, hc, hlocal⟩ := shellLocalLowerBounds_exists B ω
  let S := Metric.closedBall (0 : ℝ × ℝ) R \ Metric.ball (0 : ℝ × ℝ) r
  have hS : IsCompact S := (isCompact_closedBall _ _).diff Metric.isOpen_ball
  let f (q : ℝ × ℝ) := ‖B.D (B.p ω + q)‖
  have hf : Continuous f := (B.D_gevreyTwo.1.continuous.comp (continuous_const.add continuous_id)).norm
  have hfpos (q : ℝ × ℝ) (hq : q ∈ S) : 0 < f q := by
    have hqne : q ≠ 0 := fun he => hq.2 (he ▸ Metric.mem_ball_self hr)
    exact norm_pos_iff.mpr (hnonzero q hq.1 hqne)
  have hmin : ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ S, δ ≤ f q := by
    rcases S.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, by simp [hempty]⟩
    · obtain ⟨q, hq, hmin⟩ := hS.exists_isMinOn hne hf.continuousOn
      exact ⟨f q, hfpos q hq, hmin⟩
  obtain ⟨δ, hδ, hδbound⟩ := hmin
  let C := min c (δ / (2 * R))
  have hC : 0 < C := lt_min hc (div_pos hδ (by positivity))
  have hlinear (q : ℝ × ℝ) : c * momentumNorm q ≤ ‖B.differential ω q‖ := by
    let t := r / (2 * (‖q‖ + 1))
    have ht : 0 < t := div_pos hr (by positivity)
    have htq : t • q ∈ Metric.ball (0 : ℝ × ℝ) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      dsimp [t]
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg q]
    have h := (hlocal (t • q) htq).2
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
      referenceLattice_momentumNorm_smul ht, mul_left_comm c t] at h
    exact le_of_mul_le_mul_left h ht
  have hmem : min 1 R ∈ shellLocalRadiusSet B ω := by
    refine ⟨⟨lt_min one_pos hR, C, hC, ?_⟩, min_le_left _ _⟩
    intro q hq
    have hqc : q ∈ Metric.closedBall (0 : ℝ × ℝ) R :=
      Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hq).le.trans (min_le_right _ _))
    constructor
    · by_cases hqr : q ∈ Metric.ball (0 : ℝ × ℝ) r
      · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (momentumNorm_nonneg q)).trans
          (hlocal q hqr).1
      · have hnorm : momentumNorm q ≤ 2 * R := by
          have hsqrt : Real.sqrt 2 ≤ 2 := by
            nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
          have hnormR : ‖q‖ ≤ R := by simpa using hqc
          exact (momentumNorm_le_sqrt_two_mul_productNorm q).trans
            (mul_le_mul hsqrt hnormR (norm_nonneg q) (by norm_num))
        calc
          C * momentumNorm q ≤ (δ / (2 * R)) * (2 * R) :=
            mul_le_mul (min_le_right _ _) hnorm (momentumNorm_nonneg q)
              (div_nonneg hδ.le (by positivity))
          _ = δ := div_mul_cancel₀ _ (ne_of_gt (by positivity))
          _ ≤ f q := hδbound q ⟨hqc, hqr⟩
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (momentumNorm_nonneg q)).trans
        (hlinear q)
  have hbounded : BddAbove (shellLocalRadiusSet B ω) := ⟨1, fun _ h => h.2⟩
  exact div_le_div_of_nonneg_right (le_csSup hbounded hmem) (by norm_num)


private theorem momentumTorusDistance_le_of_periodRelation
    (p p' q : ℝ × ℝ) (m n : ℤ)
    (h : p + q = p' + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) :
    momentumTorusDistance p' p ≤ momentumNorm q := by
  unfold momentumTorusDistance
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨i, j, rfl⟩; exact momentumNorm_nonneg _⟩
  · refine ⟨-m, -n, ?_⟩
    congr 1
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Int.cast_neg] at * <;> linarith

/-- An outer scale below this bound fits the adapted dispersion chart and
the separated translated cutoffs. It depends on the source witness alone. -/
@[expose] noncomputable def coefficientRgMovingOuterScaleLimit (B : DressedSourceWitnessedData) :
    ℝ :=
  min 1 (dressedSourceBareZeroSeparation B / 8) /
    (16 * (1 + 8 * (dressedSourceChartControl B).matrixBound))

/-- The outer-scale bound is positive for every witnessed physical source. -/
theorem coefficientRgMovingOuterScaleLimit_pos (B : DressedSourceWitnessedData) :
    0 < coefficientRgMovingOuterScaleLimit B := by
  unfold coefficientRgMovingOuterScaleLimit
  exact div_pos (lt_min one_pos (div_pos (dressedSourceBareZeroSeparation_spec B).1 (by norm_num)))
    (by positivity [(dressedSourceChartControl B).matrixBound_pos])

/-- The moving infrared data can use the exact outer integration scale.
The dispersion, Fermi points, differential, adapted coordinates and profile
all come from the same fast family (the proof of Lemma 5.26 [`lem:dressed-dispersion-family`]). -/
theorem coefficientRgMovingOuterCutoffs_of_scale
    (F : DressedDispersionSourceExactZeroFamily)
    (hs : F.s₀.val ≤ coefficientRgMovingOuterScaleLimit F.source) :
    ∃ D : DressedSourceParameter F.s₀.val F.bStar → AdaptedInfraredCutoffData,
      ∀ y, let P := sourceFastSetup F.toFast y
        (D y).shell.dStar = F.s₀ ∧
        movingFirstStepFermiPoints F.toFast y = (D y).shell.p ∧
        (∀ k, (D y).shell.D k = physicalDressedDispersion P k) ∧
        (∀ q, linearDispersion (D y).shell 0 q = physicalDispersionLinearPlus P q) ∧
        (∀ q, (D y).A q = physicalDispersionCoordinateMap P q) ∧
        (∀ q, (D y).shell.chi q = P.chi q) := by
  let δ := dressedSourceBareZeroSeparation F.source
  let R := min 1 (δ / 8)
  let M := (dressedSourceChartControl F.source).matrixBound
  have hδ : 0 < δ := (dressedSourceBareZeroSeparation_spec F.source).1
  have hM : 0 < M := (dressedSourceChartControl F.source).matrixBound_pos
  have hR : 0 < R := lt_min one_pos (by positivity)
  have hR₁ : R ≤ 1 := min_le_left _ _
  have hRδ : R ≤ δ / 8 := min_le_right _ _
  have hs' : F.s₀.val * (16 * (1 + 8 * M)) ≤ R :=
    (le_div_iff₀ (by positivity)).mp hs
  have hsR : 16 * F.s₀.val ≤ R := by nlinarith [F.s₀.property, mul_nonneg F.s₀.property.le hM.le]
  have hA y : 2 * F.s₀.val *
      ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall y).symm.toContinuousLinearMap‖ ≤ R / 8 := by
    have hnorm := dressedSourceAdaptedCoordinateEquiv_inverse_norm_le F.toSmall y
    have hnorm' : ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall y).symm.toContinuousLinearMap‖ ≤
        8 * M := by
      have he : 2 * (dressedSourceAdaptedLinearLowerConstant F.toSmall)⁻¹ = 8 * M := by
        rw [dressedSourceAdaptedLinearLowerConstant, inv_inv]
        change 2 * (4 * M) = 8 * M
        ring
      exact hnorm.trans_eq he
    refine (mul_le_mul_of_nonneg_left hnorm' (by positivity [F.s₀.property])).trans ?_
    nlinarith only [hs', F.s₀.property]
  let old y := F.toSmall.adaptedShellData y
  have hp (y) : movingFirstStepFermiPoints F.toFast y = (old y).shell.p := by
    funext ω
    exact (F.toSmall.sourceShellData_p_eq y ω).symm
  have hsep (y) : δ / 2 ≤ momentumTorusDistance ((old y).shell.p 0) ((old y).shell.p 1) := by
    rw [← hp y]
    exact dressedDispersionSourceFamilySmall_zeroSeparation F.toSmall y
  have hsymbol (y k) : (old y).shell.D k = physicalDressedDispersion (sourceFastSetup F.toFast y) k :=
    congrFun (F.toSmall.sourceShellData_D_eq y) k
  have hpoints (y ω) : (old y).shell.p ω =
      Complex.equivRealProd (physicalDispersionPoint (F.physicalSetup y) ω) :=
    (congrFun (hp y) ω).symm
  have hlocal (y ω) : R / 2 ≤ shellLocalRadius (old y).shell.toShellDispersionData ω := by
    rw [← min_eq_right hR₁]
    apply shellLocalRadius_ge_of_no_other_zeros _ _ hR
    intro q hq hne hz
    have hqnorm : ‖q‖ ≤ R := by simpa using hq
    have hqpi : ‖q‖ < Real.pi := hqnorm.trans_lt (hR₁.trans_lt (by linarith [Real.pi_gt_three]))
    have hqδ : momentumNorm q < δ / 2 := by
      have hsqrt : Real.sqrt 2 ≤ 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      calc
        _ ≤ 2 * R := (momentumNorm_le_sqrt_two_mul_productNorm q).trans
          (mul_le_mul hsqrt hqnorm (norm_nonneg q) (by norm_num))
        _ < _ := by linarith
    change (old y).shell.D ((old y).shell.p ω + q) = 0 at hz
    rw [hsymbol] at hz
    have hz' : physicalDressedDispersion (F.physicalSetup y) ((old y).shell.p ω + q) = 0 := hz
    have hperiod (ν : Fin 2) (m n : ℤ)
        (he : (old y).shell.p ω + q =
          (old y).shell.p ν + (2 * Real.pi * (m : ℝ), 2 * Real.pi * (n : ℝ))) : False := by
      by_cases hων : ω = ν
      · subst ν
        let p := (old y).shell.p ω
        have hcoord₁ : |q.1| < Real.pi := (norm_fst_le q).trans_lt hqpi
        have hcoord₂ : |q.2| < Real.pi := (norm_snd_le q).trans_lt hqpi
        have h₁ := abs_lt.mp hcoord₁
        have h₂ := abs_lt.mp hcoord₂
        have h₀ : |(0 : ℝ)| < Real.pi := by simpa using Real.pi_pos
        have hleft := physicalTorusChartDifference_add_interior_shell p q h₁.1 h₁.2 h₂.1 h₂.2
        have hright := physicalTorusChartDifference_addPeriod p p m n
        have hself : physicalTorusChartDifference p p = 0 := by
          have hz := physicalTorusChartDifference_add_interior_shell p (0, 0)
            (abs_lt.mp h₀).1 (abs_lt.mp h₀).2 (abs_lt.mp h₀).1 (abs_lt.mp h₀).2
          change physicalTorusChartDifference (p + 0) p = 0 at hz
          rwa [add_zero] at hz
        rw [he, hright, hself] at hleft
        exact hne hleft.symm
      · have hd := momentumTorusDistance_le_of_periodRelation _ _ _ m n he
        fin_cases ω <;> fin_cases ν
        · exact hων rfl
        · rw [momentumTorusDistance_comm] at hd
          exact (not_lt_of_ge ((hsep y).trans hd)) hqδ
        · exact (not_lt_of_ge ((hsep y).trans hd)) hqδ
        · exact hων rfl
    rcases (F.zeroSet_on_torus y _).mp hz' with ⟨m, n, hm⟩ | ⟨m, n, hm⟩
    · exact hperiod 0 m n (by rwa [hpoints])
    · exact hperiod 1 m n (by rwa [hpoints])
  let D (y : DressedSourceParameter F.s₀.val F.bStar) : AdaptedInfraredCutoffData :=
    { old y with
      shell := { (old y).shell with
        dStar := F.s₀
        chart_radius := by linarith [Real.pi_gt_three, F.s₀.property]
        dStar_small := fun ω => by linarith [hlocal y ω, F.s₀.property]
        zero_separation := by linarith [hsep y, F.s₀.property] }
      adapted_chart_margin := by
        change 2 * F.s₀.val *
          ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall y).symm.toContinuousLinearMap‖ <
          min (shellLocalRadius (old y).shell.toShellDispersionData 0)
            (shellLocalRadius (old y).shell.toShellDispersionData 1)
        exact (lt_of_le_of_lt (hA y) (by linarith)).trans_le (le_min (hlocal y 0) (hlocal y 1))
      adapted_separation_margin := by
        change 2 * F.s₀.val *
          ‖(dressedSourceAdaptedCoordinateEquiv F.toSmall y).symm.toContinuousLinearMap‖ <
          momentumTorusDistance ((old y).shell.p 0) ((old y).shell.p 1) / 8
        linarith [hA y, hsep y] }
  refine ⟨D, fun y => ⟨rfl, hp y, hsymbol y, ?_, ?_, fun _ => rfl⟩⟩
  · exact F.toSmall.sourceShellData_linearPlus y
  · intro q
    change Complex.equivRealProd
      (physicalDispersionLinearPlusCLM (F.physicalSetup y) q) = _
    rw [physicalDispersionLinearPlusCLM_apply]
    rfl

end TiltedIsing.Impl.RG
