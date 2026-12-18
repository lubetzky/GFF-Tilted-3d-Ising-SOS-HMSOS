-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeF54SampledCanonicalFrame
public import TiltedIsing.Impl.Transfer.HmsosSampledNormalizationProducer
import TiltedIsing.Impl.Transfer.WitnessMovingQuantitativeCutoff
import TiltedIsing.Impl.Transfer.LastModeMovingGridMoment
import TiltedIsing.Impl.Transfer.LastModeF54SampledStopping
import TiltedIsing.Impl.Transfer.LastModeF54SampledRealizedMember
import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.Tactic

/-! # Source-prefix geometry at the selected zero-source stop -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

private theorem liquidRootSeparation_gt_three (w : LiquidHoneycombWeights) :
    3 < ‖liquidRootPlus w - liquidRootMinus w‖ := by
  obtain ⟨ha, hb⟩ := liquidRootAngles_mem_Ioo w
  have hangle : Real.pi / 2 < max (liquidRootAngle₁ w) (liquidRootAngle₂ w) := by
    by_contra! h
    have h₁ := (le_max_left (liquidRootAngle₁ w) (liquidRootAngle₂ w)).trans h
    have h₂ := (le_max_right (liquidRootAngle₁ w) (liquidRootAngle₂ w)).trans h
    have hc₁ := Real.cos_nonneg_of_mem_Icc (show liquidRootAngle₁ w ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [ha.1, Real.pi_pos], h₁⟩)
    have hc₂ := Real.cos_nonneg_of_mem_Icc (show liquidRootAngle₂ w ∈
      Set.Icc (-(Real.pi / 2)) (Real.pi / 2) from ⟨by linarith [hb.1, Real.pi_pos], h₂⟩)
    have hz := congrArg Complex.re (kasteleynSymbol_liquidRootPlus_zero w)
    change ((w.a : ℂ) + w.b * Complex.exp (Complex.I * (liquidRootAngle₁ w : ℂ)) +
      w.c * Complex.exp (Complex.I * ((-liquidRootAngle₂ w : ℝ) : ℂ))).re = 0 at hz
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.exp_re, Complex.I_re, Complex.I_im, mul_zero, one_mul,
      zero_add, Real.exp_zero, Real.cos_neg] at hz
    linarith [w.a_pos, mul_nonneg w.b_pos.le hc₁, mul_nonneg w.c_pos.le hc₂]
  have heq : ‖liquidRootPlus w - liquidRootMinus w‖ =
      2 * max (liquidRootAngle₁ w) (liquidRootAngle₂ w) := by
    simp only [liquidRootPlus, liquidRootMinus, Prod.norm_def, Real.norm_eq_abs, Prod.sub_def]
    rw [abs_of_nonneg (by linarith [ha.1] : 0 ≤ liquidRootAngle₁ w - -liquidRootAngle₁ w),
      abs_of_nonpos (by linarith [hb.1] : -liquidRootAngle₂ w - liquidRootAngle₂ w ≤ 0)]
    rw [show liquidRootAngle₁ w - -liquidRootAngle₁ w = 2 * liquidRootAngle₁ w by ring,
      show -(-liquidRootAngle₂ w - liquidRootAngle₂ w) = 2 * liquidRootAngle₂ w by ring,
      ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [heq]
  linarith [Real.pi_gt_three]

/-- At the selected first step the certified support lies in the unit
exterior plateau. This uses the actual recorded cutoff and moving setup
(the proof of Lemma 5.27 [`lem:moving-first-integration`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem HmsosSampledNormalizationFirstStep.sourcePlateau
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (v : W)
    {T : RGTorusShape} {y : Fin 3 → ℂ} (stop : LastModeMovingCoordinates T y)
    (hfamily : stop.family = (S.exactZero v).toFast) :
    ∀ k, physicalDispersionCutoff (sourceFastSetup stop.family stop.member) k ≠ 0 →
      firstStepFamilyPeriodicExternal (S.cut v).cutoff.weights (S.cut v).profile.toFun
        (2 * (S.cut v).cutoff.d.val) k = 1 := by
  have hchart : stop.family.source.chart = kasteleynFamilyChart v.val.toLiquidHoneycombWeights :=
    (congrArg (fun F : DressedDispersionSourceFastFamily => F.source.chart) hfamily).trans
      (S.chart_eq v)
  have hsep : 6 * (S.cut v).cutoff.d.val <
      ‖liquidRootPlus v.val.toLiquidHoneycombWeights - liquidRootMinus v.val.toLiquidHoneycombWeights‖ :=
    (show 6 * (S.cut v).cutoff.d.val ≤ 3 by linarith [(S.cut v).radius_le_half]).trans_lt
      (liquidRootSeparation_gt_three _)
  have hscale : firstStepFamilyMovingSupportConstant stop.family.source * stop.family.s₀.val ≤
      (S.cut v).cutoff.d.val := by
    rw [hfamily, (S.cut_eq v).2.2]
    exact S.support_le v
  exact witnessMoving_cutoffPlateau_of_supportScale v.val.toLiquidHoneycombWeights
    stop.family (S.cut v) hchart (S.cut_eq v).1 (S.cut_eq v).2.1 hsep hscale stop.member

set_option backward.isDefEq.respectTransparency false in
/-- Recover the chart assignment and actual momentum differences of the
selected framed stop, along with the two nearest modes and the nonzero
discarded determinant. The chart and retained coordinates agree with
the zero-source frame (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem LastModeMovingCoordinates.sourceGeometry_of_framedReadout
    {Ξ : Type} [TopologicalSpace Ξ] [LinearOrder FieldOccurrence] {A : RGAdmissible Ξ}
    {β : ℝ} (hβ : β ∈ A.betaRange) {ξ : Ξ} (hξ : ξ ∈ A.parameterRange)
    {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    (S : HmsosSampledNormalizationFirstStep W cap extExponent extBound) (v : W)
    (M : LastModeSampledNormalizationMember (S.exactZero v))
    (MP : CoefficientRgMatchedFlowParameters)
    (hm : LastModeRealizedSampledMemberAt hβ hξ (S.family v) MP S.s.val S.sites M)
    {N : ℕ} {lo δ Cr Cu : ℝ} {C : JetFlowConstants}
    (read : LastModeSampledStoppedReadoutWithFrameAt hβ hξ v.val M N lo C δ Cr Cu)
    (T : RGTorusShape) (hT : T ∈ A.tori) (hN : N ≤ T.scale)
    (hlarge : 2 * A.shapeConstant < (T.scale : ℝ)) (y : Fin 3 → ℂ) (hy : IsUnitTwist y) :
    let stop := (read.2.2 T hT hN y hy).choose
    let P := sourceFastSetup stop.family stop.member
    (∀ ν, M.chart.shell.p ν = physicalDispersionPointCoordinates P ν) ∧
    adaptedInfraredCutoff M.chart 0 = physicalDispersionAdaptedCutoff P ∧
    M.chart.shell.D = physicalDressedDispersion P ∧
    (∀ ν, witnessMovingModeCutoff T y P (stop.order (Fin.natAdd stop.discarded ν)).val = 1) ∧
    (∀ ν, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgFourierProjection (M.chart.shell.p ν)) (stop.mode ν)) ∧
    (∀ ν, stop.q ν = physicalTorusChartDifference (stop.momentum
      (Fintype.equivFin _ (stop.order (Fin.natAdd stop.discarded ν)))) (M.chart.shell.p ν)) ∧
    deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (stop.mode 0) (stop.mode 1) ≠ 0 ∧
    ∃ ω : Fin stop.discarded → Fin 2, ∀ i, 0 < adaptedInfraredCutoff M.chart 0
      (physicalTorusChartDifference (stop.discardedMomentum i) (M.chart.shell.p (ω i))) := by
  classical
  intro stop P
  obtain ⟨hSame, _, _, hstop, _, hmode, data, hplus, hminus, h₀, h₁, _⟩ :=
    (read.2.2 T hT hN y hy).choose_spec
  have hP : P = (S.exactZero v).physicalSetup M.param :=
    congrArg (fun G : Σ F : DressedDispersionSourceFastFamily,
      DressedSourceParameter F.s₀.val F.bStar => sourceFastSetup G.1 G.2) hSame
  have hCenter (ν : Fin 2) : M.chart.shell.p ν = physicalDispersionPointCoordinates P ν := by
    rw [hP]
    fin_cases ν
    · exact M.centers_eq.1
    · exact M.centers_eq.2
  have hCut : adaptedInfraredCutoff M.chart 0 = physicalDispersionAdaptedCutoff P := by
    rw [hP]
    exact lastMode_sampledInitialCutoff_of_physicalChart (S.exactZero v) M.param M.chart
      (hm.1.trans (congrArg Subtype.val (S.s_eq v)).symm) hm.2.2.1 hm.2.2.2.1
  have hnear (ν : Fin 2) :
      IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.chart.shell.p ν)) (stop.mode ν) := by
    have hn : ∀ i : Fin 2, IsNearestRgMomentum (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
        (rgFourierProjection (M.chart.shell.p i)) (stop.mode i) :=
      Fin.forall_fin_two.2
        ⟨by simpa only [hplus, h₀] using data.plusMode_nearest,
         by simpa only [hminus, h₁] using data.minusMode_nearest⟩
    exact hn ν
  have hshort (ν : Fin 2) : ‖stop.q ν‖ < Real.pi := by
    obtain ⟨k, hk, hcover⟩ := exists_rgMomentumGrid_dist_le (rgKasteleynModeTorus T)
      ((rgKasteleynModeTorus_shapeNorm T).trans_le (A.bounded_shape T hT))
      (rgKasteleynModeShift T y) (rgFourierProjection (M.chart.shell.p ν))
    rw [(hmode ν).2]
    refine ((hnear ν).2 k hk).trans_lt (hcover.trans_lt ?_)
    have hratio : A.shapeConstant / (T.scale : ℝ) < 1 / 2 := by
      apply (div_lt_iff₀ (by positivity : 0 < (T.scale : ℝ))).mpr
      linarith only [hlarge]
    change (2 * Real.pi) * (A.shapeConstant / (T.scale : ℝ)) < Real.pi
    nlinarith only [mul_lt_mul_of_pos_left hratio (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)]
  have hq (ν : Fin 2) : stop.q ν = physicalTorusChartDifference (stop.momentum
      (Fintype.equivFin _ (stop.order (Fin.natAdd stop.discarded ν)))) (M.chart.shell.p ν) :=
    (stop.selectedChartDifference_eq_of_short M.chart.shell.p ν (hmode ν).1 (hshort ν)).symm
  have hselected (ν : Fin 2) : witnessMovingModeCutoff T y P
      (stop.order (Fin.natAdd stop.discarded ν)).val = 1 := by
    let k := stop.momentum (Fintype.equivFin _ (stop.order (Fin.natAdd stop.discarded ν)))
    have hk (i : Fin 2) : 0 ≤ physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k (physicalDispersionPointCoordinates P i)) := by
      rw [← hCut]
      exact (infraredCutoff_value_bounds M.chart.shell _).1
    have hν : physicalDispersionAdaptedCutoff P
        (physicalTorusChartDifference k (physicalDispersionPointCoordinates P ν)) = 1 := by
      rw [← hCenter, ← hCut, ← hq]
      exact hstop 0 (Nat.zero_le _) ν
    have hbelow : 1 ≤ physicalDispersionCutoff P k := by
      change 1 ≤ physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 0)) +
        physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 1))
      have hg : ∀ i : Fin 2, physicalDispersionAdaptedCutoff P
          (physicalTorusChartDifference k (physicalDispersionPointCoordinates P i)) = 1 →
          1 ≤ physicalDispersionAdaptedCutoff P
            (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 0)) +
            physicalDispersionAdaptedCutoff P
              (physicalTorusChartDifference k (physicalDispersionPointCoordinates P 1)) :=
        Fin.forall_fin_two.2 ⟨fun h => by rw [h]; linarith [hk 1], fun h => by rw [h]; linarith [hk 0]⟩
      exact hg ν hν
    apply le_antisymm (witnessMovingCutoff_mem_Icc stop.family stop.member _).2
    simpa only [k, LastModeMovingCoordinates.momentum, Equiv.symm_apply_apply,
      witnessMovingModeCutoff] using hbelow
  have hdet : deletedDeterminant (rgKasteleynModeBasis T.basis) (rgKasteleynModeShift T y)
      (rgDressedFourierDispersion P) (stop.mode 0) (stop.mode 1) ≠ 0 := by
    rw [hP]
    apply lastMode_deletedDeterminant_ne_zero_of_nearest
    · simpa only [← M.centers_eq.1, ← M.centers_eq.2] using
        rgDressedFourierDispersion_zero_iff (S.exactZero v) M.param
    · exact hnear 0
    · exact hnear 1
  refine ⟨hCenter, hCut, by rw [hP]; exact M.symbol_eq, hselected, hnear, hq, hdet, ?_⟩
  have hActive (i : Fin stop.discarded) : ∃ ν, 0 < adaptedInfraredCutoff M.chart 0
      (physicalTorusChartDifference (stop.discardedMomentum i) (M.chart.shell.p ν)) := by
    let a ν := adaptedInfraredCutoff M.chart 0
      (physicalTorusChartDifference (stop.discardedMomentum i) (M.chart.shell.p ν))
    have hp : 0 < a 0 + a 1 := by
      dsimp only [a]
      rw [hCut, hCenter 0, hCenter 1]
      change 0 < physicalDispersionCutoff P (stop.discardedMomentum i)
      exact (stop.order (Fin.castAdd 2 i)).property
    by_cases h : 0 < a 0
    · exact ⟨0, h⟩
    · exact ⟨1, by linarith [le_of_not_gt h]⟩
  choose ω hω using hActive
  exact ⟨ω, hω⟩

end TiltedIsing.Impl.Transfer
