-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeStoppedDeterminantScale
import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import Mathlib.Tactic

/-! # Perturbation estimates on the matched dispersion used at stopping -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge

private theorem fourierProjection_dist_le_product (x y : ℝ × ℝ) :
    dist (rgFourierProjection x) (rgFourierProjection y) ≤ ‖x - y‖ := by
  have h : rgFourierProjection (x - y) = rgFourierProjection x - rgFourierProjection y := by
    apply Prod.ext <;> simp [rgFourierProjection]
  rw [dist_eq_norm, ← h]
  exact max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm

/-- The actual matched estimate controls movement of both centers in the
shifted-grid metric (Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem LastModeMatchedDispersion.fourierCenterDisplacement_le
    {β δ : ℝ} {w : LiquidHoneycombWeights} {Dk : FourierTorus → ℂ}
    (M : LastModeMatchedDispersion β w Dk δ) :
    dist (rgFourierProjection (physicalDispersionPlusCenter M.physical))
      (rgFourierProjection (liquidRootPlus w)) ≤ ‖M.bulk.pPlus - M.bulk.freeFermiPoint‖ ∧
    dist (rgFourierProjection (physicalDispersionMinusCenter M.physical))
      (rgFourierProjection (liquidRootMinus w)) ≤ ‖M.bulk.pPlus - M.bulk.freeFermiPoint‖ := by
  have hp : ‖M.bulk.pPlus - liquidRootPlus w‖ ≤ ‖M.bulk.pPlus - M.bulk.freeFermiPoint‖ := by
    rw [M.bulk.freeFermiPoint_eq, M.weights_eq]
  constructor
  · rw [← M.plus_eq]
    exact (fourierProjection_dist_le_product _ _).trans hp
  · rw [← M.minus_eq, M.bulk.pairedFermiPoints]
    refine (fourierProjection_dist_le_product _ _).trans ?_
    have hroot : liquidRootMinus w = -(liquidRootPlus w) := by
      apply Prod.ext <;> simp [liquidRootMinus, liquidRootPlus]
    rw [hroot, show (-M.bulk.pPlus.1, -M.bulk.pPlus.2) = -M.bulk.pPlus by rfl]
    simpa only [neg_sub_neg, norm_sub_rev] using hp

private theorem stoppedDeterminant_chartDifference_norm_le_pi (k p : ℝ × ℝ) :
    ‖physicalTorusChartDifference k p‖ ≤ Real.pi := by
  rw [← lastModeCenteredMomentum_projection_sub, lastModeCenteredMomentum_norm_sub, dist_eq_norm, Prod.norm_def]
  have h (a : AddCircle (2 * Real.pi)) : ‖a‖ ≤ Real.pi := by
    simpa only [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
      using (AddCircle.norm_le_half_period (2 * Real.pi) (x := a) Real.two_pi_pos.ne')
  exact max_le (h _) (h _)

/-- The compensation in the physical symbol is uniformly small with the
actual chart parameter. The bound holds over the entire periodic momentum
plane, including the chart seams (eq. (5.21) [`eq:physical-dispersion`]). -/
theorem rgPhysicalDressedDispersion_sub_bare_le_chartParameter
    (F : DressedDispersionSourceExactZeroFamily)
    (z : DressedSourceParameter F.s₀.1 F.bStar) (k : ℝ × ℝ) :
    let P := F.physicalSetup z
    ‖physicalDressedDispersion P k - P.mu k‖ ≤
      (2 * (1 + 2 * Real.pi)) * physicalChartParameterNorm P.y := by
  intro P
  let m := physicalChartParameterNorm P.y
  have hcoord₀ : ‖P.y.1‖ ≤ m := by
    calc
      ‖P.y.1‖ = Real.sqrt (‖P.y.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ m := Real.sqrt_le_sqrt (by
        nlinarith [sq_nonneg ‖P.y.2.1‖, sq_nonneg ‖P.y.2.2‖])
  have hcoord₁ : ‖P.y.2.1‖ ≤ m := by
    calc
      ‖P.y.2.1‖ = Real.sqrt (‖P.y.2.1‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ m := Real.sqrt_le_sqrt (by
        nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.2‖])
  have hcoord₂ : ‖P.y.2.2‖ ≤ m := by
    calc
      ‖P.y.2.2‖ = Real.sqrt (‖P.y.2.2‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ m := Real.sqrt_le_sqrt (by
        nlinarith [sq_nonneg ‖P.y.1‖, sq_nonneg ‖P.y.2.1‖])
  have hm : 0 ≤ m := (norm_nonneg _).trans hcoord₀
  have hs : P.s0.1 ≤ 1 :=
    F.toSmall.s₀_small.trans (dressedDispersionSourceSmallScale_spec F.source).2.2.1
  have hjet (q : ℝ × ℝ) (hq : ‖q‖ ≤ Real.pi) :
      ‖physicalDispersionJetPlus P q‖ ≤ (1 + 2 * Real.pi) * m := by
    unfold physicalDispersionJetPlus
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg P.s0.property.le]
    have hq₁ : ‖q.1‖ ≤ Real.pi := (norm_fst_le q).trans hq
    have hq₂ : ‖q.2‖ ≤ Real.pi := (norm_snd_le q).trans hq
    calc
      _ ≤ 1 * m + m * Real.pi + m * Real.pi := by gcongr
      _ = _ := by ring
  have hcut (q : ℝ × ℝ) : ‖(physicalDispersionAdaptedCutoff P q : ℂ)‖ ≤ 1 := by
    unfold physicalDispersionAdaptedCutoff
    let v : ℝ × ℝ := ((physicalDispersionCoordinateMap P q).1 / P.s0.1,
      (physicalDispersionCoordinateMap P q).2 / P.s0.1)
    have hanti (a b : ℝ × ℝ) (h : momentumNorm a ≤ momentumNorm b) : P.chi b ≤ P.chi a :=
      F.source.cutoffAntitone a b h
    have hupper : P.chi v ≤ 1 := by
      by_cases hc : momentumNorm v ≤ 1
      · rw [P.chi_one v hc]
      · have h := hanti (1, 0) v (by
          simpa [momentumNorm] using (le_of_not_ge hc : 1 ≤ momentumNorm v))
        simpa only [P.chi_one (1, 0) (by norm_num [momentumNorm])] using h
    have hlower : 0 ≤ P.chi v := by
      by_cases hc : 2 ≤ momentumNorm v
      · rw [P.chi_zero v hc]
      · have h := hanti v (2, 0) (by
          have hn : momentumNorm (2, 0) = 2 := by norm_num [momentumNorm]
          rw [hn]
          exact le_of_not_ge hc)
        simpa only [P.chi_zero (2, 0) (by norm_num [momentumNorm])] using h
    change ‖(P.chi v : ℂ)‖ ≤ 1
    simpa only [Complex.norm_real, Real.norm_of_nonneg hlower] using hupper
  let a := physicalTorusChartDifference k
    ((physicalDispersionPoint P 0).re, (physicalDispersionPoint P 0).im)
  let b := physicalTorusChartDifference k
    ((physicalDispersionPoint P 1).re, (physicalDispersionPoint P 1).im)
  let U := (physicalDispersionAdaptedCutoff P a : ℂ) * physicalDispersionJetPlus P a
  let V := (physicalDispersionAdaptedCutoff P b : ℂ) * physicalDispersionJetMinus P b
  have hU : ‖U‖ ≤ (1 + 2 * Real.pi) * m := by
    dsimp only [U]
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hcut a) (norm_nonneg _)).trans
      (by simpa using hjet a (stoppedDeterminant_chartDifference_norm_le_pi _ _))
  have hV : ‖V‖ ≤ (1 + 2 * Real.pi) * m := by
    dsimp only [V, physicalDispersionJetMinus]
    rw [norm_mul, norm_star]
    have hb : ‖(-b.1, -b.2)‖ ≤ Real.pi := by
      change ‖-b‖ ≤ _
      rw [norm_neg]
      exact stoppedDeterminant_chartDifference_norm_le_pi _ _
    exact (mul_le_mul_of_nonneg_right (hcut b) (norm_nonneg _)).trans
      (by simpa using hjet _ hb)
  change ‖P.mu k - U - V - P.mu k‖ ≤ _
  rw [show P.mu k - U - V - P.mu k = -(U + V) by abel, norm_neg]
  exact (norm_add_le _ _).trans ((add_le_add hU hV).trans_eq (by ring))

end TiltedIsing.Impl.Transfer
