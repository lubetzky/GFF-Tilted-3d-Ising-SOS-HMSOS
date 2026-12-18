-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionMatchedSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeSplitTorusSupportLine
import Mathlib.Tactic

/-! # Principal selected lines on the common native forest -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Lozenge Transfer Weak51
open scoped ENNReal

local notation "X[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

/-- On the common forest, the length of the native shortest selected edge
is at most the actual displacement on any section representing its ends. -/
theorem uvNativeSelectedWeight_le_liftedWeight
    {T : RGTorusShape} (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    {a : ℝ} (ha : 0 ≤ a) (x y : X[T]) :
    let mode := torusFirstStepModeCoordinates
    let d := mode x.out - mode y.out
    firstIntegrationSpatialWeight a
        (d + (vacuumTreeShortestShift (torusFirstStepModePeriodLattice T) d).val) ≤
      firstIntegrationSpatialWeight a (mode (o x) - mode (o y)) := by
  intro mode d
  let e := mode (o x) - mode (o y)
  let Γ := torusFirstStepModePeriodLattice T
  have hq : (e : HexCoord ⧸ Γ) = (d : HexCoord ⧸ Γ) := by
    dsimp only [e, d, mode, Γ]
    rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_sub,
      ← torusFirstStepModeQuotientEquiv_mk T, ← torusFirstStepModeQuotientEquiv_mk T,
      ← torusFirstStepModeQuotientEquiv_mk T, ← torusFirstStepModeQuotientEquiv_mk T,
      ho x, ho y,
      show (x.out : X[T]) = x from Quotient.out_eq x,
      show (y.out : X[T]) = y from Quotient.out_eq y]
  let γ : Γ := ⟨e - d, QuotientAddGroup.eq_iff_sub_mem.mp hq⟩
  have he : d + γ.val = e := by
    change d + (e - d) = e
    abel
  have h := vacuumTreeShortestShift_length_le Γ d γ
  rw [he] at h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) ha)

/-- At a fixed quotient support vertex, a row and a column of the
section-dressed plane covariance pay both orientations and both colours.
The selected line uses the common native cutoff length, while the
supplied row and column bounds are weighted in the plane section. -/
theorem uvPrincipalSelectedSupportLine_row_le_of_planeMass
    {T : RGTorusShape} {d : ℕ} (y : Fin 3 → ℂ)
    (o : X[T] → HexCoord) (ho : ∀ x, (o x : X[T]) = x)
    (loc : HexVertex → Fin d) (A : Matrix (Fin d) (Fin d) ℂ)
    {a Mrow Mcol : ℝ} (ha : 0 ≤ a) (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    let mode := torusFirstStepModeCoordinates
    let mass (u v : X[T]) := firstIntegrationSpatialWeight a (mode (o u) - mode (o v)) *
      ‖A (loc (whiteVertex (o u))) (loc (blackVertex (o v)))‖
    (∑ v : X[T], mass x.1 v) ≤ Mrow →
    (∑ u : X[T], mass u x.1) ≤ Mcol →
    (∑' z, vacuumTorusSelectedSupportLine T a (physicalT3MatchedSiteCovariance y o loc A) x z) ≤
      ENNReal.ofReal (2 * (Mrow + Mcol)) := by
  intro mode mass hrow hcol
  let C := physicalT3MatchedSiteCovariance y o loc A
  have hg : ‖torusFirstStepModeGauge y‖ = 1 := by
    unfold torusFirstStepModeGauge
    simpa only [Complex.ofReal_neg] using Complex.norm_exp_I_mul_ofReal (-(y 2).arg)
  have hnorm (u v : X[T]) :
      ‖C ((rgBerezinCoordinateIndex T).symm u) ((rgBerezinCoordinateIndex T).symm v)‖ =
        ‖A (loc (whiteVertex (o u))) (loc (blackVertex (o v)))‖ := by
    simp only [C, physicalT3MatchedSiteCovariance, Equiv.apply_symm_apply, norm_mul,
      torusFirstTreesWhiteSiteGauge, torusFirstTreesBlackSiteGauge, norm_inv, hg,
      torusFirstStepOrientationCharacter_norm, inv_one, one_mul, mul_one]
  have hmass (u v : X[T]) : 0 ≤ mass u v := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hline (u v : X[T]) : vacuumTorusSelectedLineMass T a C u v ≤ mass u v := by
    unfold vacuumTorusSelectedLineMass mass
    rw [hnorm]
    exact mul_le_mul_of_nonneg_right (uvNativeSelectedWeight_le_liftedWeight o ho ha u v)
      (norm_nonneg _)
  change (∑' z : X[T] × Bool, ENNReal.ofReal
    (vacuumTorusSelectedLineMass T a C x.1 z.1 + vacuumTorusSelectedLineMass T a C z.1 x.1)) ≤ _
  refine (ENNReal.tsum_le_tsum (fun z : X[T] × Bool => ENNReal.ofReal_le_ofReal
    (add_le_add (hline x.1 z.1) (hline z.1 x.1)))).trans ?_
  rw [ENNReal.tsum_prod']
  simp only [tsum_fintype, Fintype.sum_bool]
  simp_rw [← ENNReal.ofReal_add (add_nonneg (hmass _ _) (hmass _ _))
    (add_nonneg (hmass _ _) (hmass _ _))]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ =>
    add_nonneg (add_nonneg (hmass _ _) (hmass _ _)) (add_nonneg (hmass _ _) (hmass _ _)))]
  apply ENNReal.ofReal_le_ofReal
  simp only [Finset.sum_add_distrib]
  linarith

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
