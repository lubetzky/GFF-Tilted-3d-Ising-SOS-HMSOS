-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSmoothQuadrature
import TiltedIsing.Impl.Transfer.DeletedDeterminantUnitCell
import Mathlib.Tactic

/-! # Near and exterior cells for the actual residual logarithm -/

public section

namespace TiltedIsing.Impl.Transfer

open RG MeasureTheory Set
open scoped ENNReal

/-- The periodic residual from subtracting the smooth logarithm, with
the zero value at the Fermi point used by the full shifted-grid sum. -/
@[expose] noncomputable def lastModePeriodicLogResidual
    (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ) (ν : Fin 2)
    (k : FourierTorus) : ℂ :=
  let q := lastModeCenteredMomentum (k - rgFourierProjection (D.shell.p ν))
  lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q

/-- A centered reciprocal cell error for the actual residual, in the mode
coordinates of the discarded Gaussian determinant. -/
@[expose] noncomputable def lastModeResidualCellError
    (T : RGTorusShape) (D : AdaptedInfraredCutoffData) (Z z : ℝ) (j : ℕ)
    (ν : Fin 2) (x : ℝ × ℝ) : ℂ :=
  (∫ e in rgClosedUnitCell,
    lastModePeriodicLogResidual D Z z j ν
      (rgFourierProjection (x + rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis) e))) -
    lastModePeriodicLogResidual D Z z j ν (rgFourierProjection x)

private theorem lastMode_modeCell_dist_le
    (T : RGTorusShape) {H : ℝ} (hT : rgTorusShapeNorm T ≤ H)
    (hN : 2 * H < (T.scale : ℝ)) (x : ℝ × ℝ) {e : ℝ × ℝ} (he : e ∈ rgClosedUnitCell) :
    dist (rgFourierProjection (x + rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis) e))
      (rgFourierProjection x) ≤ 2 * Real.pi * H / (T.scale : ℝ) := by
  have hmesh := rgCenteredReciprocalCLM_norm_le (rgKasteleynModeTorus T)
    ((rgKasteleynModeTorus_shapeNorm T).trans_le hT) he
  have hmesh' :
      ‖rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis) e‖ ≤
        2 * Real.pi * H / (T.scale : ℝ) := hmesh
  rw [rgFourierProjection_dist_eq_norm_of_le_pi x _]
  · exact hmesh'
  · refine hmesh'.trans (le_of_lt ((div_lt_iff₀ ?_).mpr ?_))
    · exact_mod_cast T.scale.pos
    · nlinarith [mul_lt_mul_of_pos_left hN Real.pi_pos]

/-- The near-cell estimate of the proof of Proposition 5.37 [`prop:last-mode-source-formula`] for the actual residual.
The two radius inequalities compare the cell neighbourhood with the
simple-zero chart and the running lower bound for the denominator. -/
theorem lastMode_residualCellError_near_le_of_radii (D : AdaptedInfraredCutoffData) :
    ∃ a B : ℝ, 0 < a ∧ 0 < B ∧
      ∀ (T : RGTorusShape) {H R Z z : ℝ}, rgTorusShapeNorm T ≤ H →
      0 ≤ H → 2 * H < (T.scale : ℝ) → 0 ≤ R → 0 < Z → |z| ≤ 1 / 4 →
      ∀ (j : ℕ) (ν : Fin 2) (x : ℝ × ℝ),
        dist (rgFourierProjection x) (rgFourierProjection (D.shell.p ν)) ≤ R / (T.scale : ℝ) →
        let ρ := Real.sqrt 2 * ((R + 2 * Real.pi * H) / (T.scale : ℝ))
        ρ ≤ 4 * D.shell.dStar.1 → ρ ≤ a * Z →
        ‖lastModeResidualCellError T D Z z j ν x‖ ≤ 2 * B * |z| * Z⁻¹ * ρ := by
  obtain ⟨a, B, ha, hB, hres⟩ := lastModeGridQuadraticLog_sub_smooth_le D
  refine ⟨a, B, ha, hB, ?_⟩
  intro T H R Z z hT hH hN hR hZ hz j ν x hx ρ hchart hsmall
  let p := rgFourierProjection (D.shell.p ν)
  let f := lastModePeriodicLogResidual D Z z j ν
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hbound (k : FourierTorus)
      (hk : dist k p ≤ (R + 2 * Real.pi * H) / (T.scale : ℝ)) :
      ‖f k‖ ≤ B * |z| * Z⁻¹ * ρ := by
    let q := lastModeCenteredMomentum (k - p)
    have hq : momentumNorm q ≤ ρ := by
      refine (momentumNorm_le_sqrt_two_mul_productNorm q).trans ?_
      change Real.sqrt 2 * ‖lastModeCenteredMomentum (k - p)‖ ≤ ρ
      rw [lastModeCenteredMomentum_norm_sub k p]
      exact mul_le_mul_of_nonneg_left hk (Real.sqrt_nonneg _)
    exact (hres Z z j ν q hZ hz (hq.trans hchart) (hq.trans hsmall)).trans
      (mul_le_mul_of_nonneg_left hq (by positivity))
  have hval (e : ℝ × ℝ) (he : e ∈ rgClosedUnitCell) :
      ‖f (rgFourierProjection (x + A e))‖ ≤ B * |z| * Z⁻¹ * ρ := by
    apply hbound
    refine (dist_triangle _ (rgFourierProjection x) _).trans ?_
    rw [add_div, add_comm (R / _)]
    exact add_le_add (lastMode_modeCell_dist_le T hT hN x he) hx
  have hcenter : ‖f (rgFourierProjection x)‖ ≤ B * |z| * Z⁻¹ * ρ := by
    apply hbound
    exact hx.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hNpos.le)
  have hvol : volume rgClosedUnitCell = 1 := by
    rw [rgClosedUnitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hint := norm_setIntegral_le_of_norm_le_const
    (show volume rgClosedUnitCell < ∞ by simp [hvol]) hval
  rw [Measure.real_def, hvol, ENNReal.toReal_one, mul_one] at hint
  change ‖(∫ e in rgClosedUnitCell, f (rgFourierProjection (x + A e))) -
    f (rgFourierProjection x)‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add hint hcenter).trans_eq (by ring))

/-- A pointwise residual bound proportional to distance gives a bound
on the entire near cell, with common constants for bounded torus shapes
(the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualCellError_near_le_of_pointwise
    (T : RGTorusShape) (D : AdaptedInfraredCutoffData)
    {H R Z z B : ℝ} (hT : rgTorusShapeNorm T ≤ H)
    (hH : 0 ≤ H) (hN : 2 * H < (T.scale : ℝ)) (hZ : 0 < Z) (hB : 0 ≤ B)
    (j : ℕ) (ν : Fin 2) (x : ℝ × ℝ)
    (hx : dist (rgFourierProjection x) (rgFourierProjection (D.shell.p ν)) ≤ R / (T.scale : ℝ))
    (hres : ∀ k, ‖lastModePeriodicLogResidual D Z z j ν k‖ ≤
      B * |z| * Z⁻¹ * dist k (rgFourierProjection (D.shell.p ν))) :
    let ρ := (R + 2 * Real.pi * H) / (T.scale : ℝ)
    ‖lastModeResidualCellError T D Z z j ν x‖ ≤ 2 * B * |z| * Z⁻¹ * ρ := by
  intro ρ
  let p := rgFourierProjection (D.shell.p ν)
  let f := lastModePeriodicLogResidual D Z z j ν
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  have hNpos : 0 < (T.scale : ℝ) := by exact_mod_cast T.scale.pos
  have hbound (k : FourierTorus)
      (hk : dist k p ≤ (R + 2 * Real.pi * H) / (T.scale : ℝ)) :
      ‖f k‖ ≤ B * |z| * Z⁻¹ * ρ :=
    (hres k).trans (mul_le_mul_of_nonneg_left hk
      (mul_nonneg (mul_nonneg hB (abs_nonneg _)) (inv_nonneg.mpr hZ.le)))
  have hval (e : ℝ × ℝ) (he : e ∈ rgClosedUnitCell) :
      ‖f (rgFourierProjection (x + A e))‖ ≤ B * |z| * Z⁻¹ * ρ := by
    apply hbound
    refine (dist_triangle _ (rgFourierProjection x) _).trans ?_
    rw [add_div, add_comm (R / _)]
    exact add_le_add (lastMode_modeCell_dist_le T hT hN x he) hx
  have hcenter : ‖f (rgFourierProjection x)‖ ≤ B * |z| * Z⁻¹ * ρ := by
    apply hbound
    exact hx.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hNpos.le)
  have hvol : volume rgClosedUnitCell = 1 := by
    rw [rgClosedUnitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    norm_num
  have hint := norm_setIntegral_le_of_norm_le_const
    (show volume rgClosedUnitCell < ∞ by simp [hvol]) hval
  rw [Measure.real_def, hvol, ENNReal.toReal_one, mul_one] at hint
  change ‖(∫ e in rgClosedUnitCell, f (rgFourierProjection (x + A e))) -
    f (rgFourierProjection x)‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add hint hcenter).trans_eq (by ring))

/-- Outside the cutoff support enlarged by one reciprocal-cell radius,
both the center and the whole cell have zero residual (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_residualCellError_eq_zero_of_outside
    (T : RGTorusShape) {H : ℝ} (hT : rgTorusShapeNorm T ≤ H)
    (hN : 2 * H < (T.scale : ℝ)) (D : AdaptedInfraredCutoffData)
    (Z z : ℝ) (j : ℕ) (ν : Fin 2) (x : ℝ × ℝ)
    (hout : 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j +
        2 * Real.pi * H / (T.scale : ℝ) <
      dist (rgFourierProjection x) (rgFourierProjection (D.shell.p ν))) :
    lastModeResidualCellError T D Z z j ν x = 0 := by
  let p := rgFourierProjection (D.shell.p ν)
  let f := lastModePeriodicLogResidual D Z z j ν
  let A := rgCenteredReciprocalCLM (rgKasteleynModeBasis T.basis)
  let r := 2 * ‖D.A.symm.toContinuousLinearMap‖ * infraredScale D.shell j
  have hzero (k : FourierTorus) (hk : r < dist k p) : f k = 0 := by
    let q := lastModeCenteredMomentum (k - p)
    have hq : r < ‖q‖ := by
      change r < ‖lastModeCenteredMomentum (k - p)‖
      rwa [lastModeCenteredMomentum_norm_sub k p]
    have hc := (lastMode_adaptedCutoff_bounds D j q).2.2 hq
    change lastModeGridQuadraticLog D Z z j ν q - lastModeGridSmoothLog D z j q = 0
    by_cases h : q = 0
    · simp only [lastModeGridQuadraticLog, ite_eq_left h, sub_self]
    · simp [lastModeGridQuadraticLog, lastModeGridSmoothLog, h, hc]
  have heq (e : ℝ × ℝ) (he : e ∈ rgClosedUnitCell) :
      f (rgFourierProjection (x + A e)) = 0 := by
    apply hzero
    have hh := dist_triangle (rgFourierProjection x) (rgFourierProjection (x + A e)) p
    rw [dist_comm (rgFourierProjection x) (rgFourierProjection (x + A e))] at hh
    have hm := lastMode_modeCell_dist_le T hT hN x he
    change r + 2 * Real.pi * H / (T.scale : ℝ) < dist (rgFourierProjection x) p at hout
    linarith
  have hcenter : f (rgFourierProjection x) = 0 := by
    apply hzero
    have hm : 0 ≤ 2 * Real.pi * H / (T.scale : ℝ) :=
      dist_nonneg.trans (lastMode_modeCell_dist_le T hT hN x
        (show (0 : ℝ × ℝ) ∈ rgClosedUnitCell from
          ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩))
    change r + 2 * Real.pi * H / (T.scale : ℝ) < dist (rgFourierProjection x) p at hout
    linarith
  have hint : (∫ e in rgClosedUnitCell, f (rgFourierProjection (x + A e))) = 0 := by
    calc
      _ = ∫ _ in rgClosedUnitCell, (0 : ℂ) :=
        setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) heq
      _ = 0 := by simp
  change (∫ e in rgClosedUnitCell, f (rgFourierProjection (x + A e))) - f (rgFourierProjection x) = 0
  rw [hint, hcenter, sub_self]

end TiltedIsing.Impl.Transfer
