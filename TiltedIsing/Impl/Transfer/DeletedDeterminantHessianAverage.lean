-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantUnitCell
public import TiltedIsing.Impl.Transfer.DeletedDeterminantPeriodicHessian
public import TiltedIsing.Impl.Transfer.DeletedDeterminantDressedDispersion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! # Hessian sampling and exact periodic cancellation -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Set MeasureTheory
open scoped ENNReal

local notation "X" => (ℝ × ℝ)
local notation "Hess" => (ContinuousMultilinearMap ℝ (fun _ : Fin 2 => X) ℝ)
local notation "U" => rgClosedUnitCell
local notation "I" => (Icc (-Real.pi) Real.pi)

private theorem rgClosedUnitCell_volume_one : volume U = 1 := by
  unfold rgClosedUnitCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

private theorem rgClosedUnitCell_compact : IsCompact U := isCompact_Icc.prod isCompact_Icc

private theorem rgUnitHessian_integrable (A : X →L[ℝ] X) (J : Hess) :
    IntegrableOn (fun e => J (fun _ => A e)) U :=
  (J.cont.comp (continuous_pi fun _ => A.continuous)).continuousOn.integrableOn_compact
    rgClosedUnitCell_compact

private theorem rgUnitHessian_integral_norm_le (A : X →L[ℝ] X) {L : ℝ}
    (hA : ∀ e ∈ U, ‖A e‖ ≤ L) (J : Hess) :
    ‖∫ e in U, J (fun _ => A e)‖ ≤ L^2 * ‖J‖ := by
  have hvol : volume U < ∞ := by rw [rgClosedUnitCell_volume_one]; exact ENNReal.one_lt_top
  have hb (e : X) (he : e ∈ U) : ‖J (fun _ => A e)‖ ≤ L^2 * ‖J‖ := by
    apply (J.le_opNorm (fun _ => A e)).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [mul_comm (L^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA e he) 2) (norm_nonneg _)
  simpa only [Measure.real_def, rgClosedUnitCell_volume_one, ENNReal.toReal_one, mul_one] using
    norm_setIntegral_le_of_norm_le_const hvol hb

/-- The average Hessian correction of one centered cell is a continuous
linear functional of the Hessian at the center. -/
noncomputable def rgUnitHessianAverage (A : X →L[ℝ] X) {L : ℝ}
    (hA : ∀ e ∈ U, ‖A e‖ ≤ L) : Hess →L[ℝ] ℝ := by
  let F : Hess →ₗ[ℝ] ℝ :=
    { toFun := fun J => ∫ e in U, J (fun _ => A e)
      map_add' := fun J K => integral_add (rgUnitHessian_integrable A J) (rgUnitHessian_integrable A K)
      map_smul' := fun c J => integral_smul c (fun e => J (fun _ => A e)) }
  refine F.mkContinuous (L^2) fun J => ?_
  exact rgUnitHessian_integral_norm_le A hA J

@[simp] theorem rgUnitHessianAverage_apply (A : X →L[ℝ] X) {L : ℝ}
    (hA : ∀ e ∈ U, ‖A e‖ ≤ L) (J : Hess) :
    rgUnitHessianAverage A hA J = ∫ e in U, J (fun _ => A e) := by
  unfold rgUnitHessianAverage
  rfl

private theorem rgUnitHessianAverage_apply_norm_le (A : X →L[ℝ] X) {L : ℝ}
    (hA : ∀ e ∈ U, ‖A e‖ ≤ L) (J : Hess) :
    ‖rgUnitHessianAverage A hA J‖ ≤ L^2 * ‖J‖ := by
  rw [rgUnitHessianAverage_apply]
  exact rgUnitHessian_integral_norm_le A hA J

/-- Centered-cell Taylor expansion with the Hessian sampled by its cell
average. The error from both replacements is cubic (the proof of Lemma 5.38 [`lem:deleted-determinant-comparison`]). -/
theorem rgCenteredCellAverage_sub_hessianAverage_le (f : X → ℝ) (hf : ContDiff ℝ 3 f)
    (A : X →L[ℝ] X) (z : X) {M L : ℝ} (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hA : ∀ e ∈ U, ‖A e‖ ≤ L)
    (hthird : ∀ u : X, ‖u‖ ≤ L → ‖iteratedFDeriv ℝ 3 f (z+u)‖ ≤ M) :
    let B := rgUnitHessianAverage A hA
    |(∫ e in U, f (z + A e)) - f z -
      (∫ e in U, B (iteratedFDeriv ℝ 2 f (z + A e))) / 2| ≤ M * L^3 := by
  intro B
  have ht := rgCenteredCellAverage_taylor_le f hf A z hM hA (fun e he t ht =>
    hthird (t • A e) (by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_le.mpr ht) (norm_nonneg _)).trans_eq
        (one_mul _) |>.trans (hA e he)))
  rw [← rgUnitHessianAverage_apply A hA] at ht
  let H (x : X) := iteratedFDeriv ℝ 2 f x
  have hH : Continuous H := hf.continuous_iteratedFDeriv (by norm_num)
  have hs (e : X) (he : e ∈ U) : ‖B (H (z + A e)) - B (H z)‖ ≤ M * L^3 := by
    have hz : z ∈ Metric.closedBall z L := Metric.mem_closedBall_self hL
    have hze : z + A e ∈ Metric.closedBall z L := by simpa [Metric.mem_closedBall, dist_eq_norm] using hA e he
    have hh := rgHessian_sub_le_of_thirdDerivative f hf (convex_closedBall z L)
      (fun q hq => by
        have h := hthird (q-z) (by simpa [Metric.mem_closedBall, dist_eq_norm] using hq)
        simpa only [add_comm z (q-z), sub_add_cancel] using h) hz hze
    rw [← map_sub]
    have h := rgUnitHessianAverage_apply_norm_le A hA (H (z+A e)-H z)
    have heq : ‖(z+A e)-z‖ = ‖A e‖ := by rw [add_sub_cancel_left]
    change ‖H (z+A e)-H z‖ ≤ _ at hh
    rw [heq] at hh
    refine h.trans ((mul_le_mul_of_nonneg_left (hh.trans
      (mul_le_mul_of_nonneg_left (hA e he) hM)) (sq_nonneg L)).trans_eq ?_)
    ring
  have hI : IntegrableOn (fun e => B (H (z + A e))) U :=
    (B.continuous.comp (hH.comp (continuous_const.add A.continuous))).continuousOn.integrableOn_compact
      rgClosedUnitCell_compact
  have hU : volume U < ∞ := by rw [rgClosedUnitCell_volume_one]; exact ENNReal.one_lt_top
  have hsInt := norm_setIntegral_le_of_norm_le_const hU hs
  rw [integral_sub hI (integrableOn_const hU.ne), integral_const, Measure.real_def,
    Measure.restrict_apply_univ, rgClosedUnitCell_volume_one, ENNReal.toReal_one, one_smul,
    Real.norm_eq_abs, Measure.real_def, rgClosedUnitCell_volume_one, ENNReal.toReal_one, mul_one] at hsInt
  change |(∫ e in U, f (z + A e)) - f z - B (H z) / 2| ≤ _ at ht
  have heq : (∫ e in U, f (z + A e)) - f z - (∫ e in U, B (H (z + A e))) / 2 =
      ((∫ e in U, f (z + A e)) - f z - B (H z) / 2) -
        ((∫ e in U, B (H (z + A e))) - B (H z)) / 2 := by ring
  rw [heq]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : 0 < (2:ℝ))]
  nlinarith [mul_nonneg hM (pow_nonneg hL 3)]

/-- Each entry of the integrated Hessian on a real fundamental square is zero. -/
theorem rgPeriodicHessian_integral_zero_multilinear (f : X → ℝ) (hf : ContDiff ℝ 2 f)
    (hper₁ : ∀ x, f (x+(2*Real.pi,0)) = f x)
    (hper₂ : ∀ x, f (x+(0,2*Real.pi)) = f x) :
    (∫ p in I ×ˢ I, iteratedFDeriv ℝ 2 f p) = (0 : Hess) := by
  have hh : Continuous (iteratedFDeriv ℝ 2 f) := hf.continuous_iteratedFDeriv (by norm_num)
  have hi : IntegrableOn (iteratedFDeriv ℝ 2 f) (I ×ˢ I) :=
    hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  ext m
  rw [ContinuousMultilinearMap.integral_apply hi, ContinuousMultilinearMap.zero_apply]
  let v := m 1
  let w := m 0
  let F (p : X) := fderiv ℝ (fun x => fderiv ℝ f x v) p
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp hf).2.2
  have hF (p : X) : F p w = fderiv ℝ (fderiv ℝ f) p w v := by
    have h := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p
      (hfd.differentiable one_ne_zero p).hasFDerivAt).fderiv
    exact congrArg (fun L : X →L[ℝ] ℝ => L w) h
  have hzero := rgPeriodicHessian_integral_zero f hf hper₁ hper₂ v
  simp_rw [iteratedFDeriv_two_apply]
  change (∫ p in I ×ˢ I, fderiv ℝ (fderiv ℝ f) p w v) = 0
  simp_rw [← hF]
  have heq (p : X) : F p w = w.1 * F p (1,0) + w.2 * F p (0,1) := by
    have hw : w = w.1 • ((1,0) : X) + w.2 • ((0,1) : X) := by ext <;> simp
    calc
      _ = F p (w.1 • ((1,0) : X) + w.2 • ((0,1) : X)) := congrArg (F p) hw
      _ = _ := by rw [map_add, map_smul, map_smul]; rfl
  have hFc : Continuous F :=
    (hfd.clm_apply (contDiff_const (c := v))).continuous_fderiv one_ne_zero
  have hi₁ : IntegrableOn (fun p => F p (1,0)) (I ×ˢ I) :=
    (hFc.clm_apply continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi₂ : IntegrableOn (fun p => F p (0,1)) (I ×ˢ I) :=
    (hFc.clm_apply continuous_const).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change (∫ p in I ×ˢ I, F p w) = 0
  simp_rw [heq]
  rw [integral_add (hi₁.const_mul _) (hi₂.const_mul _), integral_const_mul, integral_const_mul]
  change (∫ p in I ×ˢ I, F p (1,0)) = 0 ∧ (∫ p in I ×ˢ I, F p (0,1)) = 0 at hzero
  rw [hzero.1, hzero.2, mul_zero, mul_zero, add_zero]

end TiltedIsing.Impl.Transfer
end
