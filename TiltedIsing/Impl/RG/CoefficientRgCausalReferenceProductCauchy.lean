-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-! # Cauchy's formula for the finite reference history polydisc -/

public section

namespace TiltedIsing.Impl.RG

open Complex Metric MeasureTheory Set
open scoped Real

private abbrev referenceFinCons {n : ℕ} := @Fin.cons n (fun _ => ℂ)

/-- The compact interval parametrizing a Cauchy circle. -/
abbrev ReferenceCircleAngle := Icc (0 : ℝ) (2 * Real.pi)

/-- The angle measure is Lebesgue measure restricted to one turn. -/
noncomputable def referenceCircleAngleMeasure : Measure ReferenceCircleAngle :=
  (volume : Measure ℝ).comap Subtype.val

private instance referenceCircleAngleMeasure_isFinite : IsFiniteMeasure referenceCircleAngleMeasure :=
  ⟨by
    change (volume : Measure ℝ).comap Subtype.val univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply, Set.image_univ, Subtype.range_coe_subtype]
    exact isCompact_Icc.measure_lt_top⟩

/-- Product Lebesgue measure on the circle angle coordinates. -/
noncomputable def referenceCircleMeasure (n : ℕ) : Measure (Fin n → ReferenceCircleAngle) :=
  Measure.pi (fun _ => referenceCircleAngleMeasure)

/-- Each angle interval has finite measure, hence so does the finite product. -/
instance referenceCircleMeasure_isFinite (n : ℕ) : IsFiniteMeasure (referenceCircleMeasure n) := by
  unfold referenceCircleMeasure
  infer_instance

/-- The normalized Cauchy weight for the angle parametrization of a circle about zero. -/
@[expose] noncomputable def referenceCircleWeight (r : ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * (circleMap 0 r t * (circleMap 0 r t - w)⁻¹)

/-- The scalar Cauchy weight is continuous in the angle for interior evaluation points. -/
theorem referenceCircleWeight_continuous {r : ℝ} {w : ℂ} (hw : ‖w‖ < r) :
    Continuous (referenceCircleWeight r w) := by
  refine continuous_const.mul ((continuous_circleMap _ _).mul
    (((continuous_circleMap _ _).sub continuous_const).inv₀ fun t h => ?_))
  have ht := norm_circleMap_zero r t
  rw [sub_eq_zero.mp h, abs_of_pos ((norm_nonneg w).trans_lt hw)] at ht
  exact hw.ne ht

private theorem referenceCircle_cauchy {f : ℂ → ℂ} {r : ℝ} {w : ℂ}
    (hf : DifferentiableOn ℂ f (closedBall 0 r)) (hw : ‖w‖ < r) :
    ∫ t : ReferenceCircleAngle, referenceCircleWeight r w t * f (circleMap 0 r t) ∂referenceCircleAngleMeasure = f w := by
  have h := hf.circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hw)
  rw [referenceCircleAngleMeasure, integral_subtype_comap measurableSet_Icc
    (fun t => referenceCircleWeight r w t * f (circleMap 0 r t)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul] at h
  let g (t : ℝ) := circleMap 0 r t * (circleMap 0 r t - w)⁻¹ * f (circleMap 0 r t)
  have hI : (∫ t in (0 : ℝ)..2 * Real.pi, g t) * Complex.I =
      (2 * (Real.pi : ℂ) * Complex.I) * f w := by
    rw [← intervalIntegral.integral_mul_const]
    convert h using 2
    ext t
    simp only [g]
    ring
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')
  calc
    _ = (2 * (Real.pi : ℂ))⁻¹ * (∫ t in (0 : ℝ)..2 * Real.pi, g t) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1
      funext t
      simp only [g, referenceCircleWeight, mul_assoc]
    _ = f w := by
      apply mul_right_cancel₀ Complex.I_ne_zero
      rw [mul_assoc, hI, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul, mul_comm]

private theorem referenceCircle_closedBall {n : ℕ} {x : Fin n → ℂ} {r : ℝ} (hr : 0 ≤ r) :
    x ∈ closedBall 0 r ↔ ∀ i, ‖x i‖ ≤ r := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hr]

/-- Applying the scalar Cauchy formula in each history coordinate gives this integral over the
product of circles. The continuity premise is on the closed polydisc used in the integral. -/
theorem referenceCircle_productCauchy {n : ℕ}
    (f : (Fin n → ℂ) → ℂ) {r : ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (closedBall 0 r))
    (ha : ∀ x i z, Function.update x i z ∈ closedBall 0 r →
      DifferentiableAt ℂ (fun u => f (Function.update x i u)) z)
    (w : Fin n → ℂ) (hw : ‖w‖ < r) :
    ∫ t : Fin n → ReferenceCircleAngle,
      (∏ i, referenceCircleWeight r (w i) (t i)) * f (fun i => circleMap 0 r (t i))
        ∂referenceCircleMeasure n = f w := by
  classical
  induction n with
  | zero =>
    have h (t : Fin 0 → ReferenceCircleAngle) : (fun i => circleMap 0 r (t i)) = w :=
      Subsingleton.elim _ _
    simp [h, referenceCircleMeasure, measureReal_def]
  | succ n ih =>
    have hw' (i) : ‖w i‖ < r := (norm_le_pi_norm w i).trans_lt hw
    have hcircle (t : ReferenceCircleAngle) : ‖circleMap 0 r t‖ = r := by
      rw [norm_circleMap_zero, abs_of_pos hr]
    let c (t : Fin n → ReferenceCircleAngle) (i : Fin n) := circleMap 0 r (t i)
    let F (t : ReferenceCircleAngle × (Fin n → ReferenceCircleAngle)) :=
      (referenceCircleWeight r (w 0) t.1 *
        ∏ i : Fin n, referenceCircleWeight r (w i.succ) (t.2 i)) *
          f (referenceFinCons (circleMap 0 r t.1) (c t.2))
    have hcont : Continuous F := by
      have hcoord : Continuous (fun t : ReferenceCircleAngle × (Fin n → ReferenceCircleAngle) =>
          referenceFinCons (circleMap 0 r t.1) (c t.2)) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · rw [show (fun t : ReferenceCircleAngle × (Fin n → ReferenceCircleAngle) =>
              referenceFinCons (circleMap 0 r t.1) (c t.2) 0) =
            (fun t => circleMap 0 r t.1) from funext fun _ => Fin.cons_zero _ _]
          fun_prop
        · simp only [Fin.cons_succ, c]
          fun_prop
      have hval := hf.comp_continuous hcoord (fun t => (referenceCircle_closedBall hr.le).mpr
        (Fin.cases (by simp only [Fin.cons_zero, hcircle, le_rfl])
          (fun i => by simp only [Fin.cons_succ, c, hcircle, le_rfl])))
      have hprod : Continuous
          (fun t : ReferenceCircleAngle × (Fin n → ReferenceCircleAngle) =>
            ∏ i : Fin n, referenceCircleWeight r (w i.succ) (t.2 i)) :=
        continuous_finsetProd _ (fun i _ => (referenceCircleWeight_continuous (hw' i.succ)).comp
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)))
      exact (((referenceCircleWeight_continuous (hw' 0)).comp
        (continuous_subtype_val.comp continuous_fst)).mul hprod).mul hval
    have hsplit :
        (∫ t : Fin (n + 1) → ReferenceCircleAngle,
          (∏ i, referenceCircleWeight r (w i) (t i)) * f (fun i => circleMap 0 r (t i))
            ∂referenceCircleMeasure (n + 1)) =
          ∫ t, F t ∂(referenceCircleAngleMeasure.prod (referenceCircleMeasure n)) := by
      unfold referenceCircleMeasure
      rw [← (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => referenceCircleAngleMeasure) 0).symm.integral_comp']
      congr 1
      funext t
      simp only [F, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
        Equiv.coe_fn_mk, Fin.zero_succAbove, Fin.prod_univ_succ]
      congr 1
      congr 1
      funext i
      exact Fin.cases (by simp) (fun j => by simp [c]) i
    rw [hsplit, integral_prod_symm F (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hinner (t : Fin n → ReferenceCircleAngle) :
        (∫ u : ReferenceCircleAngle, F (u, t) ∂referenceCircleAngleMeasure) =
          (∏ i : Fin n, referenceCircleWeight r (w i.succ) (t i)) * f (referenceFinCons (w 0) (c t)) := by
      let g (z : ℂ) := f (referenceFinCons z (c t))
      have hg : DifferentiableOn ℂ g (closedBall 0 r) := by
        intro z hz
        have he (u : ℂ) :
            Function.update (referenceFinCons (0 : ℂ) (c t)) 0 u = referenceFinCons u (c t) := by
          ext i
          exact Fin.cases (by simp) (fun j => by simp) i
        have hz' : Function.update (referenceFinCons (0 : ℂ) (c t)) 0 z ∈ closedBall 0 r := by
          rw [he, referenceCircle_closedBall hr.le]
          exact Fin.cases (by simpa only [Fin.cons_zero, ← mem_closedBall_zero_iff]) (fun j =>
            by simp only [Fin.cons_succ, c, hcircle, le_rfl])
        simpa only [he, g] using (ha _ _ _ hz').differentiableWithinAt
      calc
        _ = (∏ i : Fin n, referenceCircleWeight r (w i.succ) (t i)) *
            ∫ u : ReferenceCircleAngle, referenceCircleWeight r (w 0) u * g (circleMap 0 r u) ∂referenceCircleAngleMeasure := by
          rw [← integral_const_mul]
          congr 1
          funext u
          simp only [F, g]
          ring
        _ = _ := by rw [referenceCircle_cauchy hg (hw' 0)]
    simp_rw [hinner]
    let f' (z : Fin n → ℂ) := f (referenceFinCons (w 0) z)
    have hmap (z : Fin n → ℂ) (hz : z ∈ closedBall 0 r) : referenceFinCons (w 0) z ∈ closedBall 0 r :=
      (referenceCircle_closedBall hr.le).mpr
        (Fin.cases (by simpa only [Fin.cons_zero] using (hw' 0).le)
          (fun i => by simpa only [Fin.cons_succ] using (referenceCircle_closedBall hr.le).mp hz i))
    have hf' : ContinuousOn f' (closedBall 0 r) := by
      have hc : Continuous (fun z : Fin n → ℂ => referenceFinCons (w 0) z) := by
        apply continuous_pi
        intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.cons_zero]
          exact continuous_const
        · simp only [Fin.cons_succ]
          exact continuous_apply j
      exact hf.comp hc.continuousOn hmap
    have ha' : ∀ x i z, Function.update x i z ∈ closedBall 0 r →
        DifferentiableAt ℂ (fun u => f' (Function.update x i u)) z := by
      intro x i z hz
      have he (u : ℂ) :
          Function.update (referenceFinCons (w 0) x) i.succ u =
            referenceFinCons (w 0) (Function.update x i u) := by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j
        · rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]
          rfl
        · simp only [Function.update_apply, Fin.cons_succ, Fin.succ_inj]
      have h := ha (referenceFinCons (w 0) x) i.succ z (by rw [he]; exact hmap _ hz)
      simpa only [he, f'] using h
    have hwcons : referenceFinCons (w 0) (fun i => w i.succ) = w := Fin.cons_self_tail w
    simpa only [f', c, hwcons] using
      ih f' hf' ha' (fun i => w i.succ) ((pi_norm_lt_iff hr).mpr fun i => hw' i.succ)

end TiltedIsing.Impl.RG
