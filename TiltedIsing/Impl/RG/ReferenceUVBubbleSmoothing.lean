-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBubbleCancellation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic

/-! # Weighted smoothing of the continuum UV bubble

The convolution uses the fixed central square for the bubble
variable and Haar measure on the torus for the smoothed output.
-/

public section
open MeasureTheory Set
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- The square torus with its maximum product metric. -/
abbrev ReferenceUVSquareTorus (L : ℝ) := AddCircle L × AddCircle L

/-- The quotient map in both spatial coordinates. -/
@[expose] def referenceUV_toSquareTorus (L : ℝ) (x : ℝ × ℝ) : ReferenceUVSquareTorus L :=
  (x.1, x.2)

private theorem referenceUV_toSquareTorus_continuous (L : ℝ) :
    Continuous (referenceUV_toSquareTorus L) :=
  (AddCircle.continuous_mk' L |>.comp continuous_fst).prodMk
    (AddCircle.continuous_mk' L |>.comp continuous_snd)

private theorem referenceUV_toSquareTorus_surjective (L : ℝ) :
    Function.Surjective (referenceUV_toSquareTorus L) := by
  rintro ⟨u, v⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep u
  obtain ⟨y, rfl⟩ := Quotient.exists_rep v
  exact ⟨(x,y), rfl⟩

private theorem referenceUV_toSquareTorus_sub (L : ℝ) (x y : ℝ × ℝ) :
    referenceUV_toSquareTorus L (x-y) =
      referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y := rfl

private theorem referenceUV_toSquareTorus_norm_le (L : ℝ) (x : ℝ × ℝ) :
    ‖referenceUV_toSquareTorus L x‖ ≤ ‖x‖ :=
  max_le_max QuotientAddGroup.norm_mk_le_norm QuotientAddGroup.norm_mk_le_norm

/-- The edge weight in maximum-norm coordinates. -/
@[expose] noncomputable def referenceUV_edgeWeight (κ r : ℝ) : ℝ :=
  (1+r)^2 * Real.exp (2*κ*Real.sqrt r)

private theorem referenceUV_edgeWeight_le_mul {κ r a b : ℝ}
    (hκ : 0 ≤ κ) (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : r ≤ a+b) :
    referenceUV_edgeWeight κ r ≤ referenceUV_edgeWeight κ a * referenceUV_edgeWeight κ b := by
  have hpoly : 1+r ≤ (1+a)*(1+b) := by nlinarith only [h, mul_nonneg ha hb]
  have hsqrt : Real.sqrt r ≤ Real.sqrt a + Real.sqrt b := by
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
  unfold referenceUV_edgeWeight
  calc
    _ ≤ ((1+a)*(1+b))^2 * Real.exp (2*κ*(Real.sqrt a + Real.sqrt b)) := by gcongr
    _ = _ := by
      rw [show 2*κ*(Real.sqrt a + Real.sqrt b) = 2*κ*Real.sqrt a + 2*κ*Real.sqrt b by ring,
        Real.exp_add]
      ring

/-- Smoothing of a spatial bubble coefficient by a periodic potential. -/
@[expose] noncomputable def referenceUV_smoothBubble (L : ℝ)
    (V : ReferenceUVSquareTorus L → ℂ) (B : (ℝ × ℝ) → ℂ)
    (u : ReferenceUVSquareTorus L) : ℂ :=
  ∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), B x * V (u - referenceUV_toSquareTorus L x)

/-- Integral second-order remainder on a straight segment in the displacement chart. -/
theorem referenceUV_bubbleTaylor (v : (ℝ × ℝ) → ℂ) (hv : ContDiff ℝ 2 v)
    (z x : ℝ × ℝ) :
    v (z-x) - v z - fderiv ℝ v z (-x) =
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (1-t) • iteratedFDeriv ℝ 2 v (z-t • x) (fun _ => -x) := by
  let φ := fun t : ℝ => z-t • x
  let f := v ∘ φ
  have hφ (t : ℝ) : HasDerivAt φ (-x) t := by
    simpa [φ] using ((hasDerivAt_id t).smul_const x).const_sub z
  have hf : ContDiff ℝ 2 f := hv.comp (by unfold φ; fun_prop)
  have hv' : Differentiable ℝ v := hv.differentiable (by norm_num)
  have hv'' : Differentiable ℝ (fderiv ℝ v) := (hv.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hd (t : ℝ) : deriv f t = fderiv ℝ v (φ t) (-x) :=
    ((hv' (φ t)).hasFDerivAt.comp_hasDerivAt t (hφ t)).deriv
  have hdd (t : ℝ) : iteratedDeriv 2 f t =
      iteratedFDeriv ℝ 2 v (φ t) (fun _ => -x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd, iteratedFDeriv_two_apply]
    simpa using (((hv'' (φ t)).hasFDerivAt.comp_hasDerivAt t (hφ t)).clm_apply
      (hasDerivAt_const t (-x))).deriv
  have hu : UniqueDiffOn ℝ (uIcc (0 : ℝ) 1) := uniqueDiffOn_uIcc (by norm_num)
  have ht := taylor_integral_remainder (n := 1) (x₀ := (0 : ℝ)) (x := 1) hf.contDiffOn
  rw [intervalIntegral.integral_of_le (by norm_num)] at ht
  have hT : taylorWithinEval f 1 (uIcc 0 1) 0 1 = f 0 + deriv f 0 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, taylorWithinEval_succ, taylor_within_zero_eval,
      iteratedDerivWithin_eq_iteratedDeriv hu (hf.contDiffAt.of_le (by norm_num))
        (left_mem_uIcc)]
    simp
  rw [hT, hd] at ht
  have hi (t : ℝ) (ht' : t ∈ Ioc (0 : ℝ) 1) :
      iteratedDerivWithin 2 f (uIcc 0 1) t = iteratedFDeriv ℝ 2 v (φ t) (fun _ => -x) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hf.contDiffAt
      (by rw [uIcc_of_le (by norm_num)]; exact ⟨ht'.1.le, ht'.2⟩), hdd]
  rw [show v (z-x) - v z - fderiv ℝ v z (-x) =
      f 1 - (f 0 + fderiv ℝ v (φ 0) (-x)) by simp [f, φ, ← sub_sub], ht]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht'
  change ((1-t)^1 / (Nat.factorial 1 : ℝ)) • iteratedDerivWithin 2 f (uIcc 0 1) t = _
  rw [hi t ht']
  norm_num [φ]

/-- The central Taylor integral bound. Here the Hessian majorant is
evaluated on the torus, and the two cancelled terms are evaluated in
one common Euclidean lift. -/
private theorem referenceUV_smoothBubble_pointwise
    (L : ℝ) (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V)
    (B : (ℝ × ℝ) → ℂ) (hB : Continuous B)
    (h₀ : (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), B x) = 0)
    (h₁ : ∀ a : (ℝ × ℝ) →L[ℝ] ℂ,
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), a x * B x) = 0)
    (hv : ContDiff ℝ 2 (V ∘ referenceUV_toSquareTorus L))
    (D : ReferenceUVSquareTorus L → ℝ≥0∞) (hDm : Measurable D)
    (hD : ∀ z, ‖iteratedFDeriv ℝ 2 (V ∘ referenceUV_toSquareTorus L) z‖ₑ ≤
      D (referenceUV_toSquareTorus L z)) (u : ReferenceUVSquareTorus L) :
    ‖referenceUV_smoothBubble L V B u‖ₑ ≤
      ∫⁻ x : ℝ × ℝ in Metric.closedBall 0 (L/2),
        (ENNReal.ofReal (‖x‖^2) * ‖B x‖ₑ) *
          ∫⁻ t : ℝ in Ioc 0 1, D (u-referenceUV_toSquareTorus L (t • x)) := by
  obtain ⟨z, rfl⟩ := referenceUV_toSquareTorus_surjective L u
  let v := V ∘ referenceUV_toSquareTorus L
  let S := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let A := fderiv ℝ v z
  let F := fun x : ℝ × ℝ => B x * (v (z-x) - v z - A (-x))
  have havi : Continuous v := hV.comp (referenceUV_toSquareTorus_continuous L)
  have hmono (f : (ℝ × ℝ) → ℂ) (hf : Continuous f) : IntegrableOn f S :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hcomp : Continuous (fun x => B x * v (z-x)) := hB.mul (havi.comp (by fun_prop))
  have hconst : (∫ x in S, B x * v z) = 0 := by rw [integral_mul_const, h₀, zero_mul]
  have hlin : (∫ x in S, B x * A (-x)) = 0 := by
    simpa [mul_comm] using h₁ (-A)
  have heq : referenceUV_smoothBubble L V B (referenceUV_toSquareTorus L z) = ∫ x in S, F x := by
    have he : F = (fun x => B x * v (z-x)) -
        (fun x => B x * v z) - (fun x => B x * A (-x)) := by
      funext x
      simp only [F, mul_sub, Pi.sub_apply]
    have hmain : IntegrableOn (fun x => B x * v (z-x)) S := hmono _ hcomp
    have hc : IntegrableOn (fun x => B x * v z) S := hmono _ (hB.mul continuous_const)
    have hl : IntegrableOn (fun x => B x * A (-x)) S :=
      hmono _ (hB.mul (A.continuous.comp continuous_neg))
    have hsub := integral_sub (hmain.sub hc) hl
    have hsub' := integral_sub hmain hc
    rw [he]
    simp only [Pi.sub_apply] at hsub hsub' ⊢
    rw [hsub, hsub', hconst, hlin, sub_zero, sub_zero]
    unfold referenceUV_smoothBubble
    simp_rw [v, Function.comp_apply, referenceUV_toSquareTorus_sub]
    rfl
  rw [heq]
  refine (enorm_integral_le_lintegral_enorm F).trans (lintegral_mono fun x => ?_)
  have htm : Measurable (fun t : ℝ => D (referenceUV_toSquareTorus L z -
      referenceUV_toSquareTorus L (t • x))) :=
    hDm.comp ((continuous_const.sub ((referenceUV_toSquareTorus_continuous L).comp
      (continuous_id.smul continuous_const))).measurable)
  have hfac (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      ‖(1-t) • iteratedFDeriv ℝ 2 v (z-t • x) (fun _ => -x)‖ₑ ≤
        ENNReal.ofReal (‖x‖^2) * D (referenceUV_toSquareTorus L z -
          referenceUV_toSquareTorus L (t • x)) := by
    have ht' : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hf : ‖iteratedFDeriv ℝ 2 v (z-t • x) (fun _ => -x)‖ ≤
        ‖iteratedFDeriv ℝ 2 v (z-t • x)‖ * ‖x‖^2 := by
      simpa using (iteratedFDeriv ℝ 2 v (z-t • x)).le_opNorm (fun _ => -x)
    rw [← ofReal_norm, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ ENNReal.ofReal (‖iteratedFDeriv ℝ 2 v (z-t • x)‖ * ‖x‖^2) := by
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans hf
      _ ≤ _ := by
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_norm, mul_comm,
          ← referenceUV_toSquareTorus_sub]
        exact mul_le_mul' le_rfl (hD _)
  have hR :
      ‖v (z-x) - v z - A (-x)‖ₑ ≤ ENNReal.ofReal (‖x‖^2) *
        ∫⁻ t : ℝ in Ioc 0 1, D (referenceUV_toSquareTorus L z -
          referenceUV_toSquareTorus L (t • x)) := by
    rw [referenceUV_bubbleTaylor v hv z x, ← lintegral_const_mul _ htm]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hfac t ht
  calc
    ‖F x‖ₑ = ‖B x‖ₑ * ‖v (z-x) - v z - A (-x)‖ₑ := enorm_mul _ _
    _ ≤ _ := by simpa only [mul_assoc, mul_left_comm (‖B x‖ₑ)] using
      mul_le_mul' (le_rfl : ‖B x‖ₑ ≤ _) hR

/-- Smoothing against a periodic potential pays one weighted Hessian
mass and the two-moment norm of the centred bubble. Both cancellation
hypotheses are exact equalities before taking total variation. -/
theorem referenceUV_smoothBubble_weightedMass_of_moments
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (hκ : 0 ≤ κ)
    (V : ReferenceUVSquareTorus L → ℂ) (hV : Continuous V)
    (B : (ℝ × ℝ) → ℂ) (hB : Continuous B)
    (h₀ : (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), B x) = 0)
    (h₁ : ∀ a : (ℝ × ℝ) →L[ℝ] ℂ,
      (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2), a x * B x) = 0)
    (hv : ContDiff ℝ 2 (V ∘ referenceUV_toSquareTorus L))
    (D : ReferenceUVSquareTorus L → ℝ≥0∞) (hDm : Measurable D)
    (hD : ∀ z, ‖iteratedFDeriv ℝ 2 (V ∘ referenceUV_toSquareTorus L) z‖ₑ ≤
      D (referenceUV_toSquareTorus L z)) :
    (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) *
      ‖referenceUV_smoothBubble L V B u‖ₑ) ≤
    (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) * D u) *
      ENNReal.ofReal (∫ x : ℝ × ℝ in Metric.closedBall 0 (L/2),
        referenceUV_bubbleWeight κ x * ‖B x‖) := by
  let G := ReferenceUVSquareTorus L
  let S := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let ν := (volume : Measure (ℝ × ℝ)).restrict S
  let σ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let w := fun u : G => ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖)
  let W := fun x : ℝ × ℝ => ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖)
  let K := fun x : ℝ × ℝ => ENNReal.ofReal (‖x‖^2) * ‖B x‖ₑ
  let shift := fun (x : ℝ × ℝ) (t : ℝ) => referenceUV_toSquareTorus L (t • x)
  let F := fun (u : G) (x : ℝ × ℝ) (t : ℝ) => w u * (K x * D (u - shift x t))
  let v₂ := ∫⁻ u, w u * D u
  have : (volume : Measure G).IsAddLeftInvariant := by
    change ((volume : Measure (AddCircle L)).prod volume).IsAddLeftInvariant
    infer_instance
  have hq := referenceUV_toSquareTorus_continuous L
  have hwc : Continuous (referenceUV_edgeWeight κ) := by unfold referenceUV_edgeWeight; fun_prop
  have hw : Measurable w := (hwc.comp continuous_norm).measurable.ennreal_ofReal
  have hW : Measurable W := (hwc.comp continuous_norm).measurable.ennreal_ofReal
  have hK : Measurable K := (by unfold K; fun_prop : Measurable K)
  have hF : Measurable (fun p : G × (ℝ × ℝ) × ℝ => F p.1 p.2.1 p.2.2) := by
    unfold F shift
    fun_prop
  have htrans (x : ℝ × ℝ) (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫⁻ u : G, F u x t) ≤ K x * W x * v₂ := by
    have hnorm : ‖shift x t‖ ≤ ‖x‖ := calc
      _ ≤ ‖t • x‖ := referenceUV_toSquareTorus_norm_le L _
      _ = |t| * ‖x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
    have hwt (u : G) : w u ≤ w (u - shift x t) * W x := by
      unfold w W
      rw [← ENNReal.ofReal_mul (by unfold referenceUV_edgeWeight; positivity)]
      apply ENNReal.ofReal_le_ofReal
      exact referenceUV_edgeWeight_le_mul hκ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
        (calc
          ‖u‖ = ‖u - shift x t + shift x t‖ := by rw [sub_add_cancel]
          _ ≤ ‖u - shift x t‖ + ‖shift x t‖ := norm_add_le _ _
          _ ≤ _ := add_le_add le_rfl hnorm)
    have hM : Measurable (fun u : G => w (u-shift x t) * D (u-shift x t)) := by fun_prop
    calc
      _ ≤ ∫⁻ u : G, (K x * W x) * (w (u-shift x t) * D (u-shift x t)) := by
        apply lintegral_mono
        intro u
        unfold F
        calc
          _ ≤ (w (u-shift x t) * W x) * (K x * D (u-shift x t)) :=
            mul_le_mul' (hwt u) le_rfl
          _ = _ := by ac_rfl
      _ = _ := by
        rw [lintegral_const_mul _ hM]
        congr 1
        simpa only [sub_eq_add_neg, add_comm] using
          (lintegral_add_left_eq_self (μ := (volume : Measure G))
            (fun u => w u * D u) (-(shift x t)))
  have hmass : (∫⁻ x, K x * W x ∂ν) =
      ENNReal.ofReal (∫ x : ℝ × ℝ in S, referenceUV_bubbleWeight κ x * ‖B x‖) := by
    have hi : IntegrableOn (fun x => referenceUV_bubbleWeight κ x * ‖B x‖) S := by
      apply ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      apply Continuous.continuousOn
      unfold referenceUV_bubbleWeight
      fun_prop
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => by unfold referenceUV_bubbleWeight; positivity)]
    apply lintegral_congr
    intro x
    change (ENNReal.ofReal (‖x‖^2) * ‖B x‖ₑ) * ENNReal.ofReal (referenceUV_edgeWeight κ ‖x‖) =
      ENNReal.ofReal (‖x‖^2 * referenceUV_edgeWeight κ ‖x‖ * ‖B x‖)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (sq_nonneg ‖x‖),
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg ‖x‖) (norm_nonneg (B x)))]
    congr 1
    ring
  change (∫⁻ u : G, w u * ‖referenceUV_smoothBubble L V B u‖ₑ) ≤ _
  calc
    _ ≤ ∫⁻ u : G, (∫⁻ x, (∫⁻ t, F u x t ∂σ) ∂ν) := by
      apply lintegral_mono
      intro u
      have hp := referenceUV_smoothBubble_pointwise L V hV B hB h₀ h₁ hv D hDm hD u
      have he (x : ℝ × ℝ) :
          K x * (∫⁻ t, D (u-shift x t) ∂σ) =
          ∫⁻ t, K x * D (u-shift x t) ∂σ :=
        (lintegral_const_mul _ (by fun_prop)).symm
      calc
        _ ≤ w u * (∫⁻ x, K x * (∫⁻ t, D (u-shift x t) ∂σ) ∂ν) :=
          mul_le_mul' le_rfl hp
        _ = _ := by
          simp_rw [he]
          rw [← lintegral_const_mul _ (by fun_prop)]
          apply lintegral_congr
          intro x
          rw [← lintegral_const_mul _ (by fun_prop)]
    _ = ∫⁻ x, (∫⁻ t, (∫⁻ u : G, F u x t) ∂σ) ∂ν := by
      calc
        _ = ∫⁻ u : G, (∫⁻ p : (ℝ × ℝ) × ℝ, F u p.1 p.2 ∂(ν.prod σ)) := by
          apply lintegral_congr
          intro u
          symm
          exact lintegral_prod _ (by fun_prop)
        _ = ∫⁻ p : (ℝ × ℝ) × ℝ, (∫⁻ u : G, F u p.1 p.2) ∂(ν.prod σ) :=
          (lintegral_prod _ hF.aemeasurable).symm.trans (lintegral_prod_symm _ hF.aemeasurable)
        _ = _ := by
          apply lintegral_prod
          fun_prop
    _ ≤ ∫⁻ x, K x * W x * v₂ ∂ν := by
      apply lintegral_mono
      intro x
      calc
        _ ≤ ∫⁻ _t, K x * W x * v₂ ∂σ := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
          exact htrans x t ht
        _ = _ := by simp [σ, Real.volume_Ioc]
    _ = _ := by
      have hkw : Measurable (fun x => K x * W x) := hK.mul hW
      rw [lintegral_mul_const v₂ hkw, hmass, mul_comm]

/-- Spatial weighted cutoff comparison for the smoothed UV bubble.
Writing (N=h+n), the norm is bounded by a uniform constant times
the weighted Hessian mass and (2^{-2N}). This includes the full
smoothed bubble at lower cutoff (h), by taking (n=0). -/
theorem referenceUV_smoothedBubble_difference_weighted (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
        (ω : Bool) (κ : ℝ),
        0 ≤ h → h + ((n+p : ℕ) : ℤ) ≤ M → cstar ≤ L * (2 : ℝ)^h →
        0 ≤ κ → κ ≤ κ₀ →
        ∀ (V : ReferenceUVSquareTorus L → ℂ), Continuous V →
          ContDiff ℝ 2 (V ∘ referenceUV_toSquareTorus L) →
          ∀ (D : ReferenceUVSquareTorus L → ℝ≥0∞), Measurable D →
            (∀ z, ‖iteratedFDeriv ℝ 2 (V ∘ referenceUV_toSquareTorus L) z‖ₑ ≤
              D (referenceUV_toSquareTorus L z)) →
            (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) *
              ‖referenceUV_smoothBubble L V
                (referenceUV_spatialBubble L hL M h (n+p) ω) u -
                referenceUV_smoothBubble L V
                  (referenceUV_spatialBubble L hL M h n ω) u‖ₑ) ≤
              (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) * D u) *
                ENNReal.ofReal (C * ((2 : ℝ)^(h+(n : ℤ)))⁻¹^2) := by
  obtain ⟨κ₀, C, hk₀, hC, hb⟩ := referenceUV_spatialBubble_difference_weightedMoment cstar hcstar
  refine ⟨κ₀, C, hk₀, hC, ?_⟩
  intro L inst hL M h n p ω κ hh hM hstop hκ hκmax V hV hv D hDm hD
  let S := Metric.closedBall (0 : ℝ × ℝ) (L/2)
  let B₁ := referenceUV_spatialBubble L hL M h (n+p) ω
  let B₀ := referenceUV_spatialBubble L hL M h n ω
  have hcont (k : ℕ) : Continuous (referenceUV_spatialBubble L hL M h k ω) := by
    unfold referenceUV_spatialBubble referenceUV_spatialBand
      referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi (f : (ℝ × ℝ) → ℂ) (hf : Continuous f) : IntegrableOn f S :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hm₀ : (∫ x in S, (B₁-B₀) x) = 0 := by
    simpa only [Pi.sub_apply, S, B₁, B₀, referenceUV_spatialBubble_integral_zero, sub_zero] using
      (integral_sub (hi B₁ (hcont _)) (hi B₀ (hcont _)))
  have hm₁ (a : (ℝ × ℝ) →L[ℝ] ℂ) : (∫ x in S, a x * (B₁-B₀) x) = 0 := by
    simp only [Pi.sub_apply, mul_sub]
    simpa only [Pi.mul_apply, S, B₁, B₀, referenceUV_spatialBubble_firstMoment_zero, sub_zero] using
      (integral_sub (hi _ (a.continuous.mul (hcont (n+p))))
        (hi _ (a.continuous.mul (hcont n))))
  have hlin (u : ReferenceUVSquareTorus L) :
      referenceUV_smoothBubble L V B₁ u - referenceUV_smoothBubble L V B₀ u =
        referenceUV_smoothBubble L V (B₁-B₀) u := by
    have ht : Continuous (fun x => V (u-referenceUV_toSquareTorus L x)) :=
      hV.comp (continuous_const.sub (referenceUV_toSquareTorus_continuous L))
    unfold referenceUV_smoothBubble
    simp only [Pi.sub_apply, sub_mul]
    symm
    exact integral_sub (hi _ ((hcont (n+p)).mul ht)) (hi _ ((hcont n).mul ht))
  change (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) *
    ‖referenceUV_smoothBubble L V B₁ u - referenceUV_smoothBubble L V B₀ u‖ₑ) ≤ _
  simp_rw [hlin]
  refine (referenceUV_smoothBubble_weightedMass_of_moments L κ hκ V hV
    (B₁-B₀) ((hcont (n+p)).sub (hcont n)) hm₀ hm₁ hv D hDm hD).trans ?_
  exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (hb L hL M h n p ω κ hh hM hstop hκmax))

/-- With an empty lower band, smoothing vanishes identically. -/
theorem referenceUV_smoothBubble_empty (L : ℝ) (hL : 0 < L) (M : ℕ)
    (h : ℤ) (ω : Bool) (V : ReferenceUVSquareTorus L → ℂ) (u : ReferenceUVSquareTorus L) :
    referenceUV_smoothBubble L V (referenceUV_spatialBubble L hL M h 0 ω) u = 0 := by
  simp [referenceUV_smoothBubble, referenceUV_spatialBubble, referenceUV_spatialBand]

/-- Increasing the ambient Fourier carrier does not change the band
below its upper cutoff. This permits the two physical bubbles to be
compared in one finite Fourier sum. -/
theorem referenceUV_spatialBubble_eq_of_ambient
    (L : ℝ) (hL : 0 < L) (M M' : ℕ) (h : ℤ) (n : ℕ) (ω : Bool)
    (hM : h + (n : ℤ) ≤ M) (hM' : h + (n : ℤ) ≤ M') :
    referenceUV_spatialBubble L hL M h n ω =
      referenceUV_spatialBubble L hL M' h n ω := by
  have hband : referenceUV_spatialBand L hL M h n ω =
      referenceUV_spatialBand L hL M' h n ω := by
    funext x
    unfold referenceUV_spatialBand
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [referenceTorus_finiteShell_eq_reflected_image L hL M _ (by omega) ω,
      referenceTorus_finiteShell_eq_reflected_image L hL M' _ (by omega) ω]
  funext x
  simp only [referenceUV_spatialBubble, hband]

/-- Weighted smoothing of the full UV bubble at lower scale h, with
the (2^{-2h}) power. -/
theorem referenceUV_smoothedBubble_weighted (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ κ₀ C : ℝ, 0 < κ₀ ∧ 0 < C ∧
      ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
        (ω : Bool) (κ : ℝ),
        0 ≤ h → h + (n : ℤ) ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 ≤ κ → κ ≤ κ₀ →
        ∀ (V : ReferenceUVSquareTorus L → ℂ), Continuous V →
          ContDiff ℝ 2 (V ∘ referenceUV_toSquareTorus L) →
          ∀ (D : ReferenceUVSquareTorus L → ℝ≥0∞), Measurable D →
            (∀ z, ‖iteratedFDeriv ℝ 2 (V ∘ referenceUV_toSquareTorus L) z‖ₑ ≤
              D (referenceUV_toSquareTorus L z)) →
            (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) *
              ‖referenceUV_smoothBubble L V (referenceUV_spatialBubble L hL M h n ω) u‖ₑ) ≤
              (∫⁻ u, ENNReal.ofReal (referenceUV_edgeWeight κ ‖u‖) * D u) *
                ENNReal.ofReal (C * ((2 : ℝ)^h)⁻¹^2) := by
  obtain ⟨κ₀, C, hκ₀, hC, hbound⟩ := referenceUV_smoothedBubble_difference_weighted cstar hcstar
  refine ⟨κ₀, C, hκ₀, hC, ?_⟩
  intro L inst hL M h n ω κ hh hM hstop hκ hκmax V hV hv D hDm hD
  simpa only [Nat.zero_add, Nat.cast_zero, add_zero, sub_zero, referenceUV_smoothBubble_empty] using
    hbound L hL M h 0 n ω κ hh (by simpa using hM) hstop hκ hκmax V hV hv D hDm hD

end TiltedIsing.Impl.RG
