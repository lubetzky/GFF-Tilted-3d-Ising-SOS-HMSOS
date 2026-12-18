-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelMoments
public import TiltedIsing.Impl.RG.JetKernelSymbolContinuity
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Tactic

/-! # Joint symbol differentiability for shifted finite-volume tests -/

public section

namespace TiltedIsing.Impl.RG

open scoped ContDiff

private theorem differentiableAt_fourier_tsum
    {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : I → ℂ) (v : I → E →L[ℝ] ℝ)
    (hc : Summable (fun i => ‖c i‖)) (hv : Summable (fun i => ‖c i‖ * ‖v i‖))
    (q : E) :
    DifferentiableAt ℝ (fun x => ∑' i, c i * Complex.exp (Complex.I * (v i x : ℂ))) q := by
  let L (i : I) := Complex.I • Complex.ofRealCLM.comp (v i)
  let deriv (i : I) (x : E) := c i • (Complex.exp (L i x) • L i)
  have hL (i : I) (x : E) : L i x = Complex.I * (v i x : ℂ) := rfl
  have hd (i : I) (x : E) :
      HasFDerivAt (fun y => c i * Complex.exp (Complex.I * (v i y : ℂ))) (deriv i x) x := by
    simpa only [deriv, hL] using ((L i).hasFDerivAt.cexp.const_mul (c i))
  have hnorm (i : I) : ‖L i‖ ≤ ‖v i‖ := by
    apply (L i).opNorm_le_bound (norm_nonneg _)
    intro x
    simpa only [hL, norm_mul, Complex.norm_I, one_mul, Complex.norm_real] using (v i).le_opNorm x
  have hbound (i : I) (x : E) : ‖deriv i x‖ ≤ ‖c i‖ * ‖v i‖ := by
    have hexp : ‖Complex.exp (L i x)‖ = 1 := by rw [hL]; simp [Complex.norm_exp]
    simp only [deriv, norm_smul, hexp, one_mul]
    exact mul_le_mul_of_nonneg_left (hnorm i) (norm_nonneg _)
  have hzero : Summable (fun i => c i * Complex.exp (Complex.I * (v i (0 : E) : ℂ))) := by
    simpa only [map_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] using hc.of_norm
  exact (hasFDerivAt_tsum hv hd hbound hzero q).differentiableAt

/-- The first diameter moment from the sampled norm supplies joint
differentiability in all external momenta. The polynomial factors
retain the complete derivative-label sum. Thus the shifted-grid
kinetic secant can be based on two different near-zero momenta
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem JetKernel.FiniteAt.symbol_differentiable
    {p : Fin 2 → ℝ × ℝ} {K : JetKernel p} {κ ρ s : ℝ}
    (hK : K.FiniteAt κ ρ s) (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) :
    Differentiable ℝ (K.symbol (n + 1) α) := by
  classical
  let E := Fin (n + 2) → ℝ × ℝ
  let v (x : RGAnchoredPositionTuple (n + 1)) : E →L[ℝ] ℝ :=
    ∑ i : Fin (n + 2), jetLabelSign (α i) •
      (((rgIntegerDisplacement (x.val i)).1 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (rgIntegerDisplacement (x.val i)).2 • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.proj i))
  have hv (x : RGAnchoredPositionTuple (n + 1)) (q : E) :
      v x q = jetFourierDirection α q x.val := by
    simp only [v, jetFourierDirection, sum_apply, smul_apply,
      ContinuousLinearMap.comp_apply, add_apply, smul_eq_mul, momentumPairing]
    refine Finset.sum_congr rfl fun i _ => ?_
    change jetLabelSign (α i) * ((rgIntegerDisplacement (x.val i)).1 * (q i).1 +
      (rgIntegerDisplacement (x.val i)).2 * (q i).2) = _
    ring
  have hcoef (x : RGAnchoredPositionTuple (n + 1)) :
      ‖v x‖ ≤ (2 * (n + 2 : ℝ)) * (jetPositionDiameter x.val : ℝ) := by
    refine (v x).opNorm_le_bound (by positivity) fun q => ?_
    rw [hv, Real.norm_eq_abs]
    apply (jetFourierDirection_abs_le α q x).trans
    rw [mul_assoc, mul_comm (jetPositionDiameter x.val : ℝ) ‖q‖, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ ∑ _ : Fin (n + 2), (‖q‖ + ‖q‖) := by
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add ((norm_fst_le (q i)).trans (norm_le_pi_norm q i))
          ((norm_snd_le (q i)).trans (norm_le_pi_norm q i))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
  intro q
  apply DifferentiableAt.fun_sum
  intro m _
  let a : Fin (n + 2) → JetLeg := fun i => (α i, m i)
  let c (x : RGAnchoredPositionTuple (n + 1)) := K.value (n + 2) a x.val
  have hc : Summable (fun x => ‖c x‖) := hK.pinned_summable hκ.le hρ hs n a
  have hm : Summable (fun x => ‖c x‖ * ‖v x‖) := by
    have H := (hK.diameter_moment_summable hκ hρ hs n a 1 (by decide)).mul_left (2 * (n + 2 : ℝ))
    refine H.of_nonneg_of_le (fun _ => by positivity) fun x => ?_
    simpa only [pow_one, mul_left_comm] using
      mul_le_mul_of_nonneg_left (hcoef x) (norm_nonneg (c x))
  have hFourier := differentiableAt_fourier_tsum c v hc hm q
  have hFactor := (jetWordMultiplier_contDiff α m).differentiable (by simp) q
  convert hFourier.mul hFactor using 1
  funext z
  congr 1
  simp only [hv, jetFourierDirection, Complex.ofReal_sum, Complex.ofReal_mul]
  rfl

end TiltedIsing.Impl.RG
