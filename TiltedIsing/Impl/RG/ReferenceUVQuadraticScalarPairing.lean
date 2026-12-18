-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVBubbleSmoothing
public import TiltedIsing.Impl.RG.ReferenceUVPairwiseCouplingLimit
public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
public import TiltedIsing.Impl.RG.ReferenceUVQuadraticTraceProduct
import Mathlib.Tactic

/-! # Distributional cutoff comparison for the quadratic scalar

The free quadratic scalar is tested before taking a norm. Its zeroth
and first moment cancellations allow a second moment estimate.
-/

public section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace TiltedIsing.Impl.RG

/-- The free connected bubble tested in the central displacement chart. -/
@[expose] noncomputable def referenceUV_spatialBubblePairing
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool)
    (F : (ℝ × ℝ) → ℂ) : ℂ :=
  ∫ x in Metric.closedBall (0 : ℝ × ℝ) (L / 2),
    F x * referenceUV_spatialBubble L hL M h n ω x

/-- Direct tested cutoff estimate for the free quadratic scalar.
The two cutoffs may use different finite Fourier carriers. -/
theorem referenceUV_spatialBubblePairing_cutoff_of_taylorBound
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ℝ) (hL : 0 < L) (M M' : ℕ) (h : ℤ) (n p : ℕ) (ω : Bool)
        (F : (ℝ × ℝ) → ℂ) (a : (ℝ × ℝ) →L[ℝ] ℂ) (A : ℝ),
        0 ≤ h → h + (n : ℤ) ≤ M → h + ((n+p : ℕ) : ℤ) ≤ M' →
        cstar ≤ L * (2 : ℝ)^h → Continuous F → 0 ≤ A →
        (∀ x ∈ Metric.closedBall (0 : ℝ × ℝ) (L / 2),
          ‖F x - F 0 - a x‖ ≤ A * ‖x‖^2) →
        ‖referenceUV_spatialBubblePairing L hL M' h (n+p) ω F -
          referenceUV_spatialBubblePairing L hL M h n ω F‖ ≤
          A * C * ((2 : ℝ)^(h+(n : ℤ)))⁻¹^2 := by
  obtain ⟨κ₀, C, hκ, hC, hmoment⟩ :=
    referenceUV_spatialBubble_difference_weightedMoment cstar hcstar
  refine ⟨C, hC, ?_⟩
  intro L hL M M' h n p ω F a A hh hM hM' hstop hF hA ht
  have hsmall : h + (n : ℤ) ≤ M' := by omega
  simp only [referenceUV_spatialBubblePairing]
  rw [referenceUV_spatialBubble_eq_of_ambient L hL M M' h n ω hM hsmall]
  let S := Metric.closedBall (0 : ℝ × ℝ) (L / 2)
  let B := fun k => referenceUV_spatialBubble L hL M' h k ω
  have hB (k : ℕ) : Continuous (B k) := by
    unfold B referenceUV_spatialBubble referenceUV_spatialBand
      referenceDensityFiniteTorusShellKernel referenceDensityTorusRawFourierPhase
    fun_prop
  have hi {G : (ℝ × ℝ) → ℂ} (hG : Continuous G) : IntegrableOn G S :=
    hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  let R := fun x => F x - F 0 - a x
  have hR : Continuous R := (hF.sub continuous_const).sub a.continuous
  have hcancel (k : ℕ) :
      (∫ x in S, F x * B k x) = ∫ x in S, R x * B k x := by
    simp only [R, sub_mul]
    have h₀ : IntegrableOn (fun x => F x * B k x) S := hi (hF.mul (hB k))
    have h₁ : IntegrableOn (fun x => F 0 * B k x) S := hi (continuous_const.mul (hB k))
    have h₂ : IntegrableOn (fun x => a x * B k x) S := hi (a.continuous.mul (hB k))
    have hs := integral_sub (h₀.sub h₁) h₂
    have hs' := integral_sub h₀ h₁
    simp only [Pi.sub_apply] at hs hs'
    rw [hs, hs', integral_const_mul]
    simp [S, B, referenceUV_spatialBubble_integral_zero, referenceUV_spatialBubble_firstMoment_zero]
  change ‖(∫ x in S, F x * B (n+p) x) - ∫ x in S, F x * B n x‖ ≤ _
  have hprod (k : ℕ) : IntegrableOn (fun x => R x * B k x) S :=
    hi (hR.mul (hB k))
  rw [hcancel (n+p), hcancel n, ← integral_sub (hprod (n+p)) (hprod n)]
  simp only [← mul_sub]
  let G := fun x => referenceUV_bubbleWeight 0 x * ‖B (n+p) x - B n x‖
  have hG : Continuous G := by
    apply Continuous.mul _ ((hB (n+p)).sub (hB n)).norm
    unfold referenceUV_bubbleWeight
    fun_prop
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ x in S, A * G x := by
      apply setIntegral_mono_on ((hi (hR.mul ((hB (n+p)).sub (hB n)))).norm)
        (hG.continuousOn.integrableOn_compact (isCompact_closedBall _ _) |>.const_mul A)
        measurableSet_closedBall
      intro x hx
      change ‖R x * (B (n+p) x - B n x)‖ ≤ A * G x
      rw [norm_mul]
      refine (mul_le_mul_of_nonneg_right (ht x hx) (norm_nonneg _)).trans ?_
      simp only [G, referenceUV_bubbleWeight, mul_zero, zero_mul, Real.exp_zero, mul_one]
      have hx₁ : 1 ≤ (1 + ‖x‖)^2 := by nlinarith [norm_nonneg x]
      rw [← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (by positivity) hx₁
    _ = A * ∫ x in S, G x := integral_const_mul _ _
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (hmoment L hL M' h n p ω 0 hh hM' hstop hκ.le) hA

/-- A smooth test with bounded Hessian supplies the needed Taylor
bound on the displacement chart. The estimate also holds for every
translated test with the same Hessian bound. -/
theorem referenceUV_quadraticTest_taylorBound
    (F : (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 2 F) (A : ℝ)
    (hess : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ A) (z x : ℝ × ℝ) :
    ‖F (z+x) - F z - fderiv ℝ F z x‖ ≤ A * ‖x‖^2 := by
  have ht := referenceUV_bubbleTaylor F hF z (-x)
  simp only [sub_neg_eq_add, neg_neg] at ht
  rw [ht]
  refine (norm_integral_le_of_norm_le_const (C := A * ‖x‖^2) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    have hcoef : |1-t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hcoef).trans ?_
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_right (hess _) (by positivity)
  · simp [measureReal_def]

/-- The pinned free two-source pairing has the same bubble readout as
the two connected Wick insertions on the common Fourier carrier. -/
theorem referenceUV_freeConnectedDensity_pair_eq_spatialBubblePairing
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool)
    (F : (ℝ × ℝ) → ℂ) :
    let E := gaussianCovarianceFunctional
      (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
    let X := referenceUV_positionDensity L hL M ω
    (∫ x in Metric.closedBall (0 : ℝ × ℝ) (L/2),
      F x * (E (X x * X 0) - E (X x) * E (X 0))) =
      referenceUV_spatialBubblePairing L hL M h n ω F := by
  dsimp only
  unfold referenceUV_spatialBubblePairing
  apply setIntegral_congr_fun measurableSet_closedBall
  intro x _
  simpa only [sub_zero] using congrArg (F x * ·)
    (referenceUV_connected_positionDensity_eq_spatialBubble L hL M h n ω x 0)

/-- The free connected pairing of opposite chiralities vanishes on
the entire displacement chart, including the coincidence point. -/
theorem referenceUV_freeConnectedDensity_oppositeChiralities
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (ω ν : Bool) (hων : ω ≠ ν) (x y : ℝ × ℝ) :
    let E := gaussianCovarianceFunctional
      (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
    let X := referenceUV_positionDensity L hL M ω x
    let Y := referenceUV_positionDensity L hL M ν y
    E (X*Y) - E X * E Y = 0 := by
  dsimp only
  let K := referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let E := gaussianCovarianceFunctional (-K)
  let p := referenceUV_positionProbe L hL M
  let X := referenceUV_positionDensity L hL M ω x
  let Y := referenceUV_positionDensity L hL M ν y
  let Q := fun a b z z' => ∑ i, ∑ j, p a z i * (-K) i j * p b (-z') j
  have hdiag (a b : Bool) (z z' : ℝ × ℝ) (hab : a ≠ b) : Q a b z z' = 0 := by
    unfold Q
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst j
      by_cases hi : (referenceDensityTorusDecode L hL M i).1 = a
      · have hne : (referenceDensityTorusDecode L hL M i).1 ≠ b := hi ▸ hab
        simp [p, referenceUV_positionProbe, hne]
      · simp [p, referenceUV_positionProbe, hi]
    · simp [K, referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ hij]
  have hsingle (a : Bool) (z : ℝ × ℝ) :
      E (referenceUV_positionDensity L hL M a z) = Q a a z z := by
    simpa only [E, Q, p, referenceUV_positionDensity, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Matrix.det_fin_one, Matrix.of_apply] using
      referenceUV_wick_densityProbes (-K) (fun _ : Fin 1 => p a z) (fun _ : Fin 1 => p a (-z))
  have htwo : E (X*Y) = Q ω ω x x * Q ν ν y y - Q ω ν x y * Q ν ω y x := by
    simpa only [E, Q, p, X, Y, referenceUV_positionDensity, List.ofFn_succ, List.ofFn_zero,
      List.prod_cons, List.prod_nil, mul_one, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_succ] using
      referenceUV_wick_densityProbes (-K) (![p ω x, p ν y]) (![p ω (-x), p ν (-y)])
  change E (X*Y) - E X * E Y = _
  rw [htwo, hdiag ω ν x y hων, zero_mul, sub_zero, hsingle, hsingle, sub_self]

private theorem referenceUV_quadraticFreePairing_cutoff
    (L : ℝ) (hL : 0 < L) (M : ℕ → ℕ) (hM : ∀ N, N ≤ M N)
    (ω : Bool) (F : (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 2 F)
    (A : ℝ) (hA : 0 ≤ A) (hess : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ A)
    (c : ℕ → ℕ → ℂ)
    (hfree : ∀ N, c N 0 = referenceUV_spatialBubblePairing L hL (M N) 0 N ω F) :
    ∃ C : ℝ, 0 < C ∧ c 0 0 = 0 ∧
      ∀ N N', N ≤ N' → ‖c N' 0 - c N 0‖ ≤ A*C*(1/4 : ℝ)^N := by
  obtain ⟨C, hC, hcut⟩ := referenceUV_spatialBubblePairing_cutoff_of_taylorBound L hL
  refine ⟨C, hC, ?_, ?_⟩
  · simp [hfree, referenceUV_spatialBubblePairing, referenceUV_spatialBubble, referenceUV_spatialBand]
  · intro N N' hle
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [hfree, hfree]
    have hstep := hcut L hL (M N) (M (N+p)) 0 N p ω F (fderiv ℝ F 0) A
      le_rfl (by simpa only [zero_add] using (Int.ofNat_le.mpr (hM N)))
      (by simpa only [zero_add] using (Int.ofNat_le.mpr (hM (N+p))))
      (by simp) hF.continuous hA
      (fun x _ => by simpa using referenceUV_quadraticTest_taylorBound F hF A hess 0 x)
    have hpow : ((2 : ℝ) ^ (N : ℤ))⁻¹ ^ 2 = (1/4 : ℝ)^N := by
      rw [zpow_natCast, ← inv_pow, ← pow_mul, Nat.mul_comm N 2, pow_mul,
        show (2 : ℝ)⁻¹^2 = 1/4 by norm_num]
    simpa only [zero_add, hpow] using hstep

/-- For the quadratic scalar, a comparison only at strictly positive
orders in the coupling suffices once the free coefficient is read
as the connected bubble. -/
theorem referenceUV_quadraticPairing_analyticCutoffLimit_of_positiveOrders
    (L : ℝ) (hL : 0 < L) (M : ℕ → ℕ) (hM : ∀ N, N ≤ M N)
    (ω : Bool) (F : (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 2 F)
    (A : ℝ) (hA : 0 ≤ A) (hess : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ A)
    (c : ℕ → ℕ → ℂ)
    (hfree : ∀ N, c N 0 = referenceUV_spatialBubblePairing L hL (M N) 0 N ω F)
    (R : ℝ≥0) (hR : 0 < R)
    (D θ : ℝ) (hθ₀ : 1/4 ≤ θ) (hθ₁ : θ < 1)
    (hb : ∀ N r, 0 < r → ‖c N r‖ * (R : ℝ)^r ≤ D)
    (hd : ∀ N N' r, N ≤ N' → 0 < r →
      ‖c N' r - c N r‖ * (R : ℝ)^r ≤ D * θ^N) :
    ∃ b : ℕ → ℂ,
      (∀ r, Tendsto (fun N => c N r) atTop (𝓝 (b r))) ∧
      let U := Metric.ball (0 : ℂ) R
      let Fcut := fun N (g : ℂ) => ∑' r, c N r * g^r
      let Flim := fun g : ℂ => ∑' r, b r * g^r
      (∀ N, AnalyticOnNhd ℂ (Fcut N) U) ∧ AnalyticOnNhd ℂ Flim U ∧
        TendstoLocallyUniformlyOn Fcut Flim atTop U := by
  obtain ⟨C, hC, hzero, hquad⟩ :=
    referenceUV_quadraticFreePairing_cutoff L hL M hM ω F hF A hA hess c hfree
  apply referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise c R hR (max (A*C) D) θ
    (by linarith) hθ₁
  · intro N r
    cases r with
    | zero =>
      have hn := hquad 0 N (Nat.zero_le N)
      simp only [hzero, sub_zero, pow_zero, mul_one] at hn
      simpa only [pow_zero, mul_one] using hn.trans (le_max_left _ D)
    | succ r =>
      exact (hb N (r+1) (Nat.succ_pos _)).trans (le_max_right _ _)
  · intro N N' r hle
    cases r with
    | zero =>
      simp only [pow_zero, mul_one]
      refine (hquad N N' hle).trans ?_
      exact mul_le_mul (le_max_left _ _) (pow_le_pow_left₀ (by norm_num) hθ₀ _)
        (by positivity) (le_trans (mul_nonneg hA hC.le) (le_max_left _ _))
    | succ r =>
      exact (hd N N' (r+1) hle (Nat.succ_pos _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) _))

/-- Analyticity of the tested quadratic scalar follows from its
trace equation and variation bounds on the trace and smoothed scalar.
The order-zero pairing is treated by the free bubble cutoff estimate. -/
theorem referenceUV_quadraticPairing_analyticCutoffLimit_of_traceProduct
    (L : ℝ) (hL : 0 < L) (M : ℕ → ℕ) (hM : ∀ N, N ≤ M N)
    (ω : Bool) (F : (ℝ × ℝ) → ℂ) (hF : ContDiff ℝ 2 F)
    (A : ℝ) (hA : 0 ≤ A) (hess : ∀ z, ‖iteratedFDeriv ℝ 2 F z‖ ≤ A)
    (c y t : ℕ → ℕ → ℂ)
    (hfree : ∀ N, c N 0 = referenceUV_spatialBubblePairing L hL (M N) 0 N ω F)
    (R : ℝ≥0) (hR : 0 < R)
    (B T Dᵧ Dₜ θ : ℝ) (hT : 0 ≤ T) (hDᵧ : 0 ≤ Dᵧ) (hDₜ : 0 ≤ Dₜ)
    (hθ₀ : 1/4 ≤ θ) (hθ₁ : θ < 1)
    (hsmall : (R : ℝ) * B ≤ 1/2)
    (hstep : ∀ N (r : ℕ), ((r : ℝ)+1) • c N (r+1) =
      t N r + ∑ i ∈ Finset.range (r+1), c N (r-i) * y N i)
    (htrace : ∀ N r, ‖t N r‖ * (R : ℝ)^r ≤ T)
    (hsmoothed : ∀ N r, (∑ i ∈ Finset.range (r+1), ‖y N i‖ * (R : ℝ)^i) ≤ B)
    (htraceDiff : ∀ N N' r, N ≤ N' → ‖t N' r - t N r‖ * (R : ℝ)^r ≤ Dₜ * θ^N)
    (hsmoothedDiff : ∀ N N' r, N ≤ N' →
      (∑ i ∈ Finset.range (r+1), ‖y N' i - y N i‖ * (R : ℝ)^i) ≤ Dᵧ * θ^N) :
    ∃ b : ℕ → ℂ,
      (∀ r, Tendsto (fun N => c N r) atTop (𝓝 (b r))) ∧
      let U := Metric.ball (0 : ℂ) R
      let Fcut := fun N (g : ℂ) => ∑' r, c N r * g^r
      let Flim := fun g : ℂ => ∑' r, b r * g^r
      (∀ N, AnalyticOnNhd ℂ (Fcut N) U) ∧ AnalyticOnNhd ℂ Flim U ∧
        TendstoLocallyUniformlyOn Fcut Flim atTop U := by
  obtain ⟨C, hC, hzero, hquad₀⟩ :=
    referenceUV_quadraticFreePairing_cutoff L hL M hM ω F hF A hA hess c hfree
  have hθ : 0 ≤ θ := by linarith
  have hquad (N N' : ℕ) (hle : N ≤ N') : ‖c N' 0 - c N 0‖ ≤ A*C*θ^N :=
    (hquad₀ N N' hle).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hθ₀ _) (by positivity))
  have hR' : 0 < (R : ℝ) := hR
  let K := 2*(A*C+(R : ℝ)*T)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hc (N r : ℕ) : ‖c N r‖ * (R : ℝ)^r ≤ K := by
    apply referenceUV_quadraticTraceProduct_orders_of_recurrence (c N) (y N) (t N)
      (R : ℝ) B T K hR' hK _ _ (htrace N) (hsmoothed N) (hstep N) r
    · have hb := mul_le_mul_of_nonneg_right hsmall hK
      dsimp [K] at hb ⊢
      nlinarith [mul_nonneg hA hC.le]
    · have hb := hquad 0 N (Nat.zero_le N)
      simp only [hzero, sub_zero, pow_zero, mul_one] at hb
      exact hb.trans (by dsimp [K]; nlinarith [mul_nonneg hA hC.le, mul_nonneg hR'.le hT])
  let D := 2*(A*C+(R : ℝ)*(Dₜ+K*Dᵧ))
  apply referenceUV_sourcePairing_analyticCutoffLimit_of_pairwise c R hR (max K D) θ hθ hθ₁
  · intro N r
    exact (hc N r).trans (le_max_left _ _)
  · intro N N' r hle
    have hb := referenceUV_quadraticTraceProduct_difference_of_recurrence
      (c N) (c N') (y N) (y N') (t N) (t N') (R : ℝ) B K
      (A*C*θ^N) (Dᵧ*θ^N) (Dₜ*θ^N) hR' hK
      (by positivity) (by positivity) (by positivity) hsmall
      (hquad N N' hle) (hc N) (hsmoothed N') (fun k => hsmoothedDiff N N' k hle)
      (fun k => htraceDiff N N' k hle) (hstep N) (hstep N') r
    refine hb.trans ?_
    rw [show 2*(A*C*θ^N+(R : ℝ)*(Dₜ*θ^N+K*(Dᵧ*θ^N))) = D*θ^N by dsimp [D]; ring]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hθ _)

end TiltedIsing.Impl.RG
