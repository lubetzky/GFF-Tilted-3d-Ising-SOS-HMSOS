-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalAbsorbedShellJets
public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetSites
import TiltedIsing.Impl.RG.CoefficientRgShellControlGevrey
import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
import TiltedIsing.Impl.RG.InfraredCovarianceSpatialInterpolation
import TiltedIsing.Impl.Reference.GMT17PureLocalScaleShell

/-! # Uniform position decay with derivatives at both shell endpoints

These are the planar kernels that feed the spatial BBF estimate. Their
common decay rate is fixed before the chirality, normalization ratio, and
endpoint derivative orders, which lie in finite sets.
-/

public section

open MeasureTheory
open scoped ContDiff BigOperators FourierTransform

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG

variable (P : GMT20Parameters) (c0 : ℝ)

/-- The scale-one shell symbol with one coordinate jet at each end. -/
@[expose] noncomputable def taylorShellSymbol (z : ℂ) (w : ℤˣ) (a b : TaylorJetOrder)
    (q : ℝ × ℝ) : ℂ :=
  taylorJetMultiplier a q * taylorJetMultiplier b q * P.shellMultiplier c0 0 z w q

theorem taylorShellSymbol_contDiff (hc : 0 < c0) {z : ℂ} (hz : ‖z‖ ≤ 1 / 2)
    (w : ℤˣ) (a b : TaylorJetOrder) :
    ContDiff ℝ ∞ (P.taylorShellSymbol c0 z w a b) := by
  have hjet (j : TaylorJetOrder) : ContDiff ℝ ∞ (taylorJetMultiplier j) :=
    ((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow _).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow _)
  exact ((hjet a).mul (hjet b)).mul
    (P.contDiff_shellMultiplier c0 hc 0 (hz.trans_lt (by norm_num)) w)

theorem taylorShellSymbol_eq_zero (hc : 0 < c0) (z : ℂ) (w : ℤˣ)
    (a b : TaylorJetOrder) (q : ℝ × ℝ) (hq : c0 ≤ planeNorm q) :
    P.taylorShellSymbol c0 z w a b q = 0 := by
  simp [taylorShellSymbol, P.shellMultiplier_eq_zero_of_le c0 hc 0 z w (by simpa using hq)]

private theorem shell_monomial_uniform_decay (hc : 0 < c0) (i j : ℕ) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w x,
        ‖shellInverseFourierInterpolation
          (fun q => infraredMomentumPower i j q * P.shellMultiplier c0 0 z w q) x‖ ≤
          C * Real.exp (-b * Real.sqrt ‖x‖) := by
  obtain ⟨A, B, hA, hB, hjet⟩ := P.shellMultiplier_zero_uniform_jets c0 hc
  obtain ⟨C, c, hC, hc', h⟩ := shellRescaled_momentumPower_uniform_fourier_decay
    c0 A B hc hA hB i j
  let a : ℝ := (2 * Real.pi)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  refine ⟨a^2 * C, c * Real.sqrt a, by positivity, by positivity, ?_⟩
  intro z hz w x
  have hnorm : ‖(-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))‖ = a * ‖x‖ := by
    have he : (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi)) = a • (-x) := by
      apply Prod.ext <;> simp [a, div_eq_inv_mul]
    rw [he, norm_smul, norm_neg, Real.norm_of_nonneg ha.le]
  have hs : Function.support (P.shellMultiplier c0 0 z w) ⊆
      Metric.closedBall (0 : ℝ × ℝ) c0 := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra! hn
    exact hq (P.shellMultiplier_eq_zero_of_le c0 hc 0 z w
      (by simpa using hn.le.trans (norm_le_planeNorm q)))
  have hterm := h _ (P.contDiff_shellMultiplier c0 hc 0 (hz.trans_lt (by norm_num)) w)
    hs (hjet z hz w) (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))
  rw [hnorm, Real.sqrt_mul ha.le] at hterm
  rw [shellInverseFourierInterpolation_eq_scaledFourierIntegral, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  have e : (((2 * Real.pi) ^ 2 : ℝ)⁻¹) = a ^ 2 := (inv_pow (2 * Real.pi) 2).symm
  rw [e, mul_assoc (a ^ 2) C]
  exact mul_le_mul_of_nonneg_left (by simpa only [neg_mul, mul_assoc] using hterm) (sq_nonneg a)

private theorem taylorShellSymbol_marked_decay_for_orders (hc : 0 < c0)
    (a b : TaylorJetOrder) (m n : ℕ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w x,
        ‖shellInverseFourierInterpolation
          (fun q => infraredMomentumPower m n q * P.taylorShellSymbol c0 z w a b q) x‖ ≤
          C * Real.exp (-d * Real.sqrt ‖x‖) := by
  let i : ℕ := (a.1 : ℕ) + (b.1 : ℕ)
  let j : ℕ := (a.2 : ℕ) + (b.2 : ℕ)
  obtain ⟨C, d, hC, hd, h⟩ := P.shell_monomial_uniform_decay c0 hc (m+i) (n+j)
  refine ⟨C, d, hC, hd, fun z hz w x => ?_⟩
  let u := (Complex.I ^ (i + j))⁻¹
  have hu : ‖u‖ = 1 := by simp [u, norm_pow]
  have he : (fun q => infraredMomentumPower m n q * P.taylorShellSymbol c0 z w a b q) =
      fun q => u * (infraredMomentumPower (m+i) (n+j) q * P.shellMultiplier c0 0 z w q) := by
    funext q
    have hI : Complex.I ^ (i + j) ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
    simp only [taylorShellSymbol, taylorJetMultiplier, infraredMomentumPower, mul_pow, u]
    have he : (Complex.I ^ (i + j))⁻¹ * (Complex.I ^ i * Complex.I ^ j) = 1 := by
      rw [← pow_add, inv_mul_cancel₀ hI]
    calc
      _ = ((Complex.I * (q.1 : ℂ))^m * (Complex.I * (q.2 : ℂ))^n) *
          ((q.1 : ℂ)^i * (q.2 : ℂ)^j) * P.shellMultiplier c0 0 z w q := by
        simp only [i, j, pow_add]; ring
      _ = _ := by
        rw [show ((q.1 : ℂ)^i * (q.2 : ℂ)^j) =
          ((Complex.I ^ (i+j))⁻¹ * (Complex.I^i * Complex.I^j)) *
            ((q.1 : ℂ)^i * (q.2 : ℂ)^j) by rw [he, one_mul]]
        simp only [pow_add]
        ring
  rw [he, shellInverseFourierInterpolation_const_mul, norm_mul, hu, one_mul]
  exact h z hz w x

private theorem taylorShellSymbol_marked_decay (hc : 0 < c0) (m n : ℕ) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b x,
        ‖shellInverseFourierInterpolation
          (fun q => infraredMomentumPower m n q * P.taylorShellSymbol c0 z w a b q) x‖ ≤
          C * Real.exp (-d * Real.sqrt ‖x‖) := by
  classical
  choose C d hC hd h using fun a b =>
    P.taylorShellSymbol_marked_decay_for_orders c0 hc a b m n
  let C₀ := 1 + ∑ a : TaylorJetOrder, ∑ b : TaylorJetOrder, C a b
  let D := 1 + ∑ a : TaylorJetOrder, ∑ b : TaylorJetOrder, (d a b)⁻¹
  have hC₀ : 0 < C₀ := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => (hC a b).le)
  have hD : 0 < D := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => (inv_pos.mpr (hd a b)).le)
  refine ⟨C₀, D⁻¹, hC₀, inv_pos.mpr hD, fun z hz w a b x => (h a b z hz w x).trans ?_⟩
  have hsum {f : TaylorJetOrder → TaylorJetOrder → ℝ} (hf : ∀ a b, 0 ≤ f a b) :
      f a b ≤ 1 + ∑ i : TaylorJetOrder, ∑ j : TaylorJetOrder, f i j := by
    refine (Finset.single_le_sum (fun j _ => hf a j) (Finset.mem_univ b)).trans ?_
    have hh := Finset.single_le_sum (f := fun i => ∑ j : TaylorJetOrder, f i j)
      (fun i _ => Finset.sum_nonneg (fun j _ => hf i j)) (Finset.mem_univ a)
    linarith
  have hdd : D⁻¹ ≤ d a b := by
    have h := hsum (fun a b => (inv_pos.mpr (hd a b)).le)
    exact (inv_le_comm₀ hD (hd a b)).2 h
  apply mul_le_mul (hsum (fun a b => (hC a b).le)) _ (Real.exp_nonneg _) hC₀.le
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_right (neg_le_neg hdd) (Real.sqrt_nonneg _)

/-- The planar derivative shell bounds have constants uniform over the
ratio disc and both endpoint labels. -/
theorem taylorShellSymbol_uniform_decay (hc : 0 < c0) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b x,
        ‖shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a b) x‖ ≤
          C * Real.exp (-d * Real.sqrt ‖x‖) := by
  simpa only [infraredMomentumPower, pow_zero, one_mul] using
    P.taylorShellSymbol_marked_decay c0 hc 0 0

/-- The actual scale-one shell with endpoint labels is differentiable in
its displacement. One further spatial derivative has a uniform decaying
envelope across both endpoint labels, chiralities and the ratio disc. -/
theorem taylorShellSymbol_uniform_spatialDerivative_decay (hc : 0 < c0) :
    ∃ C d : ℝ, 0 < C ∧ 0 < d ∧
      ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → ∀ w a b,
        let f := shellInverseFourierInterpolation (P.taylorShellSymbol c0 z w a b)
        Differentiable ℝ f ∧ ∀ x, ‖fderiv ℝ f x‖ ≤ C * Real.exp (-d * Real.sqrt ‖x‖) := by
  obtain ⟨Cx,dx,hCx,hdx,hx⟩ := P.taylorShellSymbol_marked_decay c0 hc 1 0
  obtain ⟨Cy,dy,hCy,hdy,hy⟩ := P.taylorShellSymbol_marked_decay c0 hc 0 1
  let d := min dx dy
  refine ⟨Cx+Cy,d,add_pos hCx hCy,lt_min hdx hdy,?_⟩
  intro z hz w a b f
  let m := P.taylorShellSymbol c0 z w a b
  have hm := (P.taylorShellSymbol_contDiff c0 hc hz w a b).continuous
  have hs : HasCompactSupport m := by
    dsimp only [m, taylorShellSymbol]
    exact (P.hasCompactSupport_shellMultiplier c0 hc 0 z w).mul_left
  constructor
  · have hF := VectorFourier.differentiable_fourierIntegral momentumPairingCLM
      (hm.integrable_of_hasCompactSupport hs) (infrared_compact_first_moment hm hs)
    have hp : Differentiable ℝ (fun x : ℝ × ℝ =>
        (-x.1 / (2 * Real.pi), -x.2 / (2 * Real.pi))) := by fun_prop
    change Differentiable ℝ (shellInverseFourierInterpolation m)
    have heq : shellInverseFourierInterpolation m = fun x : ℝ × ℝ =>
        (((2 * Real.pi)^2 : ℝ)⁻¹) •
          VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
            momentumPairingCLM.toLinearMap₁₂ m (-x.1/(2*Real.pi), -x.2/(2*Real.pi)) :=
      funext (shellInverseFourierInterpolation_eq_scaledFourierIntegral m)
    rw [heq]
    exact (hF.comp hp).const_smul (((2 * Real.pi)^2 : ℝ)⁻¹)
  · intro x
    let T := fderiv ℝ f x
    have hdx' : ‖T (1,0)‖ ≤ Cx * Real.exp (-d * Real.sqrt ‖x‖) := by
      change ‖fderiv ℝ (shellInverseFourierInterpolation m) x (1,0)‖ ≤ _
      rw [shellInverseFourierInterpolation_directional hm hs]
      have h := hx z hz w a b x
      simp only [infraredMomentumPower, pow_one, pow_zero, mul_one] at h
      simp only [momentumPairing, mul_one, mul_zero, add_zero]
      exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) (Real.sqrt_nonneg _))) hCx.le)
    have hdy' : ‖T (0,1)‖ ≤ Cy * Real.exp (-d * Real.sqrt ‖x‖) := by
      change ‖fderiv ℝ (shellInverseFourierInterpolation m) x (0,1)‖ ≤ _
      rw [shellInverseFourierInterpolation_directional hm hs]
      have h := hy z hz w a b x
      simp only [infraredMomentumPower, pow_one, pow_zero, one_mul] at h
      simp only [momentumPairing, mul_one, mul_zero, zero_add]
      exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) (Real.sqrt_nonneg _))) hCy.le)
    change ‖T‖ ≤ _
    refine T.opNorm_le_bound (by positivity) fun v => ?_
    nth_rw 1 [show v = v.1 • ((1,0) : ℝ × ℝ) + v.2 • ((0,1) : ℝ × ℝ) by
      apply Prod.ext <;> simp]
    simp only [map_add, map_smul]
    refine (norm_add_le _ _).trans ?_
    simp only [norm_smul]
    calc
      _ ≤ ‖v.1‖ * (Cx * Real.exp (-d * Real.sqrt ‖x‖)) +
          ‖v.2‖ * (Cy * Real.exp (-d * Real.sqrt ‖x‖)) :=
        add_le_add (mul_le_mul_of_nonneg_left hdx' (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hdy' (norm_nonneg _))
      _ ≤ ‖v‖ * (Cx * Real.exp (-d * Real.sqrt ‖x‖)) +
          ‖v‖ * (Cy * Real.exp (-d * Real.sqrt ‖x‖)) :=
        add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le _) (by positivity))
          (mul_le_mul_of_nonneg_right (norm_snd_le _) (by positivity))
      _ = _ := by ring

end TiltedIsing.Impl.Reference.GMT20Parameters
