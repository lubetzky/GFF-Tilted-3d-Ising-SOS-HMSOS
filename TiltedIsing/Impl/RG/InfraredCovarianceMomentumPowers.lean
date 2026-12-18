-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.InfraredCovarianceRemainderDecay
public import TiltedIsing.Impl.RG.InfraredCovarianceSpatialDerivatives
import Mathlib.Tactic

/-! # Momentum monomials preserve uniform shell Gevrey bounds

Multiplication by momentum corresponds to actual spatial differentiation
(the proof of Lemma 5.18 [`lem:infrared-covariance`]). All constants in the uniform statements precede the
scale and flavor parameters.
-/

public section
open MeasureTheory Filter
open scoped ContDiff Topology FourierTransform
namespace TiltedIsing.Impl.RG

/-- A linear momentum factor has factorial-square jets on the fixed ball. -/
theorem infrared_linear_coordinate_jets (l : (ℝ × ℝ) →L[ℝ] ℂ)
    (q : ℝ × ℝ) (hq : ‖q‖ ≤ 2) (a b : ℕ) :
    ‖shellMultiPartial l (a, b) q‖ ≤
      (2 * ‖l‖ + 1) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ l.contDiff.contDiffOn
    q (Set.mem_univ q) a b).trans
  generalize a + b = n
  rcases n with _ | n
  · simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_pow, mul_one]
    exact (l.le_opNorm q).trans (by nlinarith [norm_nonneg l])
  rcases n with _ | n
  · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, l.fderiv]
    norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
    nlinarith [norm_nonneg l]
  · have hz : ‖iteratedFDeriv ℝ (n + 1 + 1) l q‖ = 0 := by
      rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
      rw [show fderiv ℝ (⇑l) = (fun _ => l) by funext y; exact l.fderiv]
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    rw [hz]
    positivity

/-- Local coordinate Gevrey bounds on the radius-two ball. -/
@[expose] def InfraredBallJets (f : ℝ × ℝ → ℂ) (A B : ℝ) : Prop :=
  ∀ q, ‖q‖ ≤ 2 → ∀ a b, ‖shellMultiPartial f (a, b) q‖ ≤
    A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2

/-- Products preserve the local bounds with constants independent of the point. -/
theorem infraredBallJets_mul {f g : ℝ × ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {A B C R : ℝ} (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hR : 0 < R)
    (hfj : InfraredBallJets f A B) (hgj : InfraredBallJets g C R) :
    InfraredBallJets (fun q => f q * g q) (A * C) (2 * (B + R)) := by
  intro q hq a b
  apply shellMultiPartial_mul_gevreyTwo_bound isOpen_univ hf.contDiffOn hg.contDiffOn
    q (Set.mem_univ q) A C (B + R) hA.le hC.le (by positivity)
  · intro u v
    exact (hfj q hq u v).trans (by gcongr; linarith)
  · intro u v
    exact (hgj q hq u v).trans (by gcongr; linarith)

/-- Every fixed power of a linear momentum factor has uniform local jets. -/
theorem infrared_linear_pow_ball_jets (l : (ℝ × ℝ) →L[ℝ] ℂ) (n : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ InfraredBallJets (fun q => (l q) ^ n) A B := by
  induction n with
  | zero =>
    refine ⟨1, 1, by positivity, by positivity, ?_⟩
    intro q hq a b
    apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ
      (contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ × ℝ => (1 : ℂ))).contDiffOn
      q (Set.mem_univ q) a b).trans
    cases h : a + b with
    | zero => simp [norm_iteratedFDeriv_zero]
    | succ n => simp [iteratedFDeriv_succ_const]
  | succ n ih =>
    obtain ⟨A, B, hA, hB, hj⟩ := ih
    refine ⟨A * (2 * ‖l‖ + 1), 2 * (B + 1), by positivity, by positivity, ?_⟩
    have hl : InfraredBallJets l (2 * ‖l‖ + 1) 1 := by
      intro q hq a b
      simpa using infrared_linear_coordinate_jets l q hq a b
    simpa only [pow_succ] using infraredBallJets_mul (l.contDiff.pow n) l.contDiff
      hA hB (by positivity) (by positivity) hj hl

/-- The spatial derivative multiplier in the source's positive-phase convention. -/
@[expose] noncomputable def infraredMomentumPower (a b : ℕ) (q : ℝ × ℝ) : ℂ :=
  (Complex.I * (q.1 : ℂ)) ^ a * (Complex.I * (q.2 : ℂ)) ^ b

/-- Momentum monomials are smooth. -/
theorem infraredMomentumPower_contDiff (a b : ℕ) :
    ContDiff ℝ ∞ (infraredMomentumPower a b) := by
  unfold infraredMomentumPower
  exact ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst)).pow a).mul
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow b)

/-- Each fixed monomial has Gevrey bounds on the common support ball. -/
theorem infraredMomentumPower_ball_jets (a b : ℕ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ InfraredBallJets (infraredMomentumPower a b) A B := by
  let lx : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let ly : (ℝ × ℝ) →L[ℝ] ℂ :=
    (Complex.I • Complex.ofRealCLM).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)
  obtain ⟨A, B, hA, hB, hx⟩ := infrared_linear_pow_ball_jets lx a
  obtain ⟨C, R, hC, hR, hy⟩ := infrared_linear_pow_ball_jets ly b
  exact ⟨A * C, 2 * (B + R), by positivity, by positivity,
    infraredBallJets_mul (lx.contDiff.pow a) (ly.contDiff.pow b) hA hB hC hR hx hy⟩

/-- Uniform Fourier decay survives multiplication by any fixed momentum
monomial. The hypotheses are the already proved shell symbol estimates. -/
theorem infrared_momentumPower_uniform_fourier_decay
    {ι : Type*} (f : ι → ℝ × ℝ → ℂ)
    (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i, Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hj : ∀ i q a b, ‖shellMultiPartial (f i) (a, b) q‖ ≤
      A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2) (a b : ℕ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ i w,
      ‖VectorFourier.fourierIntegral 𝐞 (volume : Measure (ℝ × ℝ))
        momentumPairingCLM.toLinearMap₁₂
        (fun q => infraredMomentumPower a b q * f i q) w‖ ≤
          C * Real.exp (-c * Real.sqrt ‖w‖) := by
  obtain ⟨P, R, hP, hR, hp⟩ := infraredMomentumPower_ball_jets a b
  obtain ⟨C, c, hC, hc, hdec⟩ := infrared_fourierIntegral_uniform_decay
    (Metric.closedBall (0 : ℝ × ℝ) 2) (isCompact_closedBall _ _)
    (P * A) (2 * (R + B)) (by positivity) (by positivity)
  refine ⟨C, c, hC, hc, ?_⟩
  intro i w
  have hprod := infraredBallJets_mul (infraredMomentumPower_contDiff a b) (hf i)
    hP hR hA hB hp (fun q _ u v => hj i q u v)
  have hsprod : Function.support (fun q => infraredMomentumPower a b q * f i q) ⊆
      Metric.closedBall (0 : ℝ × ℝ) 2 :=
    (Function.support_mul_subset_right _ _).trans (hs i)
  have hjprod (u v : ℕ) (q : ℝ × ℝ) :
      ‖shellMultiPartial (fun q => infraredMomentumPower a b q * f i q) (u, v) q‖ ≤
        (P * A) * (2 * (R + B)) ^ (u + v) * (Nat.factorial (u + v) : ℝ) ^ 2 := by
    by_cases hq : ‖q‖ ≤ 2
    · exact hprod q hq u v
    · have hq' : q ∉ Metric.closedBall (0 : ℝ × ℝ) 2 := by simpa using hq
      have hz : (fun q => infraredMomentumPower a b q * f i q) =ᶠ[𝓝 q]
          (fun _ => (0 : ℂ)) := by
        filter_upwards [(Metric.isClosed_closedBall : IsClosed (Metric.closedBall (0 : ℝ × ℝ) 2)).isOpen_compl.mem_nhds hq'] with y hy
        exact Function.notMem_support.mp (fun h => hy (hsprod h))
      simp only [shellMultiPartial, ← infraredDirectionalJet_eq_partialX,
        ← infraredDirectionalJet_eq_partialY]
      rw [(infraredDirectionalJet_congr (1, 0) u
        (infraredDirectionalJet_congr (0, 1) v hz)).eq_of_nhds]
      simp [infraredDirectionalJet_const]
      positivity
  apply hdec _ ((infraredMomentumPower_contDiff a b).mul (hf i)) hsprod
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialX, shellMultiPartial,
      shellPartialYIterate, Nat.add_zero] using hjprod n 0 q
  · intro n q
    simpa only [infraredDirectionalJet_eq_partialY, shellMultiPartial,
      shellPartialXIterate, Nat.zero_add] using hjprod 0 n q

end TiltedIsing.Impl.RG
