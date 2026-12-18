-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorRatioLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorJetGram
import Mathlib.Tactic

/-! # Scale-one Gram vectors at the positions of a common lift -/

public section

open scoped InnerProductSpace ComplexConjugate

namespace TiltedIsing.Impl.Reference.GMT20Parameters

open TiltedIsing.Impl.RG SiteCluster

variable (P : GMT20Parameters) (c0 : ℝ)

private noncomputable def liftedAmplitude (L : ℝ) (z : ℂ) (plus : Bool) (w : ℤˣ)
    (a : TaylorJetOrder) (x : ℝ × ℝ) (n : ℤ × ℤ) : ℂ :=
  let q := adaptedMode L n
  let m := P.probeSymbolScale c0 L 0 z w n
  let f := signedProbePhase plus q x * taylorJetMultiplier a q
  if plus then (L⁻¹ : ℝ) * sqrtPhase m * f
  else ((L⁻¹ * Real.sqrt ‖m‖ : ℝ) : ℂ) * conj f

/-- The Fourier Gram vector at an arbitrary lift position keeps its
chirality and jet-order labels. Position enters only in unit phases. -/
noncomputable def liftedTaylorShellGram (L : ℝ) (z : ℂ) (plus : Bool) (w : ℤˣ)
    (a : TaylorJetOrder) (x : ℝ × ℝ) : CorrectGramSpace :=
  chirEmbed w (∑ n ∈ irModes c0 L, liftedAmplitude P c0 L z plus w a x n • momentumCharacter n)

private theorem norm_signedProbePhase (plus : Bool) (q x : ℝ × ℝ) :
    ‖signedProbePhase plus q x‖ = 1 := by
  simp [signedProbePhase, Complex.norm_exp_I_mul_ofReal]

/-- The norm at an arbitrary lift agrees with the norm on one grid
site, because all position phases have modulus one. -/
theorem norm_liftedTaylorShellGram_eq_grid (L : ℝ) (z : ℂ) (plus : Bool) (w : ℤˣ)
    (a : TaylorJetOrder) (x : ℝ × ℝ) :
    ‖P.liftedTaylorShellGram c0 L z plus w a x‖ = ‖P.taylorJetGram c0 L 1 0 z plus (((0, 0), w), a)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [liftedTaylorShellGram, taylorJetGram, norm_chirEmbed, norm_chirEmbed,
    ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    orthonormal_momentumCharacter.inner_sum, orthonormal_momentumCharacter.inner_sum,
    RCLike.re_to_complex, RCLike.re_to_complex, Complex.re_sum, Complex.re_sum]
  simp_rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  refine Finset.sum_congr rfl fun n _ => ?_
  cases plus <;>
    simp only [liftedAmplitude, taylorJetGramAmplitude, Bool.false_eq_true, ite_false, ite_true,
      norm_mul, RCLike.norm_conj, norm_inv, norm_samplePhase, norm_signedProbePhase, inv_one, one_mul]

/-- The two lift vectors represent the complete scale-one torus jet line. -/
theorem inner_liftedTaylorShellGram (L : ℝ) (hL : L ≠ 0) (z : ℂ) (w w' : ℤˣ)
    (a b : TaylorJetOrder) (x y : ℝ × ℝ) :
    ⟪P.liftedTaylorShellGram c0 L z false w a x,
      P.liftedTaylorShellGram c0 L z true w' b y⟫_ℂ =
      if w = w' then torusProbeKernel c0 L (P.taylorShellSymbol c0 z w a b) (y-x) else 0 := by
  classical
  rw [liftedTaylorShellGram, liftedTaylorShellGram, inner_chirEmbed]
  split_ifs with hw
  · subst w'
    rw [orthonormal_momentumCharacter.inner_sum, torusProbeKernel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    let q := adaptedMode L n
    have hphase : signedProbePhase false q x * signedProbePhase true q y =
        signedProbePhase true q (y - x) := by
      rw [signedProbePhase, signedProbePhase, ← Complex.exp_add, signedProbePhase]
      congr 1
      simp only [Bool.false_eq_true, ite_false, ite_true, momentumPairing, Prod.fst_neg,
        Prod.snd_neg, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add]
      push_cast
      ring
    let m := P.shellMultiplier c0 0 z w q
    have hm : P.probeSymbolScale c0 L 0 z w n = m := rfl
    simp only [liftedAmplitude, Bool.false_eq_true, ite_false, ite_true, map_mul, RCLike.conj_conj,
      Complex.conj_ofReal, hm, taylorShellSymbol]
    change ((L⁻¹ * Real.sqrt ‖m‖ : ℝ) : ℂ) *
      (signedProbePhase false q x * taylorJetMultiplier a q) *
      ((L⁻¹ : ℝ) * sqrtPhase m * (signedProbePhase true q y * taylorJetMultiplier b q)) =
      (((L^2)⁻¹ : ℝ) : ℂ) *
        (taylorJetMultiplier a q * taylorJetMultiplier b q * m * signedProbePhase true q (y-x))
    rw [← hphase]
    push_cast
    rw [← inv_pow]
    linear_combination (norm := ring)
      (((L : ℂ)⁻¹)^2 * signedProbePhase false q x * signedProbePhase true q y *
        taylorJetMultiplier a q * taylorJetMultiplier b q) * sqrt_mul_sqrtPhase m
  · rfl

/-- The lift Gram norms have a common scale-one bound, with no restriction
on the positions of the lifts. -/
theorem norm_liftedTaylorShellGram_le (hc : 0 < c0) {L : ℝ} (hL : 0 < L)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) (plus : Bool) (w : ℤˣ) (a : TaylorJetOrder) (x : ℝ × ℝ) :
    ‖P.liftedTaylorShellGram c0 L z plus w a x‖ ≤
      Real.sqrt (192 * c0 / (Real.pi^2 * P.sqrtDisc)) * (max 1 c0)^4 := by
  rw [P.norm_liftedTaylorShellGram_eq_grid c0]
  let p := taylorJetEquiv 1 (((0, 0), w), a)
  have h := P.norm_normalizedTaylorJetGram_le c0 hc hL 1 0 hz plus p
  simpa [normalizedTaylorJetGram, taylorJetFieldScale, p] using h

end TiltedIsing.Impl.Reference.GMT20Parameters
