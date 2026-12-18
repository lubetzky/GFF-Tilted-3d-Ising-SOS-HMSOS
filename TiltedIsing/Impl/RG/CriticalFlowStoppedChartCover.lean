-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSectorLiquidChart
import TiltedIsing.Impl.Transfer.FreeWeightUniform

public section

namespace TiltedIsing.Impl.RG

open Lozenge Set Transfer

/-- At the prescribed momentum, the two phases determine the differences in
weights up to the free zero ray. Max normalization fixes that ray. -/
theorem kasteleynSymbol_at_orientedFermiMomentum_injective (ρ : OpenDensitySimplex) :
    Function.Injective (fun w => kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ)) := by
  intro w v h
  let f := coefficientRgOrientedFreeWeights ρ
  let η := openDensitySimplexReverse ρ
  let A := freeFermiPhase η 0
  let B := freeFermiPhase η 1
  let p := coefficientRgOrientedFermiMomentum ρ
  have ha : Complex.exp (Complex.I * (p.1 : ℂ)) = A := by
    simp [p, A, η, coefficientRgOrientedFermiMomentum_eq, freeFermiPhase, mul_comm]
  have hb : Complex.exp (Complex.I * (p.2 : ℂ)) = B := by
    simp [p, B, η, coefficientRgOrientedFermiMomentum_eq, freeFermiPhase, mul_comm]
  have hf : kasteleynSymbol f p = 0 := by
    rw [show p = liquidRootPlus f from (coefficientRgOrientedFreeWeights_roots ρ).1.symm]
    exact kasteleynSymbol_liquidRootPlus_zero f
  change kasteleynSymbol w p = kasteleynSymbol v p at h
  simp only [kasteleynSymbol, ha, hb] at h hf
  let t := (w.a - v.a) / f.a
  have ht : w.a - v.a = t * f.a := ((div_mul_cancel₀ _ f.a_pos.ne')).symm
  let d := w.b - v.b - t * f.b
  let e := w.c - v.c - t * f.c
  have hz : (d : ℂ) * A + (e : ℂ) * B = 0 := by
    have hta : (↑w.a : ℂ) - ↑v.a = (t : ℂ) * ↑f.a := by exact_mod_cast ht
    dsimp only [d, e]
    push_cast
    linear_combination h - (t : ℂ) * hf - hta
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_im, Complex.mul_im, zero_mul, sub_zero, add_zero, Complex.zero_re,
    Complex.zero_im] at hr hi
  have hdet : 0 < A.re * B.im - A.im * B.re := by
    rw [show A.re * B.im - A.im * B.re = _ from freeFermiPhase_determinant η]
    exact freeFermiPhase_determinant_pos η
  have hd : d = 0 := (mul_eq_zero.mp
    (show d * (A.re * B.im - A.im * B.re) = 0 by
      linear_combination B.im * hr - B.re * hi)).resolve_right hdet.ne'
  have he : e = 0 := (mul_eq_zero.mp
    (show e * (A.re * B.im - A.im * B.re) = 0 by
      linear_combination A.re * hi - A.im * hr)).resolve_right hdet.ne'
  have hlt {W V : LiquidHoneycombWeights} (hA : W.a < V.a) (hB : W.b < V.b)
      (hC : W.c < V.c) : False := by
    have hmax : max W.a (max W.b W.c) < max V.a (max V.b V.c) := by
      apply max_lt
      · exact hA.trans_le (le_max_left _ _)
      · apply max_lt
        · exact hB.trans_le ((le_max_left _ _).trans (le_max_right _ _))
        · exact hC.trans_le ((le_max_right _ _).trans (le_max_right _ _))
    rw [W.max_eq_one, V.max_eq_one] at hmax
    exact (lt_irrefl _) hmax
  dsimp only [d] at hd
  dsimp only [e] at he
  have htzero : t = 0 := by
    rcases lt_trichotomy t 0 with hn | h₀ | hp
    · exact (hlt (W := w) (V := v) (by linarith only [ht, mul_neg_of_neg_of_pos hn f.a_pos])
        (by linarith only [hd, mul_neg_of_neg_of_pos hn f.b_pos])
        (by linarith only [he, mul_neg_of_neg_of_pos hn f.c_pos])).elim
    · exact h₀
    · exact (hlt (W := v) (V := w) (by linarith only [ht, mul_pos hp f.a_pos])
        (by linarith only [hd, mul_pos hp f.b_pos])
        (by linarith only [he, mul_pos hp f.c_pos])).elim
  simp only [htzero, zero_mul, sub_zero, sub_eq_zero] at ht hd he
  cases w
  cases v
  cases ht
  cases hd
  cases he
  rfl

/-- An exact symbol chart on a common disc contains a uniform closed
log-weight ball around every free center in the compact density set. -/
theorem coefficientRgFixedZeroLogCover_of_symbolChart
    (Q : Set OpenDensitySimplex) (hQ : IsCompact Q) (W : CoefficientRgCompactLiquidWeightSet)
    {ε : ℝ} (hε : 0 < ε)
    (hChart : ∀ ρ ∈ Q, ∀ z : ℂ, ‖z‖ < ε → ∃ w ∈ W.weights,
      kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) = z) :
    ∃ r > (0 : ℝ), ∀ ρ ∈ Q,
      Metric.closedBall (coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)) r ⊆
        interior (coefficientRgLogLiquidCoordinates '' W.weights) := by
  let A (ρ : OpenDensitySimplex) := freeFermiPhase (openDensitySimplexReverse ρ) 0
  let B (ρ : OpenDensitySimplex) := freeFermiPhase (openDensitySimplexReverse ρ) 1
  let p (ρ : OpenDensitySimplex) (u : ℝ × ℝ) :=
    (1 : ℂ) + (Real.exp u.1 : ℂ) * A ρ + (Real.exp u.2 : ℂ) * B ρ
  let l (ρ : OpenDensitySimplex) := coefficientRgLogLiquidCoordinates (coefficientRgOrientedFreeWeights ρ)
  have hReverse : Continuous openDensitySimplexReverse := by
    apply Continuous.subtype_mk
    exact continuous_pi fun i => (continuous_apply (Fin.rev i)).comp continuous_subtype_val
  have hExp (ρ : OpenDensitySimplex) :
      Complex.exp (Complex.I * ((coefficientRgOrientedFermiMomentum ρ).1 : ℂ)) = A ρ ∧
      Complex.exp (Complex.I * ((coefficientRgOrientedFermiMomentum ρ).2 : ℂ)) = B ρ := by
    simp [A, B, coefficientRgOrientedFermiMomentum_eq, freeFermiPhase, mul_comm]
  have hSym (w : LiquidHoneycombWeights) (ρ : OpenDensitySimplex) :
      kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) =
        (w.a : ℂ) * p ρ (coefficientRgLogLiquidCoordinates w) := by
    rw [kasteleynSymbol, (hExp ρ).1, (hExp ρ).2]
    simp only [p, coefficientRgLogLiquidCoordinates, Real.exp_log (div_pos w.b_pos w.a_pos),
      Real.exp_log (div_pos w.c_pos w.a_pos)]
    push_cast
    field_simp [show (w.a : ℂ) ≠ 0 by exact_mod_cast w.a_pos.ne']
  have hCont : Continuous (fun t : OpenDensitySimplex × (ℝ × ℝ) => p t.1 t.2) := by
    have hA := (continuous_freeFermiPhase 0).comp (hReverse.comp
      (continuous_fst : Continuous (Prod.fst : OpenDensitySimplex × (ℝ × ℝ) → OpenDensitySimplex)))
    have hB := (continuous_freeFermiPhase 1).comp (hReverse.comp
      (continuous_fst : Continuous (Prod.fst : OpenDensitySimplex × (ℝ × ℝ) → OpenDensitySimplex)))
    have hE₁ := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_snd : Continuous (Prod.snd :
      OpenDensitySimplex × (ℝ × ℝ) → ℝ × ℝ)).fst)
    have hE₂ := Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_snd : Continuous (Prod.snd :
      OpenDensitySimplex × (ℝ × ℝ) → ℝ × ℝ)).snd)
    exact (continuous_const.add (hE₁.mul hA)).add (hE₂.mul hB)
  let V : Set (OpenDensitySimplex × (ℝ × ℝ)) :=
    {t | ‖p t.1 t.2‖ < ε} ∩ Prod.snd ⁻¹' coefficientRgLiquidLogDomain
  have hV : IsOpen V :=
    (isOpen_lt hCont.norm continuous_const).inter
      (isOpen_coefficientRgLiquidLogDomain.preimage continuous_snd)
  let f (t : OpenDensitySimplex × (ℝ × ℝ)) := (t.1, l t.1 + t.2)
  have hfCont : Continuous f := continuous_fst.prodMk
    ((continuous_coefficientRgFreeLogWeights.comp continuous_fst).add continuous_snd)
  have hSub : Q ×ˢ ({0} : Set (ℝ × ℝ)) ⊆ f ⁻¹' V := by
    rintro ⟨ρ, v⟩ ⟨_, hv⟩
    have hv₀ : v = 0 := mem_singleton_iff.mp hv
    subst v
    let w := coefficientRgOrientedFreeWeights ρ
    have hf : kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ) = 0 := by
      rw [← (coefficientRgOrientedFreeWeights_roots ρ).1]
      exact kasteleynSymbol_liquidRootPlus_zero w
    have hzero : p ρ (l ρ) = 0 := by
      rw [hSym] at hf
      exact (mul_eq_zero.mp hf).resolve_left (by exact_mod_cast w.a_pos.ne')
    refine ⟨by simpa [f, hzero] using hε, ?_⟩
    change l ρ + 0 ∈ coefficientRgLiquidLogDomain
    rw [add_zero]
    change 1 < Real.exp (Real.log (w.b / w.a)) + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.b / w.a)) < 1 + Real.exp (Real.log (w.c / w.a)) ∧
      Real.exp (Real.log (w.c / w.a)) < 1 + Real.exp (Real.log (w.b / w.a))
    rw [Real.exp_log (div_pos w.b_pos w.a_pos), Real.exp_log (div_pos w.c_pos w.a_pos)]
    rw [← div_self w.a_pos.ne', ← add_div, ← add_div, ← add_div]
    exact ⟨div_lt_div_of_pos_right w.a_lt w.a_pos,
      div_lt_div_of_pos_right w.b_lt w.a_pos, div_lt_div_of_pos_right w.c_lt w.a_pos⟩
  obtain ⟨U, D, _, hD, hQU, hzero, hUD⟩ :=
    generalized_tube_lemma hQ isCompact_singleton (hV.preimage hfCont) hSub
  obtain ⟨r, hr, hrD⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds (hzero (mem_singleton 0)))
  refine ⟨r / 2, half_pos hr, fun ρ hρ => ?_⟩
  let Vρ := (fun u => (ρ, u)) ⁻¹' V
  have hVρ : IsOpen Vρ := hV.preimage (continuous_const.prodMk continuous_id)
  have hImage : Vρ ⊆ coefficientRgLogLiquidCoordinates '' W.weights := by
    intro u hu
    obtain ⟨huSmall, huLiquid⟩ := hu
    obtain ⟨w, hw⟩ := coefficientRg_exists_weights_of_mem_liquidLogDomain u huLiquid
    have hSymEq := hSym w ρ
    rw [hw] at hSymEq
    have hSmall : ‖kasteleynSymbol w (coefficientRgOrientedFermiMomentum ρ)‖ < ε := by
      rw [hSymEq, norm_mul, Complex.norm_real, Real.norm_of_nonneg w.a_pos.le]
      have hwa : w.a ≤ 1 := w.max_eq_one ▸ le_max_left w.a (max w.b w.c)
      exact (mul_le_of_le_one_left (norm_nonneg _) hwa).trans_lt huSmall
    obtain ⟨v, hv, heq⟩ := hChart ρ hρ _ hSmall
    exact ⟨v, hv, (congrArg coefficientRgLogLiquidCoordinates
      (kasteleynSymbol_at_orientedFermiMomentum_injective ρ heq)).trans hw⟩
  intro u hu
  apply interior_maximal hImage hVρ
  have huD : u - l ρ ∈ D := by
    apply hrD
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    exact hu.trans_lt (half_lt_self hr)
  have huV : f (ρ, u - l ρ) ∈ V := hUD ⟨hQU hρ, huD⟩
  change (ρ, u) ∈ V
  simpa only [f, add_sub_cancel] using huV

end TiltedIsing.Impl.RG
