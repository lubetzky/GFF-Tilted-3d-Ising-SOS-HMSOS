-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import Mathlib.Tactic

/-! # The shell-one contour stencil on the receiving plateau -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped Topology

private theorem differentiable_fieldSymbol (c : Fin 4) (A : PlaneField) :
    Differentiable ℝ fun k => fieldSymbol c k A := by
  classical
  unfold fieldSymbol Finsupp.linearCombination
  change Differentiable ℝ fun k => A.sum (fun a v => v • if a.2 = c then positionCharacter (-k) a.1 else 0)
  unfold Finsupp.sum
  refine Differentiable.fun_sum fun a _ => ?_
  by_cases h : a.2 = c
  · simp only [ite_eq_left h, smul_eq_mul, positionCharacter]
    fun_prop
  · simpa only [ite_eq_right h, smul_zero] using
      (differentiable_const (0 : ℂ) : Differentiable ℝ (fun _ : Momentum => (0 : ℂ)))

private theorem differentiable_wordSymbol {n : ℕ} (W : Fin n → PlaneField) (c : Fin n → Fin 4) :
    Differentiable ℝ (wordSymbol W c) := by
  classical
  unfold wordSymbol
  simp only [Matrix.det_apply', Matrix.of_apply]
  apply Differentiable.fun_sum
  intro σ _
  apply Differentiable.const_mul
  let f (i : Fin n) (k : Fin n → Momentum) := fieldSymbol (c i) (k i) (W (σ i))
  have hf (i : Fin n) : Differentiable ℝ (f i) := by
    have hi : Differentiable ℝ (fun k : Fin n → Momentum => k i) := by fun_prop
    exact (differentiable_fieldSymbol (c i) (W (σ i))).comp hi
  suffices ∀ s : Finset (Fin n), Differentiable ℝ (fun k => ∏ i ∈ s, f i k) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using differentiable_const (1 : ℂ)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (hf i).fun_mul ih

private theorem bareQuadratic_symbol_differentiable (a : ℝ) (e : BareEndpoint) (c : Fin 4) :
    Differentiable ℝ (fun p : Momentum => topPlacementFastSymbol a (fun _ : Fin 1 => e)
      (fun i : Fin 0 => Fin.elim0 i) 0 (fun _ => c) ![-p, p]) := by
  simp_rw [printedBareUnaryTopSymbol]
  apply Differentiable.const_mul
  apply Differentiable.fun_sum
  intro R _
  apply Differentiable.const_mul
  exact (differentiable_wordSymbol _ _).comp (by
    apply differentiable_pi.mpr
    intro i
    fin_cases i
    · change Differentiable ℝ (fun x : Momentum => -x)
      fun_prop
    · change Differentiable ℝ (fun x : Momentum => x)
      fun_prop)

private theorem bareQuadratic_symbol_zero (a : ℝ) (e : BareEndpoint) (c : Fin 4) :
    topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i)
      0 (fun _ => c) (0 : Fin 2 → Momentum) = 0 := by
  rw [printedBareUnaryTopSymbol]
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro R _
  apply mul_eq_zero_of_right
  apply Matrix.det_zero_of_column_eq (by decide : (0 : Fin 2) ≠ 1)
  intro i
  rfl

/-- The raw two-leg contour's own chart jets give the printed
quadratic subtraction on the entire receiving plateau in the ordered
black-white sector. The two-start density is included in `g`. -/
theorem printedPreparedBare_unaryQuadratic_stencil_symbol (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (e : BareEndpoint), 0 < e.degree →
      ∀ (w : Fin 2) (p : Momentum), momentumNorm p ≤ chartCellSamplingRadius D 1 →
      let K := printedPreparedBareRawQuadratic D a e
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let F := topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) 0
      let g (p' : Momentum) := 2 * ∑ c : Fin 4,
        (chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)) *
          F (fun _ => c) ![-p', p']
      J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
        Complex.exp (((chartCellMomentum p).1 : ℂ) * Complex.I) * printedQuadraticSineJet g (chartCellMomentum p) := by
  obtain ⟨r, hr, hRaw⟩ := printedPreparedBare_unaryQuadratic_germ D
  refine ⟨r, hr, ?_⟩
  intro a ha e he w p hp K t v J F g
  let f (q : Momentum) := Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) * g (chartCellMomentum q)
  have hsite : chartCellSite (jetQuadraticLabels w 1) 0 - chartCellSite (jetQuadraticLabels w 0) 0 = e₁ := by
    fin_cases w <;> rfl
  have hgerm : (fun q : Momentum => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)) =ᶠ[𝓝 0] f := by
    filter_upwards [hRaw a ha e he w] with q hq
    rw [hq, preparedParentChargeDensity_quadratic_conserving, hsite]
    simp only [f, g, F, jetQuadraticLabels, Matrix.cons_val_zero, Matrix.cons_val_one,
      positionCharacter, e₁, Int.cast_one, Int.cast_zero, mul_zero, mul_one, add_zero]
    ring
  have hν : (t : ℂ) * v.nu w = f 0 := by
    have h₀ := hgerm.eq_of_nhds
    have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_pos D.dStar.property (by positivity) : 0 < t).ne'
    change (t : ℂ) * (K.symbol 1 (jetQuadraticLabels w) 0 / (t : ℂ)) = f 0
    rw [mul_div, mul_comm, mul_div_cancel_right₀ _ ht]
    exact h₀
  have hx : Tendsto (fun y : ℝ => (y, (0 : ℝ))) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun y : ℝ => (y, (0 : ℝ))) 0 by fun_prop)
  have hy : Tendsto (fun y : ℝ => ((0 : ℝ), y)) (𝓝 0) (𝓝 (0 : Momentum)) :=
    (show ContinuousAt (fun y : ℝ => ((0 : ℝ), y)) 0 by fun_prop)
  have hvx : v.slope w 0 = deriv (fun y : ℝ => f (y, 0)) 0 := by
    have h := (hgerm.comp_tendsto hx).deriv_eq
    simpa [v, JetKernel.localReadout, jetMomentumBasis, Prod.smul_def, Function.comp_def] using h
  have hvy : v.slope w 1 = deriv (fun y : ℝ => f (0, y)) 0 := by
    have h := (hgerm.comp_tendsto hy).deriv_eq
    simpa [v, JetKernel.localReadout, jetMomentumBasis, Prod.smul_def, Function.comp_def] using h
  have hd : Differentiable ℝ g := by
    apply Differentiable.const_mul
    apply Differentiable.fun_sum
    intro c _
    exact (bareQuadratic_symbol_differentiable a e c).const_mul _
  have hg0 : g 0 = 0 := by
    have htup : ![-(0 : Momentum), (0 : Momentum)] = 0 := by funext i; fin_cases i <;> simp
    simp only [g, F, htup, bareQuadratic_symbol_zero, mul_zero, Finset.sum_const_zero]
  rw [show J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
    preparedParentPrintedQuadraticLocal ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1) p from
      preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp, hν, hvx, hvy]
  simpa only [hg0, zero_add] using preparedParentPrintedQuadraticLocal_eq_foldedSineJet g _
    (hd 0).hasFDerivAt p

end TiltedIsing.Impl.Reference.GMT17Printed
