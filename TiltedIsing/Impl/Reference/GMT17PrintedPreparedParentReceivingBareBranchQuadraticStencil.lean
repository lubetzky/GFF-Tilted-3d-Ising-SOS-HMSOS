-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchQuadraticSeries
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import Mathlib.Tactic

/-! # The physical sine jet of the prepared shell-one branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter
open scoped Topology

private theorem topPlacement_diagonal_zero (a : ℝ) (τ : ShellTree 0) (c : Fin 4) :
    printedPreparedTopPlacementSymbol a τ 0 (fun _ => c) 0 = 0 := by
  unfold printedPreparedTopPlacementSymbol
  refine (tsum_congr fun k => ?_).trans tsum_zero
  unfold TreeWords.symbol
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨⟨d, V⟩, _, rfl⟩ := List.mem_map.mp hx
  by_cases hd : d = 0
  · subst d
    change V.weight * wordSymbol V.field (fun _ => c) 0 = 0
    apply mul_eq_zero_of_right
    apply Matrix.det_zero_of_column_eq (by decide : (0 : Fin 2) ≠ 1)
    intro i
    rfl
  · exact dite_eq_right hd

/-- The raw two-leg branch's own chart jets give the printed
quadratic subtraction on the entire receiving plateau in the ordered
black-white sector. The two-start density is included in `g`. -/
theorem printedPreparedBare_branchQuadratic_stencil_symbol (D : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (a : ℝ), |a| < r → ∀ (k : ℕ) (children : Fin (k + 2) → BareEndpoint),
      ∀ (w : Fin 2) (p : Momentum), momentumNorm p ≤ chartCellSamplingRadius D 1 →
      let K := printedPreparedBareBranchRawQuadratic D a k children
      let t := infraredScale D 1
      let v := K.localReadout t
      let J := preparedParentPrintedQuadraticStencil D 1 (fun b => (t : ℂ) * v.nu b) v.slope
      let τ : ShellTree 0 := ⟨k + 1, children⟩
      let F := printedPreparedTopPlacementSymbol a τ 0
      let g (p' : Momentum) := 2 * ∑ c : Fin 4,
        (chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)) *
          F (fun _ => c) ![-p', p']
      J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
        Complex.exp (((chartCellMomentum p).1 : ℂ) * Complex.I) * printedQuadraticSineJet g (chartCellMomentum p) := by
  obtain ⟨r, hr, hRaw⟩ := printedPreparedBare_branchQuadratic_germ D
  refine ⟨r, hr, ?_⟩
  intro a ha k children w p hp K t v J τ F g
  let f (q : Momentum) := Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) * g (chartCellMomentum q)
  have hsite : chartCellSite (jetQuadraticLabels w 1) 0 - chartCellSite (jetQuadraticLabels w 0) 0 = e₁ := by
    fin_cases w <;> rfl
  have hgerm : (fun q : Momentum => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)) =ᶠ[𝓝 0] f := by
    filter_upwards [hRaw a ha k children w] with q hq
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
    exact ((printedPreparedTopPlacementSymbol_quadratic_sineJet a τ c).1).const_mul _
  have hg0 : g 0 = 0 := by
    have htup : ![-(0 : Momentum), (0 : Momentum)] = 0 := by funext i; fin_cases i <;> simp
    have hz (c : Fin 4) : F (fun _ => c) 0 = 0 :=
      topPlacement_diagonal_zero a τ c
    simp only [g, htup, hz, mul_zero, Finset.sum_const_zero]
  rw [show J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
    preparedParentPrintedQuadraticLocal ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1) p from
      preparedParentPrintedQuadraticStencil_symbol D 1 _ _ w p hp, hν, hvx, hvy]
  simpa only [hg0, zero_add] using preparedParentPrintedQuadraticLocal_eq_foldedSineJet g _
    (hd 0).hasFDerivAt p

end TiltedIsing.Impl.Reference.GMT17Printed
