-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTreeQuadratic
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticJetGerm
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareQuadraticAllPackets
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticFold
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentChargeGerm
import Mathlib.Tactic

/-! # The quadratic stencil on the signed raw tree fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG Filter MeasureTheory
open scoped Topology

private theorem treePlacement_diagonal_zero (a : ℝ) (j : ℕ) (s : ShellHistory j)
    (τ : ShellTree j) (c : Fin 4) :
    printedPreparedTreeQuadraticSymbol a j s τ (fun _ => c) 0 = 0 := by
  unfold printedPreparedTreeQuadraticSymbol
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

/-- The actual raw fibre's chart jets give the transported printed sine
subtraction on the receiving plateau. The factor two and the white
offset are both included before extracting the slopes. -/
theorem printedPreparedTree_quadraticStencil_symbol_of_raw (D : InfraredShellData)
    (a z : ℝ) (j : ℕ) (s : ShellHistory j) (τ : ShellTree j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0) (hD : ∀ i, dressingDefined i.val (s i).2)
    (K : JetKernel chartCellFermi) (w : Fin 2) (p : Momentum)
    (hp : momentumNorm p ≤ chartCellSamplingRadius D (j + 1))
    (hK : ∀ m : Fin 2 → JetMultiIndex, Summable fun x : RGAnchoredPositionTuple 1 =>
      ‖K.value 2 (fun i => (jetQuadraticLabels w i, m i)) x.val‖)
    (hform : ∀ q : Probe (j + 1) 2, q.color = jetQuadraticLabels w →
      K.lowForm 0 (preparedParentCellProbe D q) = rescaleEven z 0 *
        (printedPreparedFibreFactor 2 * ∑ γ : Fin 2 → Fin 4,
          torusPairing (preparedParentChargeProbe q γ) (printedPreparedTreeQuadraticSymbol a j s τ γ))) :
    let t := infraredScale D (j + 1)
    let v := K.localReadout t
    let J := preparedParentPrintedQuadraticStencil D (j + 1) (fun b => (t : ℂ) * v.nu b) v.slope
    let F := printedPreparedTreeQuadraticSymbol a j s τ
    let g (q : Momentum) := (2 * rescaleEven z 0) * ∑ c : Fin 4,
      (chartMajoranaInverseEntry c (jetBlackLabel w) * chartMajoranaInverseEntry c (jetWhiteLabel w)) *
        F (fun _ => c) ![-q, q]
    J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
      Complex.exp (((chartCellMomentum p).1 : ℂ) * Complex.I) *
        printedQuadraticSineJet g (chartCellMomentum p) := by
  intro t v J F g
  let f (q : Momentum) := Complex.exp (((chartCellMomentum q).1 : ℂ) * Complex.I) * g (chartCellMomentum q)
  have hF₀ (c : Fin 4) : F (fun _ => c) 0 = 0 := treePlacement_diagonal_zero a j s τ c
  have hsite : chartCellSite (jetQuadraticLabels w 1) 0 - chartCellSite (jetQuadraticLabels w 0) 0 = e₁ := by
    fin_cases w <;> rfl
  have hChart := preparedParent_quadraticJet_hasConservingGerm D j K w hK
  have H := preparedParent_charge_hasConservingGerm (j := j + 1) (n := 1) (jetQuadraticLabels w) F
    (continuous_printedPreparedTreeQuadraticSymbol a j s τ hZ hD)
  let c := rescaleEven z 0 * printedPreparedFibreFactor 2
  have hNative : HasConservingGerm (fun q : Probe (j + 1) 2 => K.lowForm 0 (preparedParentCellProbe D q))
      (jetQuadraticLabels w)
      (fun p => c * preparedParentChargeDensity (jetQuadraticLabels w) F (conservingMomenta p)) := by
    obtain ⟨δ, hδ, hcont, hpair⟩ := H
    refine ⟨δ, hδ, hcont.const_mul _, fun q hq hs => ?_⟩
    change K.lowForm 0 (preparedParentCellProbe D q) = _
    have h := hpair q hq hs
    dsimp only at h
    rw [hform q hq, h]
    unfold conservingPairing
    simp_rw [Function.comp_apply, mul_assoc, integral_const_mul]
    unfold c
    ring
  let L (q : Momentum) : FreeMomenta 1 := fun _ => chartCellMomentum q
  have hL : Tendsto L (𝓝 0) (𝓝 0) := by
    have h : Continuous L := by unfold L chartCellMomentum; fun_prop
    have h₀ : L 0 = 0 := by funext i; simp [L, chartCellMomentum]
    exact h₀ ▸ h.continuousAt.tendsto
  have hgerm : (fun q : Momentum => K.symbol 1 (jetQuadraticLabels w) (fun _ => q)) =ᶠ[𝓝 0] f := by
    filter_upwards [(hChart.eventuallyEq hNative).comp_tendsto hL] with q hq
    have he : ((L q 0).1 + (L q 0).2, (L q 0).1 - (L q 0).2) = q := by
      apply Prod.ext <;> dsimp [L, chartCellMomentum] <;> ring
    dsimp only [Function.comp_apply] at hq
    rw [he, quadratic_conserving_tuple, preparedParentChargeDensity_quadratic_conserving, hsite] at hq
    simp only [printedPreparedFibreFactor_two, c, L, jetQuadraticLabels, Matrix.cons_val_zero,
      Matrix.cons_val_one, positionCharacter, e₁, Int.cast_one, Int.cast_zero, mul_zero, mul_one,
      add_zero] at hq
    dsimp only [f, g, jetQuadraticLabels]
    linear_combination 4 * hq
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
    exact ((printedPreparedTreeQuadraticSymbol_sineJet a j s τ hZ hD c).1).const_mul _
  have hg0 : g 0 = 0 := by
    have htup : ![-(0 : Momentum), (0 : Momentum)] = 0 := by funext i; fin_cases i <;> simp
    have hz (c : Fin 4) : F (fun _ => c) 0 = 0 := hF₀ c
    simp only [g, htup, hz, mul_zero, Finset.sum_const_zero]
  rw [show J.symbol 1 (jetQuadraticLabels w) (fun _ => p) =
    preparedParentPrintedQuadraticLocal ((t : ℂ) * v.nu w) (v.slope w 0) (v.slope w 1) p from
      preparedParentPrintedQuadraticStencil_symbol D (j + 1) _ _ w p hp, hν, hvx, hvy]
  simpa only [hg0, zero_add] using preparedParentPrintedQuadraticLocal_eq_foldedSineJet g _
    (hd 0).hasFDerivAt p

end TiltedIsing.Impl.Reference.GMT17Printed
