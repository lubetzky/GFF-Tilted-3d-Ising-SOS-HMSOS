-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceTerminalTailRepaired
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Mixed source derivatives inside a convergent joint UV series -/

public section

open Filter
open scoped NNReal ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference

private theorem changeOrigin_tendsto_of_dominated
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ≥0} {x : E} (hx : ‖x‖₊ < R)
    {pN : ℤ → FormalMultilinearSeries ℂ E ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (B : ℕ → ℝ≥0) (hB : Summable fun n => B n * R^n)
    (hb : ∀ᶠ N : ℤ in atTop, ∀ n, ‖pN N n‖₊ ≤ B n)
    (hp : ∀ n, Tendsto (fun N => pN N n) atTop (𝓝 (p n))) (k : ℕ) :
    Tendsto (fun N => (pN N).changeOrigin x k) atTop (𝓝 (p.changeOrigin x k)) := by
  classical
  let q : FormalMultilinearSeries ℂ ℂ ℂ := fun n =>
    (B n : ℝ) • ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ
  have hq (n : ℕ) : ‖q n‖₊ = B n := by
    apply NNReal.eq
    change ‖q n‖ = (B n : ℝ)
    simp [q, norm_smul, Real.norm_of_nonneg (B n).coe_nonneg,
      ContinuousMultilinearMap.norm_mkPiAlgebra]
  have hR : (R : ℝ≥0∞) ≤ q.radius :=
    q.le_radius_of_summable_nnnorm (by simpa only [hq] using hB)
  have hsum := q.changeOriginSeries_summable_aux₂
    ((ENNReal.coe_lt_coe.mpr hx).trans_le hR) k
  let A (l : ℕ) : ℝ≥0 :=
    ∑ s : {s : Finset (Fin (k+l)) // s.card = l}, B (k+l) * ‖x‖₊^l
  have hAsum : Summable A := by
    simpa only [hq, A, tsum_fintype] using (NNReal.summable_sigma.mp hsum).2
  change Tendsto (fun N => ∑' l, (pN N).changeOriginSeries k l (fun _ => x)) atTop
    (𝓝 (∑' l, p.changeOriginSeries k l (fun _ => x)))
  apply tendsto_tsum_of_dominated_convergence (NNReal.summable_coe.mpr hAsum)
  · intro l
    simp only [FormalMultilinearSeries.changeOriginSeries, sum_apply]
    refine tendsto_finsetSum _ fun s _ => ?_
    let L := ContinuousMultilinearMap.curryFinFinset ℂ E ℂ s.property
      (by rw [Finset.card_compl, Fintype.card_fin, s.property, add_tsub_cancel_right])
    exact (continuous_eval_const (fun _ : Fin l => x)).continuousAt.tendsto.comp
      (L.continuous.continuousAt.tendsto.comp (hp (k+l)))
  · filter_upwards [hb] with N hN l
    change (↑‖(pN N).changeOriginSeries k l (fun _ => x)‖₊ : ℝ) ≤ A l
    exact_mod_cast ((pN N).nnnorm_changeOriginSeries_apply_le_tsum k l x).trans
      (by simp only [A, tsum_fintype]; exact Finset.sum_le_sum fun _ _ =>
        mul_le_mul' (hN (k+l)) le_rfl)

/-- A jointly dominated UV Taylor series can be differentiated in arbitrary labelled
source directions after changing the centre to a coupling in the open ball. -/
theorem packet9UV_mixedDerivative_slice_tendsto_of_jointSeries
    {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R : ℝ≥0} {x : E} (hx : ‖x‖₊ < R) (T : (Fin m → ℂ) →L[ℂ] E)
    {fN : ℤ → E → ℂ} {f : E → ℂ}
    {pN : ℤ → FormalMultilinearSeries ℂ E ℂ} {p : FormalMultilinearSeries ℂ E ℂ}
    (B : ℕ → ℝ≥0) (hB : Summable fun n => B n * R^n)
    (hb : ∀ᶠ N : ℤ in atTop, ∀ n, ‖pN N n‖₊ ≤ B n)
    (hp : ∀ n, Tendsto (fun N => pN N n) atTop (𝓝 (p n)))
    (hN : ∀ᶠ N : ℤ in atTop, HasFPowerSeriesOnBall (fN N) (pN N) 0 R)
    (hf : HasFPowerSeriesOnBall f p 0 R) :
    Tendsto (fun N => gmt20MixedDerivative (fun t => fN N (x + T t))) atTop
      (𝓝 (gmt20MixedDerivative (fun t => f (x + T t)))) := by
  let v : Fin m → Fin m → ℂ := fun i => Pi.single i 1
  have hSlice {F : E → ℂ} {q : FormalMultilinearSeries ℂ E ℂ}
      (h : HasFPowerSeriesOnBall F q 0 R) :
      gmt20MixedDerivative (fun t => F (x + T t)) =
        ∑ σ : Equiv.Perm (Fin m), q.changeOrigin x m (fun i => T (v (σ i))) := by
    have hShift := (h.changeOrigin (ENNReal.coe_lt_coe.mpr hx)).hasFPowerSeriesAt
    have hZero : HasFPowerSeriesAt (fun y => F (y + x)) (q.changeOrigin x) 0 := by
      simpa only [zero_add, add_neg_cancel, sub_neg_eq_add, sub_self] using hShift.comp_sub (-x)
    have hT : HasFPowerSeriesAt (fun t => F (T t + x))
        ((q.changeOrigin x).compContinuousLinearMap T) 0 := by
      have hAt : HasFPowerSeriesAt (fun y => F (y + x)) (q.changeOrigin x) (T 0) := by
        simpa only [map_zero] using hZero
      exact hAt.compContinuousLinearMap (u := T)
    obtain ⟨_, hBall⟩ := hT
    have hd := hBall.iteratedFDeriv_eq_sum_of_completeSpace v
    simpa only [gmt20MixedDerivative, FormalMultilinearSeries.compContinuousLinearMap,
      ContinuousMultilinearMap.compContinuousLinearMap_apply, add_comm x] using hd
  rw [hSlice hf]
  have hConv := changeOrigin_tendsto_of_dominated hx B hB hb hp m
  exact (tendsto_finsetSum (Finset.univ : Finset (Equiv.Perm (Fin m))) fun σ _ =>
    (continuous_eval_const (fun i => T (v (σ i)))).continuousAt.tendsto.comp hConv).congr'
      (hN.mono fun _ h => (hSlice h).symm)

end TiltedIsing.Impl.RG.Weak51
