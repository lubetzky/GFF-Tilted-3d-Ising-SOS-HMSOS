-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedBaseCumulant
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! # Higher directional differentiation of the staged cumulant series -/

public section

open Filter
open scoped Topology BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock GMT20Parameters

theorem stagedMultilinearPath_expand {E : Type*} [AddCommGroup E] [Module ℂ E]
    {r : ℕ} (T : MultilinearMap ℂ (fun _ : Fin r => E) ℂ) (X Y : E) (z : ℂ) :
    T (fun _ => X + z • Y) =
      ∑ S : Finset (Fin r), z ^ S.card * T (S.piecewise (fun _ => Y) (fun _ => X)) := by
  classical
  rw [show (fun _ : Fin r => X + z • Y) = (fun _ => z • Y) + (fun _ => X) from
    funext fun _ => add_comm _ _, T.map_add_univ]
  apply Finset.sum_congr rfl
  intro S _
  have h := T.map_piecewise_smul (fun _ => z)
    (S.piecewise (fun _ => Y) (fun _ => X)) S
  rw [Finset.prod_const, smul_eq_mul] at h
  rw [← h]
  congr 1
  funext i
  by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]

private theorem stagedCumulantPath_contDiff (w : Window) (g : ℝ) (j : ℕ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (X Y : PreparedCoords w) (r k : ℕ) :
    ContDiff ℂ k (fun z : ℂ => stagedCumulantTest w g j U r (fun _ => X + z • Y)) := by
  simp_rw [stagedMultilinearPath_expand]
  exact ContDiff.sum fun S _ => (contDiff_id.pow _).mul contDiff_const

/-- In a fixed direction, the derivative of order `k` marks the subsets
of exactly `k` input slots. Every marked subset carries the factor `k!`. -/
theorem stagedMultilinearTest_iteratedDeriv_path {E : Type*} [AddCommGroup E] [Module ℂ E]
    {r : ℕ} (test : MultilinearMap ℂ (fun _ : Fin r => E) ℂ) (X Y : E) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ => test (fun _ => X + z • Y)) 0 =
      (k.factorial : ℂ) *
        ∑ S : Finset (Fin r) with S.card = k,
          test (S.piecewise (fun _ => Y) (fun _ => X)) := by
  classical
  simp_rw [stagedMultilinearPath_expand]
  rw [iteratedDeriv_fun_sum (fun S _ => (contDiffAt_id.pow S.card).mul contDiffAt_const)]
  simp_rw [iteratedDeriv_mul_const_field, iteratedDeriv_fun_pow_zero]
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h : S.card = k
  · simp [h]
  · simp [h, Ne.symm h]

/-- In a fixed direction, the derivative of order `k` marks the subsets
of exactly `k` input slots. Every marked subset carries the factor `k!`. -/
theorem stagedCumulantTest_iteratedDeriv_path (w : Window) (g : ℝ) (j : ℕ)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)))
    (X Y : PreparedCoords w) (r k : ℕ) :
    iteratedDeriv k (fun z : ℂ => stagedCumulantTest w g j U r (fun _ => X + z • Y)) 0 =
      (k.factorial : ℂ) *
        ∑ S : Finset (Fin r) with S.card = k,
          stagedCumulantTest w g j U r (S.piecewise (fun _ => Y) (fun _ => X)) :=
  stagedMultilinearTest_iteratedDeriv_path (stagedCumulantTest w g j U r) X Y k

/-- A common summable majorant on a direction disc permits every fixed
order of differentiation through the staged connected series.
The nonempty output coordinate is taken before the outgoing field division. -/
theorem stagedUndividedStep_iteratedDeriv_coord_hasSum (w : Window) (g : ℝ) (j : ℕ)
    (X Y : PreparedCoords w) (hX : X ∅ = 0) (hY : Y ∅ = 0) {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L)), ∃ u : ℕ → ℝ,
      Summable u ∧ ∀ (r : ℕ) (z : ℂ), ‖z‖ < ρ →
        ‖stagedCumulantTest w g j U r (fun _ => X + z • Y)‖ ≤ u r)
    (U : Finset (Fin (4 * irDim (packet7InitialRadius w.D) w.L))) (hU : U.Nonempty) (k : ℕ) :
    HasSum (fun r => (k.factorial : ℂ) *
        ∑ S : Finset (Fin r) with S.card = k,
          stagedCumulantTest w g j U r (S.piecewise (fun _ => Y) (fun _ => X)))
      (iteratedDeriv k (fun z : ℂ => stagedUndividedStep w g j (X + z • Y) U) 0) := by
  classical
  let p (r : ℕ) (z : ℂ) := stagedCumulantTest w g j U r (fun _ => X + z • Y)
  let B := Metric.ball (0 : ℂ) ρ
  let P (s : Finset ℕ) (z : ℂ) := ∑ r ∈ s, p r z
  let Q (z : ℂ) := ∑' r, p r z
  obtain ⟨u, hu, huB⟩ := hb U
  have hNormal : TendstoLocallyUniformlyOn P Q atTop B :=
    (tendstoUniformlyOn_tsum hu fun r z hz => huB r z (by simpa [B] using hz)).tendstoLocallyUniformlyOn
  have hSmooth (s : Finset ℕ) (n : ℕ) : ContDiff ℂ n (P s) :=
    ContDiff.sum fun r _ => stagedCumulantPath_contDiff w g j U X Y r n
  have hNormalDeriv (n : ℕ) :
      TendstoLocallyUniformlyOn (fun s => iteratedDeriv n (P s)) (iteratedDeriv n Q) atTop B := by
    induction n with
    | zero => simpa using hNormal
    | succ n ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun s =>
        ((hSmooth s (n + 1)).differentiable_iteratedDeriv' n).differentiableOn)
        Metric.isOpen_ball
  have hSum : HasSum (fun r => iteratedDeriv k (p r) 0) (iteratedDeriv k Q 0) := by
    change Tendsto (fun s : Finset ℕ => ∑ r ∈ s, iteratedDeriv k (p r) 0) atTop _
    convert (hNormalDeriv k).tendsto_at (Metric.mem_ball_self hρ) using 1
    ext s
    exact (iteratedDeriv_fun_sum fun r _ =>
      (stagedCumulantPath_contDiff w g j U X Y r k).contDiffAt).symm
  have hEq : (fun z : ℂ => stagedUndividedStep w g j (X + z • Y) U) =ᶠ[𝓝 0] Q := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hρ] with z hz
    have hz' : ‖z‖ < ρ := by simpa using hz
    have hsc : (X + z • Y) ∅ = 0 := by simp [hX, hY]
    apply (stagedUndividedStep_of_summable w g j _ hsc ?_ U hU).1
    intro S
    obtain ⟨uS, huS, hS⟩ := hb S
    exact huS.of_nonneg_of_le (fun _ => norm_nonneg _) (fun r => hS r z hz')
  rw [hEq.iteratedDeriv_eq k]
  convert hSum using 1
  funext r
  exact (stagedCumulantTest_iteratedDeriv_path w g j U X Y r k).symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
