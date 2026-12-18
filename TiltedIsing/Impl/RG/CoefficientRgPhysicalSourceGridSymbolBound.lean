-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFClassReadout
import TiltedIsing.Impl.RG.CriticalFlowQuotientProbeBound
import Mathlib.Tactic

/-! # Size-independent bounds for ordered chart symbol probes -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- At a fixed field degree, the norm of an ordered chart symbol probe
is bounded independently of the quotient size. The multiplier budget
can include a fixed chart distortion in the test momenta
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem finiteVolumeJetChartSymbolCLM_norm_apply_le_of_multiplier
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    {B : ℝ} (hB : 0 ≤ B)
    (hq : ∀ m, ‖jetWordMultiplier α m q‖ ≤
      B * s ^ jetWordOrder (fun i => (α i, m i)))
    (U : FiniteVolumeJetChart Γ) :
    ‖finiteVolumeJetChartSymbolCLM Γ κ ρ s n α q U‖ ≤
      (B / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)) * ‖U‖ := by
  classical
  let X := (Fin (n + 2) → JetMultiIndex) × (Fin (n + 1) → Q[Γ])
  let a (m : Fin (n + 2) → JetMultiIndex) : Fin (n + 2) → JetLeg :=
    fun i => (α i, m i)
  let index (x : X) : FiniteVolumeJetIndex Γ := ⟨n, a x.1, x.2⟩
  have hinj : Function.Injective index := by
    intro x y h
    have hpair : (a x.1, x.2) = (a y.1, y.2) := by
      simpa only [Sigma.mk.injEq, heq_eq_eq, true_and, index] using h
    apply Prod.ext
    · funext i
      exact congrArg (fun z => (z.1 i).2) hpair
    · exact congrArg (fun z : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[Γ]) => z.2) hpair
  let c : ℝ := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial
  have hc : 0 < c := by dsimp [c]; positivity
  have hbound (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
      ‖(finiteVolumeJetChartDecode Γ κ ρ s U n (a m) x *
        ∏ j : Fin (n + 1), finiteVolumeJetChargeCharacter (α j.succ) (q j.succ)
          (infraredTorusImageEquiv Γ (x j, 0))) * jetWordMultiplier α m q‖ ≤
        B / c * ‖U (index (m, x))‖ := by
    let i := index (m, x)
    let E := Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 x)))
    have hE : 1 ≤ E := Real.one_le_exp (by positivity)
    have hW : finiteVolumeJetChartWeight Γ κ ρ s i = c * (s ^ jetWordOrder (a m) * E) := rfl
    have hn : ‖∏ j : Fin (n + 1), finiteVolumeJetChargeCharacter (α j.succ) (q j.succ)
          (infraredTorusImageEquiv Γ (x j, 0))‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun _ _ => Complex.norm_exp_I_mul_ofReal _
    rw [norm_mul, norm_mul, hn, mul_one]
    refine (mul_le_mul_of_nonneg_left (hq m) (norm_nonneg _)).trans ?_
    rw [finiteVolumeJetChartDecode, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs i), hW]
    change ‖U i‖ / (c * (s ^ jetWordOrder (a m) * E)) *
      (B * s ^ jetWordOrder (a m)) ≤ B / c * ‖U i‖
    have hs' : 0 < s ^ jetWordOrder (a m) := pow_pos hs _
    rw [show ‖U i‖ / (c * (s ^ jetWordOrder (a m) * E)) *
        (B * s ^ jetWordOrder (a m)) = (B / c * ‖U i‖) / E by
      field_simp [hc.ne', hs'.ne', (lt_of_lt_of_le zero_lt_one hE).ne']]
    exact div_le_self (by positivity) hE
  have hnorm : ‖U‖ = ∑' i, ‖U i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) U
  have hsum : Summable (fun i => ‖U i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp U.property
  have hpartial : (∑ x : X, ‖U (index x)‖) ≤ ‖U‖ := by
    rw [hnorm, ← Finset.sum_image (f := fun i => ‖U i‖) (hinj.injOn)]
    exact hsum.sum_le_tsum _ (fun i _ => norm_nonneg (U i))
  rw [finiteVolumeJetChartSymbolCLM_apply]
  unfold finiteVolumeJetRowSymbol
  simp only [tsum_fintype, Finset.sum_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ m, ∑ x, B / c * ‖U (index (m, x))‖ := by
      apply Finset.sum_le_sum
      intro m _
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hbound m x)
    _ = B / c * ∑ x : X, ‖U (index x)‖ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpartial (by positivity)

/-- In the chart-scale momentum box the symbol budget has no chart
distortion factor. -/
theorem finiteVolumeJetChartSymbolCLM_norm_apply_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (n : ℕ) (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : ∀ i j, |jetMomentumCoordinate (q i) j| ≤ s)
    (U : FiniteVolumeJetChart Γ) :
    ‖finiteVolumeJetChartSymbolCLM Γ κ ρ s n α q U‖ ≤
      (1 / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / (n + 2).factorial)) * ‖U‖ := by
  apply finiteVolumeJetChartSymbolCLM_norm_apply_le_of_multiplier
    Γ κ ρ s hκ hρ hs n α q zero_le_one _ U
  intro m
  simpa only [one_mul] using finiteVolumeJetProbe_test_norm_le
    (fun i => (α i, m i)) q hq 1 (by simp)

end TiltedIsing.Impl.RG
