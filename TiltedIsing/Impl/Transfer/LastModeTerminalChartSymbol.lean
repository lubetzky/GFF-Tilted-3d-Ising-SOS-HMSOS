-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeRowEvaluation
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # Terminal Fourier coefficients of the actual weighted chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG
open scoped ENNReal

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- The Fourier coefficient of an actual weighted quotient chart at the
terminal scale has the anchored power of that scale. Momentum derivatives
are paid for by the derivative weights of the chart (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). The estimate is uniform in the quotient and in the
twists of the sampled momenta. -/
theorem lastMode_terminalChartSymbol_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (κ ρ s L : ℝ) (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hL : 1 ≤ L)
    (u : FiniteVolumeJetChart Γ) (n : ℕ)
    (α : Fin (n + 2) → Fin 4) (q : Fin (n + 2) → ℝ × ℝ)
    (hq : ∀ i a, |jetMomentumCoordinate (q i) a| ≤ L * s) :
    ‖finiteVolumeJetRowSymbol Γ (finiteVolumeJetChartDecode Γ κ ρ s u) n α q‖ ≤
      (L ^ (2 * (n + 2)) / (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) /
        ((n + 2).factorial : ℝ))) * ‖u‖ := by
  classical
  let I := (Fin (n + 2) → JetMultiIndex) × (Fin (n + 1) → Q[Γ])
  let a (m : Fin (n + 2) → JetMultiIndex) : Fin (n + 2) → JetLeg := fun j => (α j, m j)
  let emb : I ↪ FiniteVolumeJetIndex Γ :=
    ⟨fun i => ⟨n, a i.1, i.2⟩, by
      intro i j hij
      have h := (Sigma.mk.inj_iff.mp hij).2
      have h' : (a i.1, i.2) = (a j.1, j.2) := eq_of_heq h
      exact Prod.ext (funext fun k => congrArg (fun v => (v.1 k).2) h')
        (congrArg (fun v : (Fin (n + 2) → JetLeg) × (Fin (n + 1) → Q[Γ]) => v.2) h')⟩
  let D := ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2) / ((n + 2).factorial : ℝ)
  let C := L ^ (2 * (n + 2)) / D
  have hD : 0 < D := by dsimp only [D]; positivity
  have hc : 0 ≤ C := div_nonneg (pow_nonneg (zero_le_one.trans hL) _) hD.le
  let χ (x : Fin (n + 1) → Q[Γ]) :=
    ∏ j, finiteVolumeJetChargeCharacter (α j.succ) (q j.succ) (infraredTorusImageEquiv Γ (x j, 0))
  have hχ (x) : ‖χ x‖ = 1 := by
    rw [show χ x = _ from rfl, norm_prod]
    apply Finset.prod_eq_one
    intro j _
    unfold finiteVolumeJetChargeCharacter
    exact Complex.norm_exp_I_mul_ofReal _
  have hjet (m : Fin (n + 2) → JetMultiIndex) :
      ‖jetWordMultiplier α m q‖ ≤ L ^ (2 * (n + 2)) * s ^ jetWordOrder (a m) := by
    have horder : jetWordOrder (a m) ≤ 2 * (n + 2) := by
      calc
        jetWordOrder (a m) = ∑ j, (m j).order := rfl
        _ ≤ ∑ _ : Fin (n + 2), 2 :=
          Finset.sum_le_sum fun j _ => (m j).property
        _ = _ := by simp [mul_comm]
    calc
      _ ≤ (L * s) ^ jetWordOrder (a m) := by
        rw [jetWordMultiplier, norm_prod, jetWordOrder, ← Finset.prod_pow_eq_pow_sum]
        exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ =>
          jetLegMultiplier_norm_le_of_coordinates (α j) (m j) (q j) (L * s) (hq j))
      _ ≤ _ := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL horder) (by positivity)
  let K := finiteVolumeJetChartDecode Γ κ ρ s u
  have hterm (m : Fin (n + 2) → JetMultiIndex) (x : Fin (n + 1) → Q[Γ]) :
      ‖K n (a m) x * χ x * jetWordMultiplier α m q‖ ≤ C * ‖u (emb (m, x))‖ := by
    let w := finiteVolumeJetChartWeight Γ κ ρ s (emb (m, x))
    have hw : 0 < w := finiteVolumeJetChartWeight_pos Γ κ ρ s hρ hs _
    have hw₁ : D * s ^ jetWordOrder (a m) ≤ w := by
      change _ ≤ D * (s ^ jetWordOrder (a m) *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 x))))
      rw [← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
    have hratio : (L ^ (2 * (n + 2)) * s ^ jetWordOrder (a m)) / w ≤ C := by
      apply (div_le_iff₀ hw).2
      calc
        _ ≤ L ^ (2 * (n + 2)) * (w / D) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hD).2 (by rwa [mul_comm])) (by positivity)
        _ = C * w := by dsimp only [C]; ring
    rw [norm_mul, norm_mul, hχ, mul_one]
    change ‖u (emb (m, x)) / (w : ℂ)‖ * _ ≤ _
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hw, div_mul_eq_mul_div,
      mul_div_assoc]
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right (hjet m) hw.le).trans hratio)
      (norm_nonneg (u (emb (m, x))))
  have hu : Summable (fun i => ‖u i‖) := by
    simpa using (memℓp_gen_iff (by norm_num : 0 < (1 : ℝ≥0∞).toReal)).mp u.property
  have hunorm : ‖u‖ = ∑' i, ‖u i‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, div_one] using
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) u
  change _ ≤ C * ‖u‖
  calc
    _ = ‖∑ m, ∑ x, K n (a m) x * χ x * jetWordMultiplier α m q‖ := by
      simp only [finiteVolumeJetRowSymbol, K, a, χ, tsum_fintype, Finset.sum_mul]
    _ ≤ ∑ m, ∑ x, C * ‖u (emb (m, x))‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hterm m x))
    _ ≤ C * ‖u‖ := by
      simp only [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hc
      let f (i : I) := ‖u (emb i)‖
      change (∑ m, ∑ x, f (m, x)) ≤ ‖u‖
      rw [hunorm, ← Fintype.sum_prod_type f]
      change (∑ i : I, ‖u (emb i)‖) ≤ _
      calc
        _ = ∑ i ∈ Finset.univ.map emb, ‖u i‖ :=
          (Finset.sum_map Finset.univ emb (fun i : FiniteVolumeJetIndex Γ => ‖u i‖)).symm
        _ ≤ _ := hu.sum_le_tsum _ (fun _ _ => norm_nonneg _)

end TiltedIsing.Impl.Transfer
