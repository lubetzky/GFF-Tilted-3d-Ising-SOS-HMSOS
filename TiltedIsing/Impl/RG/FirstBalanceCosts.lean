-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstBalanceExternal
import Mathlib.Tactic

/-! # Weighted external costs after the actual patch transformation

Infrastructure for Step 2 of the proof of Proposition 5.12 [`st:first-balance`]. Constants are
independent of the patch, cutoff radius, and spatial weight exponent.
Only the fixed liquid weights and external cutoff profile enter them.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Weighted cost of a general patch column, before balancing colours. -/
theorem firstBalanceBlackKernel_weightedL1_le {n t : ℕ} (S : SelectedPatchSupport n t)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d : ℝ) (i : Fin n)
    (a : ℝ) (ha : 0 ≤ a)
    (hf : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) :
    Summable (fun x => firstIntegrationSpatialWeight a x*‖firstBalanceBlackKernel S w ζ d i x‖) ∧
    firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ d i) ≤
      3*Real.exp a*firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ d 0) := by
  let f := firstIntegrationExternalKernel w ζ d 0
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x+o r := by
    fin_cases r <;> simp [fatPatternSymbolNeighbor,o]
  have hs (r : Fin 3) : Summable (fun x => firstIntegrationSpatialWeight a x*‖f (x+o r)‖) :=
    firstIntegration_weightedSummable_shift ha hf (o r)
  have hsum : Summable (fun x => ∑ r : Fin 3, firstIntegrationSpatialWeight a x*‖f (x+o r)‖) :=
    summable_sum (fun r _ => hs r)
  have hdom (x : ℤ × ℤ) : firstIntegrationSpatialWeight a x*‖firstBalanceBlackKernel S w ζ d i x‖ ≤
      ∑ r : Fin 3, firstIntegrationSpatialWeight a x*‖f (x+o r)‖ := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by unfold firstIntegrationSpatialWeight; positivity)
    simpa only [ho] using firstBalanceBlackKernel_norm_le S w ζ d i x
  have hactual := hsum.of_nonneg_of_le (fun x => by
    unfold firstIntegrationSpatialWeight; positivity) hdom
  refine ⟨hactual,(hactual.tsum_le_tsum hdom hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum (fun r _ => hs r)]
  calc
    _ ≤ ∑ r : Fin 3, Real.exp a*firstIntegrationExternalWeightedL1 a f := by
      apply Finset.sum_le_sum
      intro r _
      apply (firstBalance_weightedL1_shift ha hf (o r)).trans
      apply mul_le_mul_of_nonneg_right _ (tsum_nonneg fun x => by
        unfold firstIntegrationSpatialWeight; positivity)
      fin_cases r <;> simp [o,firstIntegrationSpatialWeight,momentumNorm]
      exact ha
    _ = _ := by simp [f,mul_assoc]

/-- Uniform unbalanced costs of the actual kernels. The ordinary external
kernel costs `C`; every transformed black column costs `C`; its interior
columns cost `Cd`. No geometry assumptions enter the analytic bounds. -/
theorem firstBalanceExternalCosts (w : LiquidHoneycombWeights)
    {ζ : ℝ × ℝ → ℂ} (hζ : IsGevreyTwo ζ)
    (hs : Function.support ζ ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    (hp : ∀ q, ‖q‖ ≤ 1 → ζ q = 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ d a : ℝ,
      0 < d → d ≤ 1/2 → 0 ≤ a → a ≤ 1 → a < c*Real.sqrt d/2 →
      Summable (fun x => firstIntegrationSpatialWeight a x*
        ‖firstIntegrationExternalKernel w ζ (2*d) 0 x‖) ∧
      firstIntegrationExternalWeightedL1 a (firstIntegrationExternalKernel w ζ (2*d) 0) ≤ C ∧
      ∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n),
        Summable (fun x => firstIntegrationSpatialWeight a x*‖firstBalanceBlackKernel S w ζ (2*d) i x‖) ∧
        firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ (2*d) i) ≤ C ∧
        (S.IsWhiteInterior i →
          firstIntegrationExternalWeightedL1 a (firstBalanceBlackKernel S w ζ (2*d) i) ≤ C*d) := by
  obtain ⟨C,c,hC,hc,h⟩ := firstExternalNode w hζ hs hp
  have he : 1 ≤ Real.exp (1 : ℝ) := Real.one_le_exp (by norm_num)
  refine ⟨3*Real.exp 1*C,c,by positivity,hc,?_⟩
  intro d a hd hd₁ ha ha₁ hac
  obtain ⟨_,_,_,hk⟩ := h d hd hd₁
  obtain ⟨_,hsum,hcost⟩ := hk 0 a hac
  simp only [Fin.val_zero, pow_zero, mul_one] at hcost
  have hCC : C ≤ 3*Real.exp 1*C := by nlinarith
  refine ⟨hsum,hcost.trans hCC,?_⟩
  intro n t S i
  obtain ⟨hbsum,hb⟩ := firstBalanceBlackKernel_weightedL1_le S w ζ (2*d) i a ha hsum
  refine ⟨hbsum,?_,?_⟩
  · apply hb.trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ha₁) (by norm_num)
    · exact hcost
    · exact tsum_nonneg (fun x => by unfold firstIntegrationSpatialWeight; positivity)
    · positivity
  · intro hi
    have heq : firstBalanceBlackKernel S w ζ (2*d) i = firstIntegrationExternalKernel w ζ (2*d) 1 :=
      funext (firstBalanceBlackKernel_interior S w hζ.1
        (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ _) hs)
        (2*d) (by positivity) i hi)
    rw [heq]
    have hiCost := (hk 1 a hac).2.2
    simp only [Fin.val_one,pow_one] at hiCost
    exact hiCost.trans (mul_le_mul_of_nonneg_right hCC hd.le)

end TiltedIsing.Impl.RG
