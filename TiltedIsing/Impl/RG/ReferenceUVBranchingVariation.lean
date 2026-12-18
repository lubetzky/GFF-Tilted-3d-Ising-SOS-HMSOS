-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepSelectedHistoryCount
public import Mathlib.MeasureTheory.VectorMeasure.Variation.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic

/-! # Summing the continuum variation over the actual histories

This is the finite-sector assembly of the BBF branching
estimate. The spatial input is one variation estimate per marked
diagram. The graph counts use the same occurrence family as the
finite-probe logarithm.
-/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG

open Classical

/-- Weighted variation is subadditive over finite families, including
when contributions have overlapping collision support. -/
theorem referenceUV_weightedVariation_finsetSum_le
    {Y I : Type*} [MeasurableSpace Y] (s : Finset I)
    (μ : I → VectorMeasure Y ℂ) (w : Y → ℝ≥0∞) :
    (∫⁻ y, w y ∂(∑ i ∈ s, μ i).variation) ≤
      ∑ i ∈ s, ∫⁻ y, w y ∂(μ i).variation := by
  exact (lintegral_mono' (VectorMeasure.variation_finsetSum_le s μ) le_rfl).trans_eq
    (lintegral_finsetSum_measure s w (fun i => (μ i).variation))

/-- The actual selection and cofactor-history carrier pays the
(4lambda^{s-1}2^{-s}/(s(s-1))) branching reserve. Here each term
already carries its per-diagram spatial and dimensional estimate;
the source legs stay in the common position space and weight. -/
theorem referenceUV_branchingVariation_of_marked_bounds
    {s : ℕ} (f : Fin s → ℕ) (hs : 2 ≤ s)
    (E : Finset (Fin s → ℕ))
    (hE : E ⊆ Fintype.piFinset (fun i => Finset.range (f i + 1)))
    (q : (e : Fin s → ℕ) → JetKernelOneStepSelections f e → ℕ)
    (b w : (e : Fin s → ℕ) → (A : JetKernelOneStepSelections f e) → Fin (q e A) → Fin s)
    (hcapacity : ∀ e ∈ E, ∀ A v, Nat.card {j : Fin (q e A) ⊕ Fin (q e A) //
      Sum.elim (b e A) (w e A) j = v} = f v - e v)
    {Y : Type*} [MeasurableSpace Y] (weight : Y → ℝ≥0∞)
    (μ : (e : Fin s → ℕ) → (A : JetKernelOneStepSelections f e) →
      JetKernelOneStepWickHistories (b e A) (w e A) → VectorMeasure Y ℂ)
    (a τ lam : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam)
    (hreserve : a + 4 * τ ≤ 1) (M : ℝ≥0∞)
    (hμ : ∀ e ∈ E, ∀ A H,
      (∫⁻ y, weight y ∂(μ e A H).variation) ≤
        ENNReal.ofReal (∏ i, a ^ (e i) * τ ^ (f i - e i)) * M) :
    ENNReal.ofReal (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
      (∫⁻ y, weight y ∂(∑ e ∈ E, ∑ A, ∑ H, μ e A H).variation) ≤
      ENNReal.ofReal (4 / ((s : ℝ) * (s - 1 : ℕ)) * lam ^ (s - 1) * (1 / 2 : ℝ) ^ s) * M := by
  let F (e : Fin s → ℕ) : ℝ := ∏ i, a ^ (e i) * τ ^ (f i - e i)
  let K (e : Fin s → ℕ) (A : JetKernelOneStepSelections f e) : ℝ :=
    Nat.card (JetKernelOneStepWickHistories (b e A) (w e A))
  have hF (e : Fin s → ℕ) : 0 ≤ F e := by
    unfold F
    exact Finset.prod_nonneg (fun i _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hτ _))
  have hK (e : Fin s → ℕ) (A : JetKernelOneStepSelections f e) : 0 ≤ K e A := by
    unfold K
    positivity
  have hsum :
      (∫⁻ y, weight y ∂(∑ e ∈ E, ∑ A, ∑ H, μ e A H).variation) ≤
        ENNReal.ofReal (∑ e ∈ E, (∑ A, K e A) * F e) * M := by
    refine (referenceUV_weightedVariation_finsetSum_le E _ weight).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun e _ => mul_nonneg (Finset.sum_nonneg (fun A _ => hK e A)) (hF e)),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun e he => ?_
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ weight).trans ?_
    rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg
      (fun A _ => mul_nonneg (hK e A) (hF e)), Finset.sum_mul]
    refine Finset.sum_le_sum fun A _ => ?_
    refine (referenceUV_weightedVariation_finsetSum_le Finset.univ _ weight).trans ?_
    calc
      _ ≤ ∑ _H : JetKernelOneStepWickHistories (b e A) (w e A), ENNReal.ofReal (F e) * M :=
        Finset.sum_le_sum (fun H _ => hμ e he A H)
      _ = _ := by
        rw [ENNReal.ofReal_mul (hK e A)]
        simp only [K, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card,
          nsmul_eq_mul, ENNReal.ofReal_natCast]
        ac_rfl
  have hcount := jetKernelOneStep_selected_histories_branching_reserve f hs E hE
    q b w hcapacity a τ lam ha hτ hlam hreserve
  have hfac : 0 ≤ 4 * lam ^ (s - 1) / (s.factorial : ℝ) := by positivity
  refine (mul_le_mul_right hsum _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hfac]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hcount) M

private theorem referenceUV_branching_half_tail (J : ℕ) :
    (∑ n ∈ Finset.range J, (1/2 : ℝ)^(n+2)) ≤ 1/2 := by
  have hsum : (∑ n ∈ Finset.range J, (1/2 : ℝ)^(n+2)) =
      (1/2 : ℝ)*(1-(1/2 : ℝ)^J) := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, show J+2 = J+1+1 from rfl, pow_succ, pow_succ (1/2 : ℝ) J]
      ring
  rw [hsum]
  exact mul_le_of_le_one_right (by norm_num) (sub_le_self _ (by positivity))

/-- The ordered branching bounds give the quadratic budget in the one-step bound for the irrelevant
norm and its telescoped linear difference budget in the one-step difference bound. The input mass
is in the incoming scale weights, and the factor four accounts for
the change of scale. -/
theorem referenceUV_branching_shell_budgets
    (J : ℕ) (lam U : ℝ) (hlam : 0 ≤ lam) (hU : 0 ≤ U) (hsmall : lam*U ≤ 1) :
    (∑ n ∈ Finset.range J, (4/(((n:ℝ)+2)*((n:ℝ)+1))) *
      (lam*U)^(n+1) * (1/2 : ℝ)^(n+2) * U) ≤ lam*U^2 ∧
      (∑ n ∈ Finset.range J, (4/((n:ℝ)+1)) *
        (lam*U)^(n+1) * (1/2 : ℝ)^(n+2)) ≤ 2*lam*U := by
  have hpow (n : ℕ) : (lam*U)^(n+1) ≤ lam*U := by
    rw [pow_succ]
    exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hsmall)
  have hden (n : ℕ) : (4/(((n:ℝ)+2)*((n:ℝ)+1))) ≤ 2 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hden' (n : ℕ) : (4/((n:ℝ)+1)) ≤ 4 := by
    apply (div_le_iff₀ (by positivity)).2
    linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · calc
      _ ≤ ∑ n ∈ Finset.range J, 2*(lam*U)*(1/2 : ℝ)^(n+2)*U := by
        apply Finset.sum_le_sum
        intro n _
        gcongr
        · exact hden n
        · exact hpow n
      _ = (2*lam*U^2) * ∑ n ∈ Finset.range J, (1/2 : ℝ)^(n+2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (referenceUV_branching_half_tail J)
          (by positivity : 0 ≤ 2*lam*U^2)
        linarith
  · calc
      _ ≤ ∑ n ∈ Finset.range J, 4*(lam*U)*(1/2 : ℝ)^(n+2) := by
        apply Finset.sum_le_sum
        intro n _
        gcongr
        · exact hden' n
        · exact hpow n
      _ = (4*lam*U) * ∑ n ∈ Finset.range J, (1/2 : ℝ)^(n+2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro n _
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (referenceUV_branching_half_tail J)
          (by positivity : 0 ≤ 4*lam*U)
        linarith

end TiltedIsing.Impl.RG
