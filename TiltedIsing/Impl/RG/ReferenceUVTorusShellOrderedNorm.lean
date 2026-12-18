-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellBranchingWeights
public import TiltedIsing.Impl.RG.ReferenceUVTorusOrderedBlockEncoding
public import TiltedIsing.Impl.RG.ReferenceUVTorusBlockAllocation
import Mathlib.Tactic

/-! # Summing the actual ordered shell budgets over outgoing degrees -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- At fixed incoming orders, the ordered nonlinear shell budget sums
over all source colors and retained degrees with the tree factor.
Only the independent incoming masses and their bare factorials remain. -/
theorem referenceUV_torusOrderedShell_steinerBudget_le
    {r q d b : ℕ} (hb : 2 ≤ b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (δ : ℝ)
    (R Q F : Fin b → ℕ) (hocc : ∀ i, 0 < F i + Q i ∧ Even (F i))
    (T : Fin q ≃ Σ i, Fin (Q i))
    (U : Finset (Finset (Fin (2*d)))) (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (μ a A : ℝ) (hΓ : 1 ≤ 1000 * (2 : ℝ)^h) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hr : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A) :
    let Γ := 1000 * (2 : ℝ)^h
    let K (i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
      referenceUV_torusCoefficient (r := R i) L hL v χ β M h n (finSumFinEquiv.symm ⟨0,(hocc i).1⟩)
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
        referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F
          (fun i j => χ (T.symm ⟨i,j⟩)) u α δ (ENNReal.ofReal μ))) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)) *
        (ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
          ((r.factorial : ℝ)*(q.factorial : ℝ))) *
          ∏ i, ENNReal.ofReal (A^(F i)) *
            ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool,
              ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i χ β).variation) := by
  classical
  intro Γ K
  let N (i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K i χ β).variation
  let U₀ := ∏ i, ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, N i χ β
  let c := ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ)))
  let B := fun t => referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)
  let G (u : Finset (Fin (2*d))) := ∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
    referenceUV_torusOrderedBlockBudget (r := r) (q := q) L hL M h n v R Q F
      (fun i j => χ (T.symm ⟨i,j⟩)) u α δ (ENNReal.ofReal μ)
  have hcol (u : Finset (Fin (2*d))) : G u ≤ c * U₀ * B u.card := by
    unfold G
    calc
      _ ≤ ∑ χ : Fin q → Bool, c * (∑ β : ∀ i, Fin (F i) → Bool × Bool,
            ∏ i, N i (fun j => χ (T.symm ⟨i,j⟩)) (β i)) * B u.card := by
        refine Finset.sum_le_sum fun χ _ => ?_
        exact referenceUV_torusOrderedBlockBudget_sum_colors_le_of_occupied L hL M h n v R Q F hocc
          (fun i j => χ (T.symm ⟨i,j⟩)) u δ (ENNReal.ofReal μ)
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, referenceUV_orderedSourceColors_sum_product Q F T N]
  let E := U.image Finset.card
  let C := ((b-2).factorial : ℝ) / (2 : ℝ)^b * (μ/Γ)^(b-1)
  have hB := referenceUV_torusRetainedSubsetBudget_sum_degree_le hb F E Γ μ a A hΓ hμ ha hr
  have hB' : (∑ t ∈ E, ENNReal.ofReal (a^t) * B t) ≤ ENNReal.ofReal (C * A^(∑ i,F i)) := hB
  have hC : 0 ≤ C := by unfold C Γ; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ a + 4*Real.sqrt Γ).trans hr
  calc
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * G u) ≤
        ∑ u ∈ U, ENNReal.ofReal (a^u.card) * (c * U₀ * B u.card) :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hcol u)
    _ = (c * U₀) * ∑ t ∈ E, ENNReal.ofReal (a^t) * B t := by
      unfold E
      rw [Finset.sum_image hU, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ac_rfl)
    _ ≤ (c * U₀) * ENNReal.ofReal (C * A^(∑ i,F i)) := mul_le_mul' le_rfl hB'
    _ = _ := by
      rw [ENNReal.ofReal_mul hC]
      have hpow : ENNReal.ofReal (A^(∑ i,F i)) = ∏ i, ENNReal.ofReal (A^(F i)) := by
        rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hA _)]
      rw [hpow]
      unfold c C
      simp only [U₀, N, Finset.prod_mul_distrib]
      ac_rfl

set_option backward.isDefEq.respectTransparency false in
/-- The summed difference budget of a fixed ordered block family.
The retained degree sum uses the count with a factor four at every
vertex, leaving room for the two possible undifferenced inputs. -/
theorem referenceUV_torusOrderedShellDifference_steinerBudget_le
    {r q d b : ℕ} (hb : 2 ≤ b)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n n' : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (δ : ℝ)
    (R Q F : Fin b → ℕ) (hocc : ∀ i, 0 < F i + Q i ∧ Even (F i))
    (T : Fin q ≃ Σ i, Fin (Q i))
    (U : Finset (Finset (Fin (2*d)))) (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (μ a A : ℝ) (hΓ : 1 ≤ 1000 * (2 : ℝ)^h) (hμ : 0 ≤ μ) (ha : 0 ≤ a)
    (hr : a + 4 * Real.sqrt (1000 * (2 : ℝ)^h) ≤ A) :
    let Γ := 1000 * (2 : ℝ)^h
    let K p (i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
      referenceUV_torusCoefficient (r := R i) L hL v χ β M h p (finSumFinEquiv.symm ⟨0,(hocc i).1⟩)
    let N p (i : Fin b) χ β := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K p i χ β).variation
    let D (i : Fin b) χ β := ∫⁻ x, referenceUV_torusSteinerWeight L δ x ∂(K n i χ β - K n' i χ β).variation
    let N₀ (i : Fin b) := ENNReal.ofReal (A^(F i)) *
      ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, (N n i χ β + N n' i χ β)
    let D₀ (i : Fin b) := ENNReal.ofReal (A^(F i)) *
      ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, D i χ β
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) *
      (∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
        referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q) L hL M h n n' v R Q F
          (fun i j => χ (T.symm ⟨i,j⟩)) u α δ (ENNReal.ofReal μ))) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)) *
        (ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
          ((r.factorial : ℝ)*(q.factorial : ℝ))) * referenceUV_markedAllocationProduct N₀ D₀) := by
  classical
  intro Γ K N D N₀ D₀
  let C (l i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    if i = l then D i χ β else N n i χ β + N n' i χ β
  let Tφ (χ : Fin q → Bool) (i : Fin b) : Fin (Q i) → Bool := fun j => χ (T.symm ⟨i,j⟩)
  let cb := ENNReal.ofReal ((∏ i, ((R i).factorial : ℝ)*((Q i).factorial : ℝ)) /
    ((r.factorial : ℝ)*(q.factorial : ℝ)))
  let W := ∑ l : Fin b, ∏ i, ∑ χ : Fin (Q i) → Bool, ∑ β : Fin (F i) → Bool × Bool, C l i χ β
  let B := fun t => referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal μ)
  let G (u : Finset (Fin (2*d))) := ∑ χ : Fin q → Bool, ∑ α : Fin u.card → Bool × Bool,
    referenceUV_torusOrderedBlockDifferenceBudget (r := r) (q := q) L hL M h n n' v R Q F
      (Tφ χ) u α δ (ENNReal.ofReal μ)
  have hW : (∑ χ : Fin q → Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∑ l : Fin b, ∏ i, C l i (Tφ χ i) (β i)) = W := by
    let F₀ (χ : Fin q → Bool) (β : ∀ i, Fin (F i) → Bool × Bool) (l : Fin b) :=
      ∏ i, C l i (Tφ χ i) (β i)
    have h₁ (χ : Fin q → Bool) : (∑ β, ∑ l, F₀ χ β l) = ∑ l, ∑ β, F₀ χ β l := Finset.sum_comm
    simp_rw [show ∀ χ β l, (∏ i, C l i (Tφ χ i) (β i)) = F₀ χ β l from fun _ _ _ => rfl, h₁]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => referenceUV_orderedSourceColors_sum_product Q F T (C l)
  have hcol (u : Finset (Fin (2*d))) : G u ≤ cb * W * B u.card := by
    unfold G
    calc
      _ ≤ ∑ χ : Fin q → Bool, cb *
          (∑ β : ∀ i, Fin (F i) → Bool × Bool, ∑ l : Fin b, ∏ i, C l i (Tφ χ i) (β i)) * B u.card := by
        refine Finset.sum_le_sum fun χ _ => ?_
        exact referenceUV_torusOrderedBlockDifferenceBudget_sum_colors L hL M h n n' v R Q F hocc
          (Tφ χ) u δ (ENNReal.ofReal μ)
      _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hW]
  let E := U.image Finset.card
  let C₀ := ((b-2).factorial : ℝ) / (4 : ℝ)^b * (μ/Γ)^(b-1)
  have hB : (∑ t ∈ E, ENNReal.ofReal (a^t) * B t) ≤ ENNReal.ofReal (C₀ * A^(∑ i,F i)) :=
    referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp hb F E Γ μ a A hΓ hμ ha hr
  have hC₀ : 0 ≤ C₀ := by unfold C₀ Γ; positivity
  have hA : 0 ≤ A := (by positivity : 0 ≤ a+4*Real.sqrt Γ).trans hr
  have hAW : W * ENNReal.ofReal (A^(∑ i,F i)) = referenceUV_markedAllocationProduct N₀ D₀ := by
    have hpow : ENNReal.ofReal (A^(∑ i,F i)) = ∏ i, ENNReal.ofReal (A^(F i)) := by
      rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hA _)]
    rw [hpow]
    unfold W referenceUV_markedAllocationProduct
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hl : i = l
    · simp only [C, ite_eq_left hl, D₀, mul_comm]
    · simp only [C, ite_eq_right hl, N₀, mul_comm]
  calc
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * G u) ≤
        ∑ u ∈ U, ENNReal.ofReal (a^u.card) * (cb * W * B u.card) :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hcol u)
    _ = (cb * W) * ∑ t ∈ E, ENNReal.ofReal (a^t) * B t := by
      calc
        _ = ∑ u ∈ U, (cb * W) * (ENNReal.ofReal (a^u.card) * B u.card) :=
          Finset.sum_congr rfl (fun _ _ => by ac_rfl)
        _ = _ := by
          unfold E
          rw [← Finset.mul_sum, Finset.sum_image hU]
    _ ≤ (cb * W) * ENNReal.ofReal (C₀ * A^(∑ i,F i)) := mul_le_mul' le_rfl hB
    _ = _ := by
      rw [ENNReal.ofReal_mul hC₀]
      rw [show (cb * W) * (ENNReal.ofReal C₀ * ENNReal.ofReal (A^(∑ i,F i))) =
        ENNReal.ofReal C₀ * (cb * (W * ENNReal.ofReal (A^(∑ i,F i)))) from by ac_rfl, hAW]

end TiltedIsing.Impl.RG
