-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarBlockHistoryBudget
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellOrderedNorm
import Mathlib.Tactic

/-! # Weighted degree and source sums for the finite-size block budget -/

public section

open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The same degree reserve applies to both the mixed input and the
finite-size forcing. This lemma sums arbitrary incoming masses,
including the weighted variations on the common quotient chart. -/
theorem referencePlanar_p115_weightedBlockBudget_le_of_colorBound
    {b q d : ℕ} (hb : 2 ≤ b) (F Q : Fin b → ℕ)
    (T : Fin q ≃ Σ i, Fin (Q i))
    (U : Finset (Finset (Fin (2*d))))
    (hU : Set.InjOn (Finset.card : Finset (Fin (2*d)) → ℕ) (↑U : Set (Finset (Fin (2*d)))))
    (Γ η a A : ℝ) (hΓ : 1 ≤ Γ) (hη : 0 ≤ η) (ha : 0 ≤ a)
    (hreserve : a + 4 * Real.sqrt Γ ≤ A)
    (c E : ℝ≥0∞)
    (P N D : ∀ i, (Fin (Q i) → Bool) → (Fin (F i) → Bool × Bool) → ℝ≥0∞)
    (H : (u : Finset (Fin (2*d))) → (Fin q → Bool) → (Fin u.card → Bool × Bool) → ℝ≥0∞) :
    let χ' (χ : Fin q → Bool) (i : Fin b) (j : Fin (Q i)) := χ (T.symm ⟨i,j⟩)
    let marked (l : Fin b) (χ : Fin q → Bool) (β : ∀ i, Fin (F i) → Bool × Bool) :=
      ∏ i, if i = l then D i (χ' χ i) (β i) else N i (χ' χ i) (β i)
    let mass (X : ∀ i, (Fin (Q i) → Bool) → (Fin (F i) → Bool × Bool) → ℝ≥0∞) (i : Fin b) :=
      ENNReal.ofReal (A ^ F i) * ∑ χ, ∑ β, X i χ β
    (∀ u χ, (∑ α, H u χ α) ≤
      c * (∑ β, ((∑ l, marked l χ β) + E * ∏ i, P i (χ' χ i) (β i))) *
        referenceUV_torusRetainedSubsetBudget F u.card Γ (ENNReal.ofReal η)) →
    (∑ u ∈ U, ENNReal.ofReal (a^u.card) * ∑ χ, ∑ α, H u χ α) ≤
      ENNReal.ofReal (((b-2).factorial : ℝ) / (4 : ℝ)^b * (η/Γ)^(b-1)) *
        (c * (referenceUV_markedAllocationProduct (mass N) (mass D) + E * ∏ i, mass P i)) := by
  classical
  intro χ' marked mass hcolor
  let X (l i : Fin b) (χ : Fin (Q i) → Bool) (β : Fin (F i) → Bool × Bool) :=
    if i = l then D i χ β else N i χ β
  let W := ∑ l : Fin b, ∏ i, ∑ χ, ∑ β, X l i χ β
  let V := ∏ i, ∑ χ, ∑ β, P i χ β
  let B t := referenceUV_torusRetainedSubsetBudget F t Γ (ENNReal.ofReal η)
  have hW : (∑ χ, ∑ β, ∑ l, marked l χ β) = W := by
    have hs (χ : Fin q → Bool) : (∑ β, ∑ l, marked l χ β) = ∑ l, ∑ β, marked l χ β :=
      Finset.sum_comm
    simp_rw [hs]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => referenceUV_orderedSourceColors_sum_product Q F T (X l)
  have hV : (∑ χ : Fin q → Bool, ∑ β : ∀ i, Fin (F i) → Bool × Bool,
      ∏ i, P i (χ' χ i) (β i)) = V :=
    referenceUV_orderedSourceColors_sum_product Q F T P
  have hcolors (u : Finset (Fin (2*d))) : (∑ χ, ∑ α, H u χ α) ≤
      c * (W + E * V) * B u.card := by
    refine (Finset.sum_le_sum fun χ _ => hcolor u χ).trans_eq ?_
    simp only [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib, hW, hV, B]
  let C := ((b-2).factorial : ℝ) / (4 : ℝ)^b * (η/Γ)^(b-1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hA : 0 ≤ A := (add_nonneg ha (by positivity)).trans hreserve
  have hpow : ENNReal.ofReal (A^(∑ i,F i)) = ∏ i, ENNReal.ofReal (A^(F i)) := by
    rw [← Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hA _)]
  have hwm : W * ENNReal.ofReal (A^(∑ i,F i)) = referenceUV_markedAllocationProduct (mass N) (mass D) := by
    rw [hpow]
    unfold W referenceUV_markedAllocationProduct
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = l
    · simp only [X, ite_eq_left hi, mass, mul_comm]
    · simp only [X, ite_eq_right hi, mass, mul_comm]
  have hvm : V * ENNReal.ofReal (A^(∑ i,F i)) = ∏ i, mass P i := by
    rw [hpow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => mul_comm _ _
  calc
    _ ≤ ∑ u ∈ U, ENNReal.ofReal (a^u.card) * (c * (W + E * V) * B u.card) :=
      Finset.sum_le_sum fun u _ => mul_le_mul' le_rfl (hcolors u)
    _ = (c * (W + E * V)) * ∑ t ∈ U.image Finset.card, ENNReal.ofReal (a^t) * B t := by
      rw [Finset.sum_image hU, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ac_rfl
    _ ≤ (c * (W + E * V)) * ENNReal.ofReal (C * A^(∑ i,F i)) :=
      mul_le_mul' le_rfl (referenceUV_torusRetainedSubsetBudget_sum_degree_le_sharp
        hb F _ Γ η a A hΓ hη ha hreserve)
    _ = _ := by
      rw [ENNReal.ofReal_mul hC]
      calc
        _ = ENNReal.ofReal C * (c * (W * ENNReal.ofReal (A^(∑ i,F i)) +
              E * (V * ENNReal.ofReal (A^(∑ i,F i))))) := by rw [← mul_assoc E, ← add_mul]; ac_rfl
        _ = _ := by rw [hwm, hvm]

end TiltedIsing.Impl.RG
