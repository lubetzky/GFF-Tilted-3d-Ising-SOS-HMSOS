-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorMarkedTail
import Mathlib.Tactic

/-! # Mixed activity bound from the two inputs and their difference

The two ordinary endpoints share a budget. The marked endpoint has
its own budget, which stays linear throughout the BBF response.
-/

public section

open scoped ENNReal InnerProductSpace

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Normalizing each of the three support activities before taking
their sum gives a common majorant and keeps the small difference
factor outside the perturbative order sum. -/
theorem pinnedWeightedActivity_siteLogTail_defect_le_of_rooted
    {d : ℕ} (C : Matrix (Fin d) (Fin d) ℂ)
    (u v : Fin d → CorrectGramSpace) (hgram : ∀ s s', C s s' = ⟪u s, v s'⟫_ℂ)
    {γ : ℝ} (hu : ∀ s, ‖u s‖ ≤ γ) (hv : ∀ s, ‖v s‖ ≤ γ)
    (W V : Algebra d)
    (hW : ∀ S, (monomialBasis d).repr W S ≠ 0 → Even S.card)
    (hV : ∀ S, (monomialBasis d).repr V S ≠ 0 → Even S.card)
    (sw : Finset (Fin (2*d)) → ℝ≥0∞) (ω : Fin (2*d) → Fin (2*d) → ℝ≥0∞)
    (hmono : ∀ S U, S.Nonempty → S ⊆ U → sw S ≤ sw U)
    (hglue : ∀ (r : ℕ) (τ : Fin (r+1) → Finset (Fin (2*d)))
      (T : {T : Finset (ForestPair (Fin (r+1))) // T ∈ wickSpanningTrees})
      (x y : Fin r → Fin (2*d)), (∀ j, x j ∈ τ (firstTreeLabelledParent T j)) →
        (∀ j, y j ∈ τ j.succ) →
          sw (Finset.univ.biUnion τ) ≤ (∏ j, sw (τ j)) * ∏ j, ω (x j) (y j))
    {lam : ℝ} (hlam : 1 ≤ lam) {G α ε : ℝ≥0∞}
    (hα0 : α ≠ 0) (hαt : α ≠ ⊤) (hε0 : ε ≠ 0) (hεt : ε ≠ ⊤)
    {a : ℝ} (ha : 0 < a)
    (hrow : ∀ g, ∑' h, 2 * genKernel C g h * ω g h ≤ G) :
    let b (X : Algebra d) (S : Finset (Fin (2*d))) :=
      ENNReal.ofReal (‖(monomialBasis d).repr X S‖ * (lam + max 1 γ)^S.card) * sw S
    let cost (X : Algebra d) (g : Fin (2*d)) :=
      ∑' S : {S : Finset (Fin (2*d)) // g ∈ S}, b X S.val * rootedTreeExpWeight (ENNReal.ofReal a) S.val
    (∀ g, cost W g ≤ α) → (∀ g, cost V g ≤ α) → (∀ g, cost (W-V) g ≤ ε) →
    ∀ g, pinnedWeightedActivity lam sw (basisTsum (monomialBasis d)
      (fun n => siteLogCoefficient C W (n+2) - siteLogCoefficient C V (n+2))) g ≤
      (3 * ε) * ∑' n : ℕ, ((n+2 : ℕ) : ℝ≥0∞) * (12 * (G * α / ENNReal.ofReal a))^(n+1) := by
  classical
  intro b cost hWa hVa hDe g
  let B (S : Finset (Fin (2*d))) := α⁻¹ * b W S + α⁻¹ * b V S + ε⁻¹ * b (W-V) S
  have hB (g : Fin (2*d)) :
      (∑' S : {S : Finset (Fin (2*d)) // g ∈ S},
        B S.val * rootedTreeExpWeight (ENNReal.ofReal a) S.val) ≤ 3 := by
    have he : α⁻¹ * α = 1 := ENNReal.inv_mul_cancel hα0 hαt
    have hf : ε⁻¹ * ε = 1 := ENNReal.inv_mul_cancel hε0 hεt
    simp only [B, add_mul, mul_assoc, ENNReal.tsum_add, ENNReal.tsum_mul_left]
    exact (add_le_add (add_le_add (mul_le_mul' le_rfl (hWa g))
      (mul_le_mul' le_rfl (hVa g))) (mul_le_mul' le_rfl (hDe g))).trans_eq (by rw [he, hf]; norm_num)
  have hdomW S : b W S ≤ α * B S := by
    dsimp only [B]
    rw [mul_add, mul_add, ← mul_assoc, ENNReal.mul_inv_cancel hα0 hαt, one_mul]
    exact (le_self_add (b := α * (α⁻¹ * b V S))).trans le_self_add
  have hdomV S : b V S ≤ α * B S := by
    dsimp only [B]
    rw [mul_add, mul_add, ← mul_assoc α α⁻¹ (b V S), ENNReal.mul_inv_cancel hα0 hαt, one_mul]
    exact (le_add_self (a := b V S)).trans le_self_add
  have hdomD S : b (W-V) S ≤ ε * B S := by
    dsimp only [B]
    rw [mul_add, ← mul_assoc ε ε⁻¹, ENNReal.mul_inv_cancel hε0 hεt, one_mul]
    exact le_add_self
  apply pinnedWeightedActivity_siteLogTail_defect_le_of_marked C W V (zero_le_one.trans hlam) sw g
  intro n i
  let Y (j : Fin (n+2)) := if j < i then W else if i = j then W-V else V
  let A (j : Fin (n+2)) := if j = i then ε else α
  have hD S (hS : (monomialBasis d).repr (W-V) S ≠ 0) : Even S.card := by
    by_contra he
    exact hS (by simp [show (monomialBasis d).repr W S = 0 by contrapose! he; exact hW _ he,
      show (monomialBasis d).repr V S = 0 by contrapose! he; exact hV _ he])
  have hY (j : Fin (n+2)) (S : Finset (Fin (2*d))) :
      (monomialBasis d).repr (Y j) S ≠ 0 → Even S.card := by
    unfold Y
    split_ifs <;> first | exact hW S | exact hV S | exact hD S
  have hdom j S : b (Y j) S ≤ A j * B S := by
    rcases lt_trichotomy j i with h | rfl | h
    · simpa only [Y, A, ite_eq_left h, ite_eq_right h.ne] using hdomW S
    · simpa only [Y, A, lt_irrefl, ite_false, ite_true] using hdomD S
    · simpa only [Y, A, ite_eq_right (not_lt_of_gt h), ite_eq_right h.ne, ite_eq_right h.ne'] using hdomV S
  have hbnd := pinned_siteMixedLogCoefficient_spatial_le C u v hgram hu hv (n+1) Y hY
    sw ω hmono (hglue (n+1)) hlam ha hrow B A hB hdom g
  refine hbnd.trans_eq ?_
  have hA : (∏ j, A j) = ε * α^(n+1) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have h' : (∏ j ∈ (Finset.univ.erase i), A j) =
        ∏ _j ∈ (Finset.univ.erase i), α := by
      exact Finset.prod_congr rfl fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj)
    rw [h', Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, show n+2-1 = n+1 by omega]
    simp [A]
  rw [hA, div_eq_mul_inv, div_eq_mul_inv, show (12 : ℝ≥0∞) = 4 * 3 by norm_num]
  rw [show 4 * 3 * (G * α * (ENNReal.ofReal a)⁻¹) =
      α * (4 * (G * 3 * (ENNReal.ofReal a)⁻¹)) by ac_rfl,
    mul_pow α (4 * (G * 3 * (ENNReal.ofReal a)⁻¹))]
  ac_rfl

end TiltedIsing.Impl.Reference.SiteCluster
