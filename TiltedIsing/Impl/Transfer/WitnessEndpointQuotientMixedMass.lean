-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFVacuum
import Mathlib.Tactic

/-! # Finite quotient BBF mass with one absolutely summed vertex -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- A mixed quotient datum with a spatially localized root pays the
root mass over all positions, once. The ordinary rows, including any
single chart discrepancy, use their relative masses. The estimate
covers the scalar and retained sectors without a torus volume factor
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientMixedMajorant_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    let V (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s x
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        W root y * ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    (∑ z, jetKernelOneStepCompleteMajorant a g K 1 V z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r) := by
  intro W V hN hroot
  let Rec (t : Q[Γ]) (i : Fin (r + 1)) (α : Fin (a.words i).length → JetLeg)
      (x : Fin (a.words i).length → Q[Γ]) :=
    K i α (fun j => x j - x (pivot i) + if i = root then t else 0)
  have hRec t i α x u : ‖Rec t i α (fun j => x j + u)‖ = ‖Rec t i α x‖ := by
    simp only [Rec, add_sub_add_right_eq_sub]
  let B (t : Q[Γ]) (i : Fin (r + 1)) :=
    if i = root then ∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
      W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
    else N i
  let line := jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot
  have hrow h y i : ∑' x, line h y i x ≤ Λ := by
    apply (jetBBFParentRow_summable a g ht (finiteVolumeJetBBFLineWeight Γ κ s) s _
      (fun _ _ => Summable.of_finite) hline root pivot h y i).2.trans_eq
    field_simp
  have hW i y : 0 ≤ W i y := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  have hV α x : 0 ≤ V α x := mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le
  have hB (t : Q[Γ]) (i : Fin (r + 1)) :
      (∑' y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖Rec t i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ B t i := by
    rw [tsum_fintype]
    have hy (y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0}) :
        Rec t i (fun j => (y.val j).1) (fun j => (y.val j).2) =
          K i (fun j => (y.val j).1) (fun j => (y.val j).2 + if i = root then t else 0) := by
      simp only [Rec, y.property, sub_zero]
    simp only [hy]
    by_cases hi : i = root
    · subst i
      simp only [B, ite_true, le_refl]
    · simpa only [B, hi, ite_false, add_zero] using hN i hi
  have hslice (t : Q[Γ]) := (jetKernelOneStep_complete_spatial_bound_at_anchor a g (Rec t)
    (hRec t) 1 zero_le_one V hV root pivot (fun i y => W i y.val) (B t)
    (fun i y => hW i y.val) (fun _ => Summable.of_finite) (hB t) line Λ hΛ
    (fun _ _ _ _ => mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (fun _ _ _ => Summable.of_finite) hrow (by
      intro h y x
      have hh := finiteVolumeJetBBF_scaled_weight_gluing Γ a κ s hκ hs root pivot h y x
      have hp := finiteVolumeJetBBF_parent_rows_product Γ a g ht κ s root pivot h y x
      dsimp only [V, W, line] at *
      refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans_eq ?_
      rw [mul_assoc, mul_comm (finiteVolumeJetBBFHistoryLineWeight Γ a κ s _ _), hp]
      congr 1
      congr 1
      ext v
      simp)).2
  let Pin := {z : Fin (q + q + n) → JetLeg × Q[Γ] //
    (z ((a.words root).get (pivot root))).2 = 0}
  let p₀ := (a.words root).get (pivot root)
  let e : Q[Γ] × Pin ≃ (Fin (q + q + n) → JetLeg × Q[Γ]) :=
    { toFun := fun u j => ((u.2.val j).1, (u.2.val j).2 + u.1)
      invFun := fun z => ((z p₀).2, ⟨fun j => ((z j).1, (z j).2 - (z p₀).2), sub_self _⟩)
      left_inv := by
        rintro ⟨t, z⟩
        simp only [show (z.val p₀).2 = 0 from z.property, zero_add]
        exact Prod.ext rfl (Subtype.ext (funext fun j => Prod.ext rfl (add_sub_cancel_right _ _)))
      right_inv := by
        intro z
        exact funext fun j => Prod.ext rfl (sub_add_cancel _ _) }
  have hsame (t : Q[Γ]) (z : Pin) :
      jetKernelOneStepCompleteMajorant a g K 1 V (e (t, z)) =
        jetKernelOneStepCompleteMajorant a g (Rec t) 1 V z.val := by
    have hcov : jetKernelOneStepCovariance g (fun i => e (t, z) (Fin.castAdd n i)) =
        jetKernelOneStepCovariance g (fun i => z.val (Fin.castAdd n i)) := by
      ext i j
      exact ht _ _ _
    have hV' : V (fun i => (e (t, z) (Fin.natAdd (q + q) i)).1)
        (fun i => (e (t, z) (Fin.natAdd (q + q) i)).2) =
        V (fun i => (z.val (Fin.natAdd (q + q) i)).1)
          (fun i => (z.val (Fin.natAdd (q + q) i)).2) := by
      change (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          (fun i => (z.val (Fin.natAdd (q + q) i)).2 + t) =
        (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
          (fun i => (z.val (Fin.natAdd (q + q) i)).2)
      rw [finiteVolumeJetBBFPositionWeight_translate]
    have hprod : ‖jetKernelOneStepInputProduct a K (e (t, z))‖ =
        ‖jetKernelOneStepInputProduct a (Rec t) z.val‖ := by
      simp only [jetKernelOneStepInputProduct, norm_prod]
      apply Finset.prod_congr rfl
      intro i _
      let α := fun j => (z.val ((a.words i).get j)).1
      let x := fun j => (z.val ((a.words i).get j)).2
      change ‖K i α (fun j => x j + t)‖ =
        ‖K i α (fun j => x j - x (pivot i) + if i = root then t else 0)‖
      by_cases hi : i = root
      · have hx : x (pivot i) = 0 := by
          subst i
          exact z.property
        simp only [hx, sub_zero, hi, ite_true]
      · rw [ite_eq_right hi]
        simp only [add_zero, sub_eq_add_neg]
        rw [hK i hi, hK i hi]
    simp only [jetKernelOneStepCompleteMajorant, hcov, hV', hprod]
  let tree : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i}))
  have hcount (t : Q[Γ]) :
      (∑ z : Pin, jetKernelOneStepCompleteMajorant a g (Rec t) 1 V z.val) ≤
        tree * ((∏ i, B t i) * Λ ^ r) := by
    simpa only [Pin, tree, tsum_fintype, one_pow, one_mul, Nat.add_sub_cancel] using hslice t
  have hrootSum : (∑ t, B t root) ≤ N root := by
    let P := {z : Fin (a.words root).length → JetLeg × Q[Γ] // (z (pivot root)).2 = 0}
    let A : Q[Γ] × P ≃ (Fin (a.words root).length → JetLeg × Q[Γ]) :=
      { toFun := fun u j => ((u.2.val j).1, (u.2.val j).2 + u.1)
        invFun := fun z => ((z (pivot root)).2,
          ⟨fun j => ((z j).1, (z j).2 - (z (pivot root)).2), sub_self _⟩)
        left_inv := by
          rintro ⟨t, z⟩
          simp only [z.property, zero_add]
          exact Prod.ext rfl (Subtype.ext (funext fun j => Prod.ext rfl (add_sub_cancel_right _ _)))
        right_inv := fun z => funext fun j => Prod.ext rfl (sub_add_cancel _ _) }
    rw [← A.sum_comp] at hroot
    rw [Fintype.sum_prod_type] at hroot
    have hterm (t : Q[Γ]) (z : P) :
        W root (A (t, z)) * ‖K root (fun j => (A (t, z) j).1) (fun j => (A (t, z) j).2)‖ =
          W root z.val * ‖K root (fun j => (z.val j).1) (fun j => (z.val j).2 + t)‖ := by
      change ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z.val j).2 + t)) * _ =
        ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (z.val j).2)) * _
      rw [finiteVolumeJetBBFPositionWeight_translate]
      rfl
    simp only [hterm] at hroot
    simpa only [B, ite_true] using hroot
  have hnon (i : Fin (r + 1)) (hi : i ∈ Finset.univ.erase root) : 0 ≤ N i :=
    (Finset.sum_nonneg fun y _ => mul_nonneg (hW i y.val) (norm_nonneg _)).trans
      (hN i (Finset.ne_of_mem_erase hi))
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [hsame]
  refine (Finset.sum_le_sum fun t _ => hcount t).trans ?_
  have hfac (t : Q[Γ]) : (∏ i, B t i) = B t root * ∏ i ∈ Finset.univ.erase root, N i := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact ite_eq_right (Finset.ne_of_mem_erase hi)
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ root)]
  simp only [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrootSum (Finset.prod_nonneg hnon)) (pow_nonneg hΛ _))
    (Nat.cast_nonneg _)

end TiltedIsing.Impl.Transfer
