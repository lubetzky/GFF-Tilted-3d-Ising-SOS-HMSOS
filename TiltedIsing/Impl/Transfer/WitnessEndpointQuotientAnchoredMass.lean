-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointQuotientAnchorWeight
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFVacuum
import Mathlib.Tactic

/-! # Anchored output mass on the finite quotient -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann
open scoped Classical InnerProductSpace

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

set_option backward.isDefEq.respectTransparency false in
/-- At a distinguished insertion site, the anchored output mass still
pays the absolute root row only once. The pivot-to-site factor remains
inside that root mass, and the ordinary discrepancy and bulk rows keep
their translation-relative masses (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchoredMixedMajorant_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    let V (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        (W root y * finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y (pivot root)).2)) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    (∑ z, jetKernelOneStepCompleteMajorant a g K 1 V z) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r) := by
  intro W V hN hroot
  let charge (t : Q[Γ]) := finiteVolumeJetBBFLineWeight Γ κ s (anchor - t)
  have hcharge (t : Q[Γ]) : 0 < charge t := Real.exp_pos _
  let V₀ (t : Q[Γ]) (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
    (charge t)⁻¹ * ((s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons (anchor - t) x))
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
  have hV t α x : 0 ≤ V₀ t α x :=
    mul_nonneg (inv_nonneg.mpr (hcharge t).le)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)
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
    (hRec t) 1 zero_le_one (V₀ t) (hV t) root pivot (fun i y => W i y.val) (B t)
    (fun i y => hW i y.val) (fun _ => Summable.of_finite) (hB t) line Λ hΛ
    (fun _ _ _ _ => mul_nonneg (sq_nonneg s) (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    (fun _ _ _ => Summable.of_finite) hrow (by
      intro h y x
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm (y,x)).val
      have hpivot : (z ((a.words root).get (pivot root))).2 = 0 := by
        change (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm
          (y, x)).val ((a.words root).get (pivot root))).2 = 0
        rw [jetBBFSpatialEquiv_symm_word, (y root).property, x.property, zero_add]
      have hh := witnessEndpoint_quotientAnchorWeight_le Γ a h root (pivot root) z
        (anchor - t) κ s hκ hs
      rw [hpivot, sub_zero] at hh
      have hw (i : Fin (r + 1)) : finiteVolumeJetBBFPositionWeight Γ κ s
          (fun j => (z ((a.words i).get j)).2) =
          finiteVolumeJetBBFPositionWeight Γ κ s (fun j => ((y i).val j).2) := by
        dsimp only [z]
        simp_rw [jetBBFSpatialEquiv_symm_word]
        exact finiteVolumeJetBBFPositionWeight_translate Γ κ s _ _
      simp_rw [hw] at hh
      have hh' : V₀ t (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
          (∏ i, W i (y i).val) * finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z := by
        dsimp only [V₀, W]
        apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (hcharge t).le)).trans_eq
        change (charge t)⁻¹ * (charge t * _) = _
        exact inv_mul_cancel_left₀ (hcharge t).ne' _
      have hp := finiteVolumeJetBBF_parent_rows_product Γ a g ht κ s root pivot h y x
      dsimp only [W, line, z] at *
      refine (mul_le_mul_of_nonneg_right hh' (norm_nonneg _)).trans_eq ?_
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
        charge t * jetKernelOneStepCompleteMajorant a g (Rec t) 1 (V₀ t) z.val := by
    have hcov : jetKernelOneStepCovariance g (fun i => e (t, z) (Fin.castAdd n i)) =
        jetKernelOneStepCovariance g (fun i => z.val (Fin.castAdd n i)) := by
      ext i j
      exact ht _ _ _
    have hV' :
        V (fun i => (e (t, z) (Fin.natAdd (q + q) i)).1)
          (fun i => (e (t, z) (Fin.natAdd (q + q) i)).2) =
        charge t * V₀ t (fun i => (z.val (Fin.natAdd (q + q) i)).1)
          (fun i => (z.val (Fin.natAdd (q + q) i)).2) := by
      let x : Fin n → Q[Γ] := fun i => (z.val (Fin.natAdd (q + q) i)).2
      have hx : Fin.cons anchor (fun i => x i + t) =
          fun i => Fin.cons (α := fun _ => Q[Γ]) (anchor - t) x i + t := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp
        · rfl
      change (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s
        (Fin.cons anchor (fun i => x i + t)) =
        charge t * ((charge t)⁻¹ * ((s ^ 2)⁻¹ *
          finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons (anchor - t) x)))
      rw [hx, finiteVolumeJetBBFPositionWeight_translate, mul_inv_cancel_left₀ (hcharge t).ne']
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
    simp only [jetKernelOneStepCompleteMajorant, hcov, hV', hprod, mul_assoc]
  let tree : ℝ := Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
    Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i}))
  have hcount (t : Q[Γ]) :
      (∑ z : Pin, charge t * jetKernelOneStepCompleteMajorant a g (Rec t) 1 (V₀ t) z.val) ≤
        charge t * (tree * ((∏ i, B t i) * Λ ^ r)) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (hcharge t).le
    simpa only [Pin, tree, tsum_fintype, one_pow, one_mul, Nat.add_sub_cancel] using hslice t
  have hrootSum : (∑ t, charge t * B t root) ≤ N root := by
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
        (W root (A (t, z)) * finiteVolumeJetBBFLineWeight Γ κ s
          (anchor - (A (t, z) (pivot root)).2)) *
          ‖K root (fun j => (A (t, z) j).1) (fun j => (A (t, z) j).2)‖ =
          charge t * (W root z.val * ‖K root (fun j => (z.val j).1)
            (fun j => (z.val j).2 + t)‖) := by
      dsimp only [A, Equiv.coe_fn_mk, W, charge]
      rw [z.property, zero_add, finiteVolumeJetBBFPositionWeight_translate]
      ring
    simpa only [hterm, ← Finset.mul_sum, B, ite_true] using hroot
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
  simp only [hfac]
  have hcollect (t : Q[Γ]) : charge t * (tree *
      ((B t root * ∏ i ∈ Finset.univ.erase root, N i) * Λ ^ r)) =
      tree * (((charge t * B t root) * ∏ i ∈ Finset.univ.erase root, N i) * Λ ^ r) := by ring
  simp only [hcollect, ← Finset.mul_sum, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hrootSum (Finset.prod_nonneg hnon)) (pow_nonneg hΛ _))
    (Nat.cast_nonneg _)

set_option backward.isDefEq.respectTransparency false in
/-- The signed contraction, before summing selections or specializing the
input charts, obeys the same anchored output estimate. Gram--Hadamard
is applied to the complete residual block (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchoredContraction_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (heven : ∀ i, Even (a.words i).length) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    let V (_ : Fin n → JetLeg) (x : Fin n → Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        (W root y * finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y (pivot root)).2)) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    (∑ α : Fin n → JetLeg, ∑ x : Fin n → Q[Γ],
      V α x * ‖jetKernelOneStepContraction a g K α x‖) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r) := by
  intro W V hN hroot
  refine le_trans ?_ (witnessEndpoint_quotientAnchoredMixedMajorant_le Γ a g ht κ s Λ
    hκ hs hΛ hline root pivot anchor K hK N hN hroot)
  change (∑ α : Fin n → JetLeg, ∑ x : Fin n → Q[Γ],
    V α x * ‖jetKernelOneStepContraction a g K α x‖) ≤
    ∑ z, jetKernelOneStepCompleteMajorant a g K 1 V z
  let I := Fin (q + q) → JetLeg × Q[Γ]
  let O := (Fin n → JetLeg) × (Fin n → Q[Γ])
  let e : O × I ≃ (Fin (q + q + n) → JetLeg × Q[Γ]) :=
    { toFun := fun u => jetKernelOneStepOccurrences u.2 u.1.1 u.1.2
      invFun := fun z =>
        ((fun i => (z (Fin.natAdd (q + q) i)).1, fun i => (z (Fin.natAdd (q + q) i)).2),
          fun i => z (Fin.castAdd n i))
      left_inv := by
        rintro ⟨⟨α, x⟩, z⟩
        simp only [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right]
      right_inv := by
        intro z
        funext i
        induction i using Fin.addCases <;>
          simp only [jetKernelOneStepOccurrences, Fin.append_left, Fin.append_right] }
  have he (α : Fin n → JetLeg) (x : Fin n → Q[Γ]) (z : I) :
      jetKernelOneStepCompleteMajorant a g K 1 V (e ((α, x), z)) =
        V α x * jetKernelOneStepKernelMajorant a g K 1 α x z :=
    jetKernelOneStepCompleteMajorant_occurrences a g K 1 V α x z
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro α _
  apply Finset.sum_le_sum
  intro x _
  simp only [he, ← Finset.mul_sum]
  have h := (jetKernelOneStepContraction_le_majorant_of_summable a heven g A B 1 zero_le_one
    hg hA hB K α x Summable.of_finite).2
  rw [tsum_fintype] at h
  exact mul_le_mul_of_nonneg_left h
    (mul_nonneg (inv_nonneg.mpr (sq_nonneg s)) (Real.exp_pos _).le)

set_option backward.isDefEq.respectTransparency false in
/-- The complete contraction of an arbitrary anchored marked row on a
quotient shell costs one absolute row mass, with relative masses at the
ordinary vertices. With zero outgoing degree there is no field
normalization and no volume factor (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_quotientAnchoredVacuum_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n)) (hn : n = 0)
    (g : JetLeg × Q[Γ] → JetLeg × Q[Γ] → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s Λ : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hΛ : 0 ≤ Λ)
    (hline : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ Λ / s ^ 2)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (anchor : Q[Γ])
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (hK : ∀ i, i ≠ root → ∀ α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (N : Fin (r + 1) → ℝ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : JetLeg × Q[Γ] → H)
    (hg : ∀ l m, g l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ 1) (hB : ∀ m, ‖B m‖ ≤ 1)
    (heven : ∀ i, Even (a.words i).length) :
    let W (i : Fin (r + 1)) (y : Fin (a.words i).length → JetLeg × Q[Γ]) :=
      (s ^ 2)⁻¹ * finiteVolumeJetBBFPositionWeight Γ κ s (fun j => (y j).2)
    (∀ i, i ≠ root →
      (∑ y : {y : Fin (a.words i).length → JetLeg × Q[Γ] // (y (pivot i)).2 = 0},
        W i y.val * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i) →
    ((∑ y : Fin (a.words root).length → JetLeg × Q[Γ],
        (W root y * finiteVolumeJetBBFLineWeight Γ κ s (anchor - (y (pivot root)).2)) *
          ‖K root (fun j => (y j).1) (fun j => (y j).2)‖) ≤ N root) →
    ‖jetKernelOneStepContraction a g K (fun j => (Fin.cast hn j).elim0)
      (fun j => (Fin.cast hn j).elim0)‖ ≤
      s ^ 2 * ((Nat.card (JetKernelOneStepAssignedWickTrees (fun i =>
        Nat.card {j : Fin q ⊕ Fin q // Sum.elim a.blackVertex a.whiteVertex j = i})) : ℝ) *
        ((∏ i, N i) * Λ ^ r)) := by
  intro W hN hroot
  let α : Fin n → JetLeg := fun j => (Fin.cast hn j).elim0
  let x : Fin n → Q[Γ] := fun j => (Fin.cast hn j).elim0
  have hα (b : Fin n → JetLeg) : b = α := funext fun j => (Fin.cast hn j).elim0
  have hx (y : Fin n → Q[Γ]) : y = x := funext fun j => (Fin.cast hn j).elim0
  have h := witnessEndpoint_quotientAnchoredContraction_le Γ a g ht κ s Λ hκ hs hΛ
    hline root pivot anchor K hK N A B hg hA hB heven hN hroot
  rw [Finset.sum_eq_single α
    (fun b _ hb => (hb (hα b)).elim) (fun hz => (hz (Finset.mem_univ _)).elim),
    Finset.sum_eq_single x
      (fun y _ hy => (hy (hx y)).elim) (fun hz => (hz (Finset.mem_univ _)).elim)] at h
  have hw : 1 ≤ finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons anchor x) :=
    Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _))
  have hb := mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr (sq_nonneg s))
  rw [mul_one] at hb
  have hh := (mul_le_mul_of_nonneg_right hb
    (norm_nonneg (jetKernelOneStepContraction a g K α x))).trans h
  exact (div_le_iff₀ (pow_pos hs _)).mp (by simpa only [div_eq_inv_mul] using hh)
    |>.trans_eq (mul_comm _ _)

end TiltedIsing.Impl.Transfer
