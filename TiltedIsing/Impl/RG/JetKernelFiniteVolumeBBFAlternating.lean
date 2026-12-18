-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFLiftedWeight
import Mathlib.Tactic

/-! # Alternating projection of the anchored quotient rows

The signed selected chart stores ordered rows. Comparing it with the
bulk jet-kernel representative uses the same exterior permutation
average, with the new first occurrence pinned after each permutation.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

private theorem fin_cons_reanchor {X : Type*} [AddCommGroup X] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) (x : Fin n → X) :
    let y : Fin (n + 1) → X := Fin.cons 0 x
    (Fin.cons 0 (fun j => y (σ j.succ) - y (σ 0)) : Fin (n + 1) → X) =
      fun i => y (σ i) - y (σ 0) := by
  intro y
  funext i
  cases i using Fin.cases <;> simp

/-- A permutation on complete positioned words acts bijectively on
relative coordinates by moving the pin to the permuted first slot. -/
@[expose] def finiteVolumeBBFReanchorPermutation {X : Type*} [AddCommGroup X] {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) : (Fin n → X) ≃ (Fin n → X) where
  toFun x j :=
    let y : Fin (n + 1) → X := Fin.cons 0 x
    y (σ j.succ) - y (σ 0)
  invFun x j :=
    let y : Fin (n + 1) → X := Fin.cons 0 x
    y (σ.symm j.succ) - y (σ.symm 0)
  left_inv x := by
    funext j
    simp only [fin_cons_reanchor, Equiv.apply_symm_apply, Fin.cons_succ, Fin.cons_zero, zero_sub,
      sub_neg_eq_add, sub_add_cancel]
  right_inv x := by
    funext j
    simp only [fin_cons_reanchor, Equiv.symm_apply_apply, Fin.cons_succ, Fin.cons_zero, zero_sub,
      sub_neg_eq_add, sub_add_cancel]

private theorem finiteVolumeJetDiameter_comp_equiv
    (Γ : AddSubgroup (ℤ × ℤ)) {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → Q[Γ]) :
    finiteVolumeJetDiameter Γ (x ∘ σ) = finiteVolumeJetDiameter Γ x := by
  letI := finiteVolumeJetPseudoMetric Γ
  rw [finiteVolumeJetDiameter_eq_diam, finiteVolumeJetDiameter_eq_diam,
    Set.range_comp, σ.surjective.range_eq, Set.image_univ]

/-- The normalized exterior projection in the quotient gauge. The
phase for reanchoring an external word appears as the quotient of
its old and new gauges. -/
@[expose] noncomputable def finiteVolumeBBFAlternatingRow
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {n : ℕ}
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ)
    (α : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) : ℂ :=
  let G := fun (a : Fin (n + 2) → JetLeg) (y : Fin (n + 1) → Q[Γ]) =>
    ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (y j)
  ((n + 2).factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin (n + 2)),
    (Equiv.Perm.sign σ : ℂ) * (G α x)⁻¹ *
      (G (α ∘ σ) (finiteVolumeBBFReanchorPermutation σ x) *
        F (α ∘ σ) (finiteVolumeBBFReanchorPermutation σ x))

/-- External antisymmetrization is contractive in the fixed-degree
quotient row norm. Each permutation preserves both the derivative
weight and the spatial diameter. -/
theorem finiteVolumeBBFAlternatingRow_weighted_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) (hτ : ∀ w x, ‖τ w x‖ = 1)
    (κ s : ℝ) (hs : 0 ≤ s) {n : ℕ}
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 1) → Q[Γ]) → ℂ) :
    let W := fun (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) =>
      s ^ jetWordOrder a * finiteVolumeJetBBFPositionWeight Γ κ s (Fin.cons 0 x)
    (∑ a, ∑ x, W a x * ‖finiteVolumeBBFAlternatingRow Γ τ F a x‖) ≤
      ∑ a, ∑ x, W a x * ‖F a x‖ := by
  intro W
  let P := Equiv.Perm (Fin (n + 2))
  let R (σ : P) := finiteVolumeBBFReanchorPermutation (X := Q[Γ]) σ
  have hw (σ : P) (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      W (a ∘ σ) (R σ x) = W a x := by
    have horder : jetWordOrder (a ∘ σ) = jetWordOrder a :=
      Equiv.sum_comp σ (fun j => (a j).2.order)
    dsimp only [W]
    rw [horder]
    congr 1
    let y : Fin (n + 2) → Q[Γ] := Fin.cons 0 x
    have hx : (Fin.cons 0 (R σ x) : Fin (n + 2) → Q[Γ]) =
        fun i => (y ∘ σ) i + -(y (σ 0)) := by
      change (Fin.cons 0 (fun j => y (σ j.succ) - y (σ 0)) : Fin (n + 2) → Q[Γ]) = _
      rw [show (Fin.cons 0 (fun j => y (σ j.succ) - y (σ 0)) : Fin (n + 2) → Q[Γ]) =
          fun i => y (σ i) - y (σ 0) from fin_cons_reanchor σ x]
      simp only [sub_eq_add_neg, Function.comp_apply]
    rw [hx, finiteVolumeJetBBFPositionWeight_translate]
    unfold finiteVolumeJetBBFPositionWeight
    rw [finiteVolumeJetDiameter_comp_equiv Γ σ]
  have hw₀ (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      0 ≤ W a x := mul_nonneg (pow_nonneg hs _) (Real.exp_pos _).le
  let c : ℝ := ((n + 2).factorial : ℝ)⁻¹
  have hc : 0 ≤ c := by positivity
  have hpoint (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) :
      ‖finiteVolumeBBFAlternatingRow Γ τ F a x‖ ≤ c * ∑ σ : P, ‖F (a ∘ σ) (R σ x)‖ := by
    unfold finiteVolumeBBFAlternatingRow
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    apply mul_le_mul_of_nonneg_left _ hc
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro σ _
    simp only [norm_mul, norm_inv, norm_prod, finiteVolumeBBFLegGauge_norm Γ τ hτ,
      Finset.prod_const_one, inv_one, one_mul, firstTree_unitSign_norm]
    rfl
  calc
    _ ≤ ∑ a, ∑ x, c * ∑ σ : P, W a x * ‖F (a ∘ σ) (R σ x)‖ := by
      apply Finset.sum_le_sum
      intro a _
      apply Finset.sum_le_sum
      intro x _
      exact (mul_le_mul_of_nonneg_left (hpoint a x) (hw₀ a x)).trans_eq (by
        rw [mul_left_comm, Finset.mul_sum])
    _ = c * ∑ σ : P, ∑ a, ∑ x, W a x * ‖F a x‖ := by
      let f := fun (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) (σ : P) =>
        W a x * ‖F (a ∘ σ) (R σ x)‖
      change (∑ a, ∑ x, c * ∑ σ, f a x σ) = _
      simp only [← Finset.mul_sum]
      congr 1
      have he (a) : (∑ x, ∑ σ, f a x σ) = ∑ σ, ∑ x, f a x σ := Finset.sum_comm
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro σ _
      calc
        _ = ∑ a, ∑ x, W (a ∘ σ) (R σ x) * ‖F (a ∘ σ) (R σ x)‖ := by simp_rw [hw, f]
        _ = _ := by
          let E := Equiv.piCongrLeft (fun _ => JetLeg) σ.symm
          have he (a : Fin (n + 2) → JetLeg) : E a = a ∘ σ := by
            funext j
            simp [E, Equiv.piCongrLeft_apply]
          simp_rw [← he]
          calc
            _ = ∑ a, ∑ x, W (E a) x * ‖F (E a) x‖ :=
              Finset.sum_congr rfl (fun a _ => Equiv.sum_comp (R σ) (fun x => W (E a) x * ‖F (E a) x‖))
            _ = _ := Equiv.sum_comp E (fun a => ∑ x, W a x * ‖F a x‖)
    _ = _ := by
      have hp : Fintype.card P = (n + 2).factorial := by simp only [P, ← Nat.card_eq_fintype_card, Nat.card_perm, Nat.card_fin]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp, c]
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]

/-- Once the output charges are put in the periodic gauge, the
alternating projection commutes with summing the pinned lattice
images. The same quotient phase is removed on both sides. -/
theorem finiteVolumeBBFAlternatingRow_eq_periodized_alternating
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]]
    (τ : Fin 2 → AddChar (ℤ × ℤ) ℂ) {n : ℕ}
    (F : (Fin (n + 2) → JetLeg) → (Fin (n + 2) → ℤ × ℤ) → ℂ)
    (ht : ∀ α z t, F α (fun i => z i + t) = F α z) :
    let Y := fun (x : Fin (n + 1) → Q[Γ]) =>
      {y : Fin (n + 1) → ℤ × ℤ // ∀ i, (y i : Q[Γ]) = x i}
    (∀ α x, Summable (fun y : Y x => F α (Fin.cons 0 y.val))) →
    let G := fun (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) =>
      ∏ j, finiteVolumeBBFLegGauge Γ τ (a j.succ).1 (x j)
    let R := fun α x => (G α x)⁻¹ * ∑' y : Y x, F α (Fin.cons 0 y.val)
    ∀ α x, finiteVolumeBBFAlternatingRow Γ τ R α x =
      (G α x)⁻¹ * ∑' y : Y x, jetKernelOneStepAlternating F α (Fin.cons 0 y.val) := by
  intro Y hs G R α x
  let P := Equiv.Perm (Fin (n + 2))
  let L (σ : P) := finiteVolumeBBFReanchorPermutation (X := ℤ × ℤ) σ
  let Q (σ : P) := finiteVolumeBBFReanchorPermutation (X := Q[Γ]) σ
  let p (y : Fin (n + 1) → ℤ × ℤ) : Fin (n + 1) → Q[Γ] := fun j => y j
  have hp (σ : P) (y : Fin (n + 1) → ℤ × ℤ) : p (L σ y) = Q σ (p y) := by
    let v : Fin (n + 2) → ℤ × ℤ := Fin.cons 0 y
    let w : Fin (n + 2) → Q[Γ] := Fin.cons 0 (p y)
    have he (i : Fin (n + 2)) : (v i : Q[Γ]) = w i := by
      cases i using Fin.cases <;> rfl
    funext j
    change ((v (σ j.succ) - v (σ 0) : ℤ × ℤ) : Q[Γ]) = w (σ j.succ) - w (σ 0)
    rw [QuotientAddGroup.mk_sub, he, he]
  let e (σ : P) : Y x ≃ Y (Q σ x) :=
    (L σ).subtypeEquiv (by
      intro y
      change (∀ j, p y j = x j) ↔ (∀ j, p (L σ y) j = Q σ x j)
      rw [← funext_iff, ← funext_iff, hp]
      exact ((Q σ).injective.eq_iff).symm)
  have heq (σ : P) (y : Y x) :
      F (α ∘ σ) (Fin.cons 0 (e σ y).val) = F (α ∘ σ) (Fin.cons 0 y.val ∘ σ) := by
    let v : Fin (n + 2) → ℤ × ℤ := Fin.cons 0 y.val
    have hh : (Fin.cons 0 (e σ y).val : Fin (n + 2) → ℤ × ℤ) =
        fun i => (v ∘ σ) i + -(v (σ 0)) := by
      change (Fin.cons 0 (fun j => v (σ j.succ) - v (σ 0)) : Fin (n + 2) → ℤ × ℤ) = _
      rw [show (Fin.cons 0 (fun j => v (σ j.succ) - v (σ 0)) : Fin (n + 2) → ℤ × ℤ) =
          fun i => v (σ i) - v (σ 0) from fin_cons_reanchor σ y.val]
      simp only [sub_eq_add_neg, Function.comp_apply]
    rw [hh]
    exact ht _ _ _
  have hS (σ : P) : Summable (fun y : Y x => F (α ∘ σ) (Fin.cons 0 y.val ∘ σ)) :=
    ((e σ).summable_iff.mpr (hs (α ∘ σ) (Q σ x))).congr (heq σ)
  have hperm (σ : P) : (∑' y : Y (Q σ x), F (α ∘ σ) (Fin.cons 0 y.val)) =
      ∑' y : Y x, F (α ∘ σ) (Fin.cons 0 y.val ∘ σ) := by
    rw [← (e σ).tsum_eq]
    exact tsum_congr fun y => heq σ y
  have hG (a : Fin (n + 2) → JetLeg) (x : Fin (n + 1) → Q[Γ]) : G a x ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    unfold finiteVolumeBBFLegGauge
    split_ifs
    · exact inv_ne_zero ((τ _).val_isUnit _).ne_zero
    · exact ((τ _).val_isUnit _).ne_zero
  unfold finiteVolumeBBFAlternatingRow jetKernelOneStepAlternating
  have hsum (σ : P) : Summable fun y : Y x =>
      (Equiv.Perm.sign σ : ℂ) * F (α ∘ σ) (Fin.cons 0 y.val ∘ σ) := (hS σ).mul_left _
  rw [tsum_mul_left, Summable.tsum_finsetSum (fun σ _ => hsum σ)]
  rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  change _ * ((Equiv.Perm.sign σ : ℂ) * (G α x)⁻¹ *
    (G (α ∘ σ) (Q σ x) * R (α ∘ σ) (Q σ x))) = _
  dsimp only [R]
  rw [← mul_assoc (G (α ∘ σ) (Q σ x)) (G (α ∘ σ) (Q σ x))⁻¹,
    mul_inv_cancel₀ (hG (α ∘ σ) (Q σ x)), one_mul, hperm, tsum_mul_left]
  ring

end TiltedIsing.Impl.RG
