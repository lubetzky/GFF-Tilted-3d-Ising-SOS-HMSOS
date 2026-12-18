-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelWickFactorials
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Finite displacement sums at fixed Wick occurrences -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators

private theorem residualWhite_not_mem {q r : ℕ} (h : ContractionHistory q r)
    (a : Fin (q - r)) : contractionResidualWhite h a ∉ contractionHistoryWhite h := by
  induction r generalizing q with
  | zero => simp [contractionHistoryWhite]
  | succ r ih =>
    cases q with
    | zero => exact h.elim
    | succ q =>
      rcases h with ⟨i, j, h⟩
      simp only [contractionResidualWhite, contractionHistoryWhite, List.mem_cons, List.mem_map]
      rintro (ha | ⟨b, hb, he⟩)
      · exact Fin.succAbove_ne _ _ ha
      · exact ih h _ (Fin.succAbove_right_injective he ▸ hb)

private noncomputable def selectedResidualEquiv {q r : ℕ} (hr : r ≤ q)
    (selected : Fin r ↪ Fin q) (residual : Fin (q - r) ↪ Fin q)
    (hd : ∀ i j, selected i ≠ residual j) : Fin r ⊕ Fin (q - r) ≃ Fin q := by
  let f := Sum.elim selected residual
  have hf : Function.Injective f :=
    Function.Injective.sumElim selected.injective residual.injective
      hd
  have hcard : Fintype.card (Fin r ⊕ Fin (q - r)) = Fintype.card (Fin q) := by
    simp [Nat.add_sub_of_le hr]
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩)

/-- The selected tree lines and the residual minor use every original
black occurrence exactly once. -/
noncomputable def wickBlackSlots {q r : ℕ} (h : ContractionHistory q r) (hr : r ≤ q) :
    Fin r ⊕ Fin (q - r) ≃ Fin q :=
  selectedResidualEquiv hr (jetKernelOneStepHistoryBlackEmbedding h) (contractionResidualBlack h)
    (fun i j he => contractionResidualBlack_not_mem h j
      (he ▸ List.get_mem _ (Fin.cast (contractionHistoryBlack_length h).symm i)))

/-- The selected tree lines and the residual minor use every original
white occurrence exactly once. -/
noncomputable def wickWhiteSlots {q r : ℕ} (h : ContractionHistory q r) (hr : r ≤ q) :
    Fin r ⊕ Fin (q - r) ≃ Fin q :=
  selectedResidualEquiv hr (jetKernelOneStepHistoryWhiteEmbedding h) (contractionResidualWhite h)
    (fun i j he => residualWhite_not_mem h j
      (he ▸ List.get_mem _ (Fin.cast (contractionHistoryWhite_length h).symm i)))

private theorem matching_average {I J A B : Type*} [Fintype I] [Fintype J]
    [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J] (b : I ≃ J) (w : I ≃ J)
    (c : J → A → ℂ) (d : J → B → ℂ) (G : I → A → B → ℂ) :
    (∑ x : J → A, ∑ y : J → B, ((∏ i, c i (x i)) * (∏ i, d i (y i))) *
        ∏ i, G i (x (b i)) (y (w i))) =
      ∏ i, ∑ u : A, ∑ v : B, c (b i) u * d (w i) v * G i u v := by
  classical
  let B₁ := Equiv.piCongrLeft' (fun _ : J => A) b.symm
  let B₂ := Equiv.piCongrLeft' (fun _ : J => B) w.symm
  calc
    _ = ∑ x : I → A, ∑ y : I → B, ∏ i, c (b i) (x i) * d (w i) (y i) * G i (x i) (y i) := by
      rw [← Equiv.sum_comp B₁.symm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Equiv.sum_comp B₂.symm]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Equiv.prod_comp b, ← Equiv.prod_comp w (fun j => d j (B₂.symm y j))]
      simp only [B₁, B₂, Equiv.piCongrLeft'_symm, Equiv.symm_symm,
        Equiv.piCongrLeft'_apply, Equiv.symm_apply_apply]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    _ = _ := by
      simp only [Fintype.prod_sum]

/-- At fixed interpolation parameters, independent signed sums at the
contracted slots replace each covariance by its two-endpoint average.
The selected lines stay selected, and the residual determinant stays
on its original rows and columns. -/
theorem wickHistory_sum_covariance_det {q r : ℕ} (h : ContractionHistory q r) (hr : r ≤ q)
    {A B : Type*} [Fintype A] [Fintype B] (c : Fin q → A → ℂ) (d : Fin q → B → ℂ)
    (G : Fin q → Fin q → A → B → ℂ) (P : Fin (q - r) → Fin (q - r) → ℂ) :
    let C (x : Fin q → A) (y : Fin q → B) : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => G i j (x i) (y j)
    let E : Matrix (Fin q) (Fin q) ℂ :=
      fun i j => ∑ u, ∑ v, c i u * d j v * G i j u v
    let minor (M : Matrix (Fin q) (Fin q) ℂ) : Matrix (Fin (q - r)) (Fin (q - r)) ℂ :=
      fun i j => P i j * M (contractionResidualBlack h i) (contractionResidualWhite h j)
    (∑ x : Fin q → A, ∑ y : Fin q → B, ((∏ i, c i (x i)) * (∏ j, d j (y j))) *
      (contractionCovarianceProduct (C x y) h * (minor (C x y)).det)) =
      contractionCovarianceProduct E h * (minor E).det := by
  classical
  intro C E minor
  simp only [Matrix.det_apply', Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → B)))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin (q - r)))))]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin q → A)))
    (t := (Finset.univ : Finset (Equiv.Perm (Fin (q - r)))))]
  apply Finset.sum_congr rfl
  intro π _
  let b := (Equiv.sumCongr (Equiv.refl (Fin r)) π).trans (wickBlackSlots h hr)
  let w := wickWhiteSlots h hr
  let F (i : Fin r ⊕ Fin (q - r)) (u : A) (v : B) :=
    (Sum.elim (fun _ => 1) (fun j => P (π j) j) i) * G (b i) (w i) u v
  have hrow (x : Fin q → A) (y : Fin q → B) :
      contractionCovarianceProduct (C x y) h *
        (∏ j, minor (C x y) (π j) j) =
        ∏ i, F i (x (b i)) (y (w i)) := by
    rw [jetKernelOneStep_history_covariance_prod, Fintype.prod_sum_type]
    simp [C, minor, F, b, w, wickBlackSlots, wickWhiteSlots, selectedResidualEquiv]
  have hmean :
      contractionCovarianceProduct E h * (∏ j, minor E (π j) j) =
        ∏ i, ∑ u, ∑ v, c (b i) u * d (w i) v * F i u v := by
    rw [jetKernelOneStep_history_covariance_prod, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro i _
      simp [E, F, b, w, wickBlackSlots, wickWhiteSlots, selectedResidualEquiv]
    · apply Finset.prod_congr rfl
      intro i _
      change P (π i) i * (∑ u, ∑ v, _) = _
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      change P (π i) i * (_ * _ * _) = _ * _ * (P (π i) i * _)
      rw [show b (Sum.inr i) = contractionResidualBlack h (π i) from rfl,
        show w (Sum.inr i) = contractionResidualWhite h i from rfl]
      ring
  have haverage := matching_average b w c d F
  calc
    _ = (Equiv.Perm.sign π : ℂ) *
        (∑ x : Fin q → A, ∑ y : Fin q → B, ((∏ i, c i (x i)) * (∏ j, d j (y j))) *
          ∏ i, F i (x (b i)) (y (w i))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [← hrow]
      ring
    _ = (Equiv.Perm.sign π : ℂ) *
        (contractionCovarianceProduct E h * (∏ j, minor E (π j) j)) :=
      congrArg ((Equiv.Perm.sign π : ℂ) * ·) (haverage.trans hmean.symm)
    _ = _ := by ring

/-- The powers associated with selected lines and residual Gram slots
multiply to the single product over original contracted occurrences.
This counts every moved sine slot and every pre-existing jet once. -/
theorem wickHistory_slotFactor_product {q r : ℕ} (h : ContractionHistory q r) (hr : r ≤ q)
    {M : Type*} [CommMonoid M] (L R : Fin q → M) :
    (∏ i, L (jetKernelOneStepHistoryBlackEmbedding h i) *
      R (jetKernelOneStepHistoryWhiteEmbedding h i)) *
      ((∏ i, L (contractionResidualBlack h i)) * ∏ i, R (contractionResidualWhite h i)) =
        (∏ i, L i) * ∏ i, R i := by
  have hl : (∏ i, L (jetKernelOneStepHistoryBlackEmbedding h i)) *
      (∏ i, L (contractionResidualBlack h i)) = ∏ i, L i := by
    rw [← (wickBlackSlots h hr).prod_comp L, Fintype.prod_sum_type]
    simp [wickBlackSlots, selectedResidualEquiv]
  have hw : (∏ i, R (jetKernelOneStepHistoryWhiteEmbedding h i)) *
      (∏ i, R (contractionResidualWhite h i)) = ∏ i, R i := by
    rw [← (wickWhiteSlots h hr).prod_comp R, Fintype.prod_sum_type]
    simp [wickWhiteSlots, selectedResidualEquiv]
  rw [Finset.prod_mul_distrib, mul_mul_mul_comm, hl, hw]

end TiltedIsing.Impl.RG.Packet3
