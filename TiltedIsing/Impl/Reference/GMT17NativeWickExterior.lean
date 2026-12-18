-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeFiniteStep
public import TiltedIsing.Impl.Reference.GMT17NativeKineticTranslation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.Tactic

/-! # The exterior-algebra Wick map

For a skew pairing, the change of Clifford form from zero to zero with
the negative pairing sums all signed contractions. Taking its scalar
part yields the ordered Wick recursion used in the native finite step.
The change-of-form construction handles the signs from reordering words. -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open scoped BigOperators

variable {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

/-- The linear sum of all contractions, including the uncontracted word.
The negative form makes the contracted term in the recursion positive. -/
noncomputable def exteriorWick (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0) :
    ExteriorAlgebra ℂ M →ₗ[ℂ] ExteriorAlgebra ℂ M :=
  CliffordAlgebra.changeForm (Q := 0) (Q' := 0) (B := -B) (by
    ext x
    simp [LinearMap.BilinMap.toQuadraticMap_apply, hB])

theorem exteriorWick_one (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0) :
    exteriorWick B hB 1 = 1 := CliffordAlgebra.changeForm_one _

theorem exteriorWick_ι_mul (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (x : M) (U : ExteriorAlgebra ℂ M) :
    exteriorWick B hB (ExteriorAlgebra.ι ℂ x * U) =
      ExteriorAlgebra.ι ℂ x * exteriorWick B hB U +
        CliffordAlgebra.contractLeft (B x) (exteriorWick B hB U) := by
  unfold exteriorWick
  rw [CliffordAlgebra.changeForm_ι_mul, LinearMap.neg_apply, map_neg,
    LinearMap.neg_apply, sub_neg_eq_add]

private theorem map_contractLeft (f : M →ₗ[ℂ] N) (d : Module.Dual ℂ N)
    (U : ExteriorAlgebra ℂ M) :
    ExteriorAlgebra.map f (CliffordAlgebra.contractLeft (d ∘ₗ f) U) =
      CliffordAlgebra.contractLeft d (ExteriorAlgebra.map f U) := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [CliffordAlgebra.contractLeft_algebraMap, map_zero, AlgHom.commutes,
      CliffordAlgebra.contractLeft_algebraMap]
  | add U V hU hV => simp only [map_add, hU, hV]
  | ι_mul x U hU =>
    simp only [CliffordAlgebra.contractLeft_ι_mul, map_sub, map_mul, map_smul, hU,
      LinearMap.comp_apply, ExteriorAlgebra.map_apply_ι]

/-- A linear change of generators that preserves the pairings commutes
with the signed sum of contractions. -/
theorem exteriorWick_natural_of_pairing (f : M →ₗ[ℂ] N)
    (B : LinearMap.BilinForm ℂ M) (D : LinearMap.BilinForm ℂ N)
    (hB : ∀ x, B x x = 0) (hD : ∀ y, D y y = 0)
    (hf : ∀ x y, D (f x) (f y) = B x y) (U : ExteriorAlgebra ℂ M) :
    exteriorWick D hD (ExteriorAlgebra.map f U) =
      ExteriorAlgebra.map f (exteriorWick B hB U) := by
  induction U using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [AlgHom.commutes]
    simp only [exteriorWick, CliffordAlgebra.changeForm_algebraMap, AlgHom.commutes]
  | add U V hU hV => simp only [map_add, hU, hV]
  | ι_mul U x hU =>
    change exteriorWick D hD (ExteriorAlgebra.map f (ExteriorAlgebra.ι ℂ x * U)) = _
    simp only [map_mul, ExteriorAlgebra.map_apply_ι, exteriorWick_ι_mul, map_add, hU]
    have hform : D (f x) ∘ₗ f = B x := LinearMap.ext (hf x)
    rw [← map_contractLeft, hform]

/-- The ordered exterior product of a list of generators. -/
@[expose] noncomputable def exteriorWord (w : List M) : ExteriorAlgebra ℂ M :=
  (w.map (ExteriorAlgebra.ι ℂ)).prod

private theorem exteriorWord_cons (x : M) (w : List M) :
    exteriorWord (x :: w) = ExteriorAlgebra.ι ℂ x * exteriorWord w := rfl

private theorem contractLeft_exteriorWord (d : Module.Dual ℂ M) (w : List M) :
    CliffordAlgebra.contractLeft d (exteriorWord w) =
      ∑ i : Fin w.length, ((-1 : ℂ) ^ i.val * d (w.get i)) •
        exteriorWord (w.eraseIdx i.val) := by
  induction w with
  | nil => simp [exteriorWord]
  | cons a w ih =>
    rw [exteriorWord_cons, CliffordAlgebra.contractLeft_ι_mul]
    simp only [List.length_cons]
    rw [ih, Fin.sum_univ_succ, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp only [Fin.val_zero, pow_zero, List.get_eq_getElem, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, one_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ,
      exteriorWord_cons, mul_smul_comm, pow_succ, mul_neg, mul_one, neg_mul, neg_smul]

private theorem exteriorWick_ι_mul_word (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (a : M) (w : List M) :
    exteriorWick B hB (exteriorWord (a :: w)) =
      ExteriorAlgebra.ι ℂ a * exteriorWick B hB (exteriorWord w) +
        ∑ i : Fin w.length, ((-1 : ℂ) ^ i.val * B a (w.get i)) •
          exteriorWick B hB (exteriorWord (w.eraseIdx i.val)) := by
  rw [exteriorWord_cons, exteriorWick_ι_mul, exteriorWick,
    ← CliffordAlgebra.changeForm_contractLeft, contractLeft_exteriorWord]
  simp only [map_sum, map_smul]

private theorem wickMoment_exteriorWord_aux {A α : Type*} [Ring A] [Algebra ℂ A]
    (F : ExteriorAlgebra ℂ M →ₐ[ℂ] A)
    (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (e : α → M) (decode : α → Leg) (C : Leg → Leg → ℂ)
    (k : ℕ) (w : List α) (hw : w.length ≤ k)
    (hF : ∀ a ∈ w, F (ExteriorAlgebra.ι ℂ (e a)) = 0)
    (hpair : ∀ a ∈ w, ∀ b ∈ w, B (e a) (e b) = C (decode a) (decode b)) :
    F (exteriorWick B hB (exteriorWord (w.map e))) =
      algebraMap ℂ A (wickMoment C k (w.map decode)) := by
  induction k generalizing w with
  | zero =>
    have h : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
    subst w
    simp [exteriorWord, exteriorWick_one, wickMoment]
  | succ k ih =>
    cases w with
    | nil => simp [exteriorWord, exteriorWick_one, wickMoment]
    | cons a w =>
      simp only [List.map_cons, exteriorWick_ι_mul_word, map_add, map_mul,
        hF a (List.mem_cons_self ..), zero_mul, zero_add, map_sum, map_smul, wickMoment]
      have he : (w.map e).length = w.length := List.length_map e
      have hd : (w.map decode).length = w.length := List.length_map decode
      refine Fintype.sum_equiv ((finCongr he).trans (finCongr hd).symm) _ _ ?_
      intro i
      let j : Fin w.length := finCongr he i
      have hget : (w.map e).get i = e (w.get j) := by
        simp only [List.get_eq_getElem, List.getElem_map, j, finCongr_apply, Fin.val_cast]
      have hdecode : (w.map decode).get ((finCongr he).trans (finCongr hd).symm i) =
          decode (w.get j) := by
        simp only [List.get_eq_getElem, List.getElem_map, Equiv.trans_apply, j,
          finCongr_symm, finCongr_apply, Fin.val_cast]
      have hval : (((finCongr he).trans (finCongr hd).symm) i).val = i.val := rfl
      have hmem {x : α} (hx : x ∈ w.eraseIdx i.val) : x ∈ a :: w :=
        List.mem_cons_of_mem _ (List.mem_of_mem_eraseIdx hx)
      have hlen : (w.eraseIdx i.val).length ≤ k :=
        (List.length_eraseIdx_le _ _).trans (by simpa using hw)
      rw [hget, hdecode, hval, List.eraseIdx_map, List.eraseIdx_map,
        hpair a (List.mem_cons_self ..) (w.get j) (List.mem_cons_of_mem _ (List.get_mem _ _)),
        ih _ hlen (fun _ hx => hF _ (hmem hx))
          (fun _ hx _ hy => hpair _ (hmem hx) _ (hmem hy))]
      simp only [Algebra.smul_def, map_mul]

/-- An algebra map killing the internal generators retains exactly the
fully contracted coefficient, with the same fuel as the native Wick sum. -/
theorem exteriorWick_word_project_of_kill {A α : Type*} [Ring A] [Algebra ℂ A]
    (F : ExteriorAlgebra ℂ M →ₐ[ℂ] A)
    (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (e : α → M) (decode : α → Leg) (C : Leg → Leg → ℂ) (w : List α)
    (hF : ∀ a ∈ w, F (ExteriorAlgebra.ι ℂ (e a)) = 0)
    (hpair : ∀ a ∈ w, ∀ b ∈ w, B (e a) (e b) = C (decode a) (decode b)) :
    F (exteriorWick B hB (exteriorWord (w.map e))) =
      algebraMap ℂ A (wickMoment C w.length (w.map decode)) :=
  wickMoment_exteriorWord_aux F B hB e decode C w.length w le_rfl hF hpair

/-- Unpaired spectator generators factor through the Wick map on the left.
Their pairings vanish against the entire generator space. -/
theorem exteriorWick_spectators_of_pairing_zero
    (B : LinearMap.BilinForm ℂ M) (hB : ∀ x, B x x = 0)
    (w : List M) (h : ∀ x ∈ w, B x = 0) (U : ExteriorAlgebra ℂ M) :
    exteriorWick B hB (exteriorWord w * U) = exteriorWord w * exteriorWick B hB U := by
  induction w with
  | nil => simp [exteriorWord]
  | cons x w ih =>
    have hx := h x (List.mem_cons_self ..)
    simp only [exteriorWord_cons, mul_assoc, exteriorWick_ι_mul, hx,
      map_zero, LinearMap.zero_apply, add_zero]
    rw [ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

end TiltedIsing.Impl.Reference.GMT17Native
