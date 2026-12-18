-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepTreeCount
import Mathlib.Tactic

/-! # Factorial mass of a degree fiber
 Multiplying by the excess-degree factorials
avoids rounding in the leaf-deletion recurrence.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- A nontrivial connected tree cannot have a zero prescribed degree. -/
theorem jetKernelOneStep_tree_card_zero {V : Type*} [Fintype V] [Nontrivial V]
    (d : V → ℕ) (v : V) (hv : d v = 0) :
    Nat.card (JetKernelOneStepTreeFiber V d) = 0 := by
  letI : IsEmpty (JetKernelOneStepTreeFiber V d) := ⟨fun T => by
    have h := T.property.1.preconnected.degree_pos_of_nontrivial v
    rw [T.property.2, hv] at h
    omega⟩
  simp

/-- The two-vertex fiber has at most one tree. -/
theorem jetKernelOneStep_tree_card_two {V : Type*} [Fintype V]
    (d : V → ℕ) (hV : Fintype.card V = 2) :
    Nat.card (JetKernelOneStepTreeFiber V d) ≤ 1 := by
  letI : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have htop (T : JetKernelOneStepTreeFiber V d) : T.val = ⊤ := by
    apply SimpleGraph.edgeFinset_inj.mp
    apply Finset.eq_of_subset_of_card_le
    · exact SimpleGraph.edgeFinset_mono le_top
    · have ht := T.property.1.card_edgeFinset
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV]
      rw [hV] at ht
      change 1 ≤ T.val.edgeFinset.card
      omega
  letI : Subsingleton (JetKernelOneStepTreeFiber V d) := ⟨fun T U =>
    Subtype.ext ((htop T).trans (htop U).symm)⟩
  simpa using Nat.card_le_card_of_injective
    (fun _ : JetKernelOneStepTreeFiber V d => ()) (fun _ _ _ => Subsingleton.elim _ _)

/-- Excess degrees sum to the length of a Prüfer word. -/
theorem jetKernelOneStep_tree_excess_sum {V : Type*} [Fintype V] [Nontrivial V]
    {d : V → ℕ} (T : JetKernelOneStepTreeFiber V d) :
    (∑ v, (d v - 1)) = Fintype.card V - 2 := by
  letI : Nonempty V := inferInstance
  have hd (v : V) : 1 ≤ d v := by
    rw [← T.property.2]
    exact T.property.1.preconnected.degree_pos_of_nontrivial v
  have hs := T.val.sum_degrees_eq_twice_card_edges
  simp_rw [T.property.2] at hs
  have he := T.property.1.card_edgeFinset
  have hsum : (∑ v, (d v - 1)) + Fintype.card V = ∑ v, d v := by
    calc
      _ = (∑ v, (d v - 1)) + ∑ _v : V, 1 := by simp
      _ = ∑ v, ((d v - 1) + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ v, d v := Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hd v))
  omega

/-- Removing one edge at `u` removes one excess-degree factorial factor.
All other vertex factors are preserved exactly. -/
theorem jetKernelOneStep_deleted_factorials {V : Type*} [Fintype V]
    (d : V → ℕ) (v : V) (hv : d v = 1)
    (u : {x : V // x ≠ v}) (hu : 2 ≤ d u) :
    (∏ x, (d x - 1).factorial) = (d u - 1) *
      ∏ w : {x : V // x ≠ v},
        (jetKernelOneStepDeletedDegrees d v u w - 1).factorial := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ v, hv]
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul]
  have hlocal (w : {x : V // x ≠ v}) :
      (d w - 1).factorial = (if w = u then d u - 1 else 1) *
        (jetKernelOneStepDeletedDegrees d v u w - 1).factorial := by
    by_cases hw : w = u
    · subst w
      simp only [jetKernelOneStepDeletedDegrees, ite_true]
      have he : d u - 1 = (d u - 1 - 1) + 1 := by omega
      conv_lhs => rw [he, Nat.factorial_succ]
      congr 1
      omega
    · simp only [jetKernelOneStepDeletedDegrees, hw, ite_false, Nat.sub_zero, one_mul]
  simp_rw [hlocal, Finset.prod_mul_distrib]
  simp

universe u

/-- The cardinality of a degree fiber, multiplied by its excess-degree
factorials, is at most `(s-2)!`. Empty and impossible fibers are included.

The carrier is all labelled simple trees on `V`; `hV`
is `s ≥ 2`. There is no assumed Prüfer encoding or enumeration premise.
The inequality is the degree-refined count. -/
theorem jetKernelOneStep_tree_factorial_mass {V : Type u} [Fintype V]
    (d : V → ℕ) (hV : 2 ≤ Fintype.card V) :
    Nat.card (JetKernelOneStepTreeFiber V d) * (∏ v, (d v - 1).factorial) ≤
      (Fintype.card V - 2).factorial := by
  suffices ∀ n, ∀ (V : Type u) [Fintype V], Fintype.card V = n →
      ∀ d : V → ℕ, 2 ≤ n →
      Nat.card (JetKernelOneStepTreeFiber V d) * (∏ v, (d v - 1).factorial) ≤
        (n - 2).factorial from this _ V rfl d hV
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst hcard d hn
    by_cases hex : Nonempty (JetKernelOneStepTreeFiber V d)
    swap
    · have hz : Nat.card (JetKernelOneStepTreeFiber V d) = 0 := by
        letI : IsEmpty (JetKernelOneStepTreeFiber V d) := not_nonempty_iff.mp hex
        simp
      simp only [hz, zero_mul]
      exact Nat.zero_le _
    let T := hex.some
    letI : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hd (v : V) : 0 < d v := by
      rw [← T.property.2]
      exact T.property.1.preconnected.degree_pos_of_nontrivial v
    by_cases htwo : n = 2
    · have hdone (v : V) : d v = 1 := by
        have hb := T.val.degree_lt_card_verts v
        rw [T.property.2, hcard, htwo] at hb
        have := hd v
        omega
      simp only [hdone, Nat.sub_self, Nat.factorial_zero, Finset.prod_const_one, mul_one]
      simpa only [htwo, Nat.sub_self, Nat.factorial_zero] using
        jetKernelOneStep_tree_card_two d (hcard.trans htwo)
    have hn3 : 3 ≤ n := by omega
    obtain ⟨v, hv⟩ := T.property.1.exists_vert_degree_one_of_nontrivial
    have hvd : d v = 1 := (T.property.2 v).symm.trans hv
    let W := {x : V // x ≠ v}
    have hW : Fintype.card W = n - 1 := by
      change Fintype.card {x : V // x ≠ v} = n - 1
      change Fintype.card ↥(({v} : Set V)ᶜ) = n - 1
      rw [Fintype.card_compl_set]
      simp [hcard]
    letI : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    have hstep (u : W) :
        Nat.card (JetKernelOneStepTreeFiber W (jetKernelOneStepDeletedDegrees d v u)) *
            (∏ x, (d x - 1).factorial) ≤ (d u - 1) * (n - 3).factorial := by
      by_cases hu : 2 ≤ d u
      · rw [jetKernelOneStep_deleted_factorials d v hvd u hu]
        have hi := ih (n - 1) (by omega) W hW
          (jetKernelOneStepDeletedDegrees d v u) (by omega)
        have he : n - 1 - 2 = n - 3 := by omega
        rw [he] at hi
        calc
          _ = (d u - 1) * (Nat.card (JetKernelOneStepTreeFiber W
              (jetKernelOneStepDeletedDegrees d v u)) *
              ∏ w : W, (jetKernelOneStepDeletedDegrees d v u w - 1).factorial) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ hi
      · have hz : jetKernelOneStepDeletedDegrees d v u u = 0 := by
          simp only [jetKernelOneStepDeletedDegrees, ite_true]
          omega
        rw [jetKernelOneStep_tree_card_zero _ u hz, zero_mul]
        exact Nat.zero_le _
    have hsum : (∑ u : W, (d u - 1)) = n - 2 := by
      have hs := jetKernelOneStep_tree_excess_sum T
      rw [hcard] at hs
      rw [Fintype.sum_eq_add_sum_subtype_ne _ v, hvd] at hs
      simpa only [Nat.sub_self, zero_add] using hs
    calc
      _ ≤ (∑ u : W, Nat.card (JetKernelOneStepTreeFiber W
          (jetKernelOneStepDeletedDegrees d v u))) * ∏ x, (d x - 1).factorial :=
        Nat.mul_le_mul_right _ (jetKernelOneStep_tree_card_leaf_bound v hvd)
      _ = ∑ u : W, Nat.card (JetKernelOneStepTreeFiber W
          (jetKernelOneStepDeletedDegrees d v u)) * ∏ x, (d x - 1).factorial :=
        Finset.sum_mul _ _ _
      _ ≤ ∑ u : W, (d u - 1) * (n - 3).factorial := Finset.sum_le_sum (fun u _ => hstep u)
      _ = (n - 2) * (n - 3).factorial := by rw [← Finset.sum_mul, hsum]
      _ = (n - 2).factorial := by
        have he : n - 2 = (n - 3) + 1 := by omega
        conv_rhs => rw [he, Nat.factorial_succ]
        rw [← he]

end TiltedIsing.Impl.RG
