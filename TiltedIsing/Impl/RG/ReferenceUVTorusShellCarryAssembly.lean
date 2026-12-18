-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusNonlinearShellNorm
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellCarry
import Mathlib.Data.Fin.Pigeonhole
import Mathlib.Tactic

/-! # The exact carry in the pinned torus shell -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The empty band has no connected contribution with two or more
occupied inputs. Each spanning tree would need an integrated pair. -/
theorem referenceUV_torusPlacedCumulant_coord_emptyBand_eq_zero_of_many
    {b d t : ℕ} [Nonempty (Fin b)] {f q : Fin b → ℕ} (hb : 2 ≤ b)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (κ : ∀ i, Fin (f i) → Option (Fin t)) (e : Fin t → GeneratorSpace d)
    (heven : ∀ i, Even (f i))
    (x : ∀ i, (Fin (f i) ⊕ Fin (q i)) → ℝ × ℝ)
    (u : Finset (Fin (2*d))) :
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h h M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ e i (x i))) = 0 := by
  classical
  have ht := referenceUV_torusPlacedCumulant_coord_emptyBand L hL M h 0 β κ e heven x u
  by_cases hall : ∀ i j, (κ i j).isSome
  · let role := referenceUV_torusPlacedRole β κ
    have hrole : ∀ z, role z = .external := by
      intro z
      unfold role referenceUV_torusPlacedRole
      generalize hj : (jetKernelOneStepInputEnum f).symm z = j
      have hk := hall j.1 j.2
      cases he : κ j.1 j.2 <;> simp_all
    have hc (a : FirstTreeFieldRole) (ha : a ≠ .external) : firstTreeRoleCount role a = 0 := by
      haveI : IsEmpty {z // role z = a} := ⟨fun z => ha (z.property.symm.trans (hrole z.val))⟩
      exact Fintype.card_eq_zero
    have hw := hc .fastWhite (by decide)
    have hk := hc .fastBlack (by decide)
    have hbal : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack := hw.trans hk.symm
    have hmarked := referenceUV_torusPlacedCumulant_eq_markedTree_of_balanced L hL M h 0 β κ e heven hbal x u
    simp only [Nat.cast_zero, add_zero] at hmarked
    rw [hmarked]
    unfold gaussianMarkedTreeCoefficient
    apply Finset.sum_eq_zero
    intro S hS
    apply Finset.sum_eq_zero
    intro H hH
    have hh := Fin.le_of_embedding (jetKernelOneStepHistoryBlackEmbedding H)
    have hs := wickSpanningTrees_card hS
    simp only [Fintype.card_fin] at hs
    have hh' : S.card ≤ firstTreeRoleCount role .fastBlack := by simpa using hh
    rw [hk] at hh'
    omega
  · simpa only [Nat.cast_zero, add_zero, hall, if_false] using ht

set_option backward.isDefEq.respectTransparency false in
/-- A family of two or more occupied blocks contributes the zero
measure when the shell is empty. -/
theorem referenceUV_torusShellBlockContraction_emptyBand_eq_zero_of_many
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (v : ReferenceUVSquareTorus L → ℂ)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (hS : 2 ≤ S.card) (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    referenceUV_torusShellBlockContraction L hL M h 0 n v S layout χ u α = 0 := by
  classical
  have hb : 2 ≤ Fintype.card S := by simpa using hS
  haveI : Nonempty (Fin (Fintype.card S)) := ⟨⟨0, by omega⟩⟩
  unfold referenceUV_torusShellBlockContraction
  dsimp only
  split_ifs with hocc
  swap
  · rfl
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro β _
  apply Finset.sum_eq_zero
  intro κ _
  split_ifs with hk hcol
  · let ι := (Fintype.equivFin S).symm
    let F (i : Fin (Fintype.card S)) := (ι i).val.2.val
    let Q (i : Fin (Fintype.card S)) := layout.sourceOrder (ι i)
    let E (a : Fin u.card) := (Pi.basisFun ℂ (Fin (2*d))) (u.orderEmbOfFin rfl a)
    have hd : (fun x : ∀ i, (Fin (F i) ⊕ Fin (Q i)) → ℝ × ℝ =>
        (monomialBasis d).coord u (gaussianCovarianceJointCumulant
          (-referenceUV_bandCovariance L hL h h M)
          (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))) = 0 :=
      funext fun x => referenceUV_torusPlacedCumulant_coord_emptyBand_eq_zero_of_many
        hb L hL M h β κ E (fun i => (hocc i).2) x u
    simp only [Nat.cast_zero, add_zero]
    unfold E F Q ι at hd
    simp only [hd, VectorMeasure.withDensity_zero, VectorMeasure.map_zero]
  · rfl
  · rfl

/-- No full family of positive joint order has zero incoming blocks. -/
theorem referenceUV_torusShellArityCoefficient_zero
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (s n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    referenceUV_torusShellArityCoefficient (r := r) L hL M h s n 0 v χ u α j = 0 := by
  classical
  unfold referenceUV_torusShellArityCoefficient
  apply Finset.sum_eq_zero
  intro S hS
  obtain ⟨l⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have hn := referenceUV_incomingBlocks_filter_card_eq_one S.val (referenceUV_incomingFamily_full S) l
  have hcard := (Finset.mem_filter.mp hS).2
  obtain ⟨T,hT⟩ := Finset.card_eq_one.mp hn
  have hm := Finset.mem_singleton_self T
  rw [← hT] at hm
  exact False.elim ((Finset.notMem_empty T) (Finset.card_eq_zero.mp hcard ▸ (Finset.mem_filter.mp hm).1))

/-- The empty shell fixes the coefficient through its single-input
term. The pinning normalization is already included in the arity
coefficient. -/
theorem referenceUV_torusCoefficient_eq_emptyShellArity_one
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j := by
  classical
  have he := referenceUV_torusCoefficient_eq_sum_shellArity (r := r) L hL M h 0 n (by simpa using hM)
    v hv χ u α j
  simp only [zero_add] at he
  rw [he]
  apply Finset.sum_eq_single 1
  · intro b hb hn
    by_cases hzero : b = 0
    · subst b
      exact referenceUV_torusShellArityCoefficient_zero (r := r) L hL M h 0 n v χ u α j
    · have hb₂ : 2 ≤ b := by omega
      unfold referenceUV_torusShellArityCoefficient
      apply Finset.sum_eq_zero
      intro S hS
      have hcard := (Finset.mem_filter.mp hS).2
      rw [referenceUV_torusShellBlockContraction_emptyBand_eq_zero_of_many L hL M h n v S.val
        (hcard.symm ▸ hb₂), map_zero, smul_zero]
  · intro hn
    obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
    exact (hn (Finset.mem_range.mpr (by have hi := i.isLt; omega))).elim

/-- The positive-order increment splits exactly into the difference
of the two single-input arities and the nonlinear shell coefficient. -/
theorem referenceUV_torusCoefficient_shellIncrement_eq
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d)))
    (α : Fin u.card → Bool × Bool) (j : Fin u.card ⊕ Fin q) :
    referenceUV_torusCoefficient (r := r) L hL v χ α M (h-1) (1+n) j -
        referenceUV_torusCoefficient (r := r) L hL v χ α M h n j =
      (referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n 1 v χ u α j -
        referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j) +
      referenceUV_torusNonlinearShellCoefficient (r := r) L hL M h n v χ u α j := by
  classical
  have hM' : h-1 + (↑(1 : ℕ) : ℤ) + (n : ℤ) ≤ M := by omega
  rw [referenceUV_torusCoefficient_eq_sum_shellArity (r := r) L hL M (h-1) 1 n hM' v hv χ u α j,
    referenceUV_torusCoefficient_eq_emptyShellArity_one (r := r) L hL M h n hM v hv χ u α j]
  let S b := referenceUV_torusShellArityCoefficient (r := r) L hL M (h-1) 1 n b v χ u α j
  let C := referenceUV_torusShellArityCoefficient (r := r) L hL M h 0 n 1 v χ u α j
  change (∑ b ∈ Finset.range (r+q+1), S b) - C =
    S 1 - C + ∑ k ∈ Finset.range (r+q-1), S (k+2)
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin (r+q)))
  have ht : r+q+1 = (r+q-1)+1+1 := by have hi := i.isLt; omega
  rw [ht, Finset.sum_range_succ', Finset.sum_range_succ']
  have hzero : S 0 = 0 := referenceUV_torusShellArityCoefficient_zero (r := r) L hL M (h-1) 1 n v χ u α j
  rw [hzero, add_zero]
  abel

end TiltedIsing.Impl.RG
