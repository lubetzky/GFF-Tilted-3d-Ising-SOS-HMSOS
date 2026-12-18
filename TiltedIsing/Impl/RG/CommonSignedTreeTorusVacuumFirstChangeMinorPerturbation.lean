-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GramHadamardNode
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumFirstChangeBorder
import Mathlib.Tactic

/-! # Small Gram perturbations of a determinant with uniformly bounded minors -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Matrix
open scoped InnerProductSpace

private noncomputable def splitMinorRows {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if i ∈ s then E i j else A i j

private noncomputable def splitMinorEntries {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (s t : Finset (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => if (i ∈ s ↔ j ∈ t) then splitMinorRows A E s i j else 0

private theorem splitMinorRows_det_eq_sum {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (s : Finset (Fin n)) :
    (splitMinorRows A E s).det =
      ∑ t : Finset (Fin n), if s.card = t.card then (splitMinorEntries A E s t).det else 0 := by
  classical
  let f (σ : Equiv.Perm (Fin n)) := ((Equiv.Perm.sign σ : ℤ) : ℂ) *
    ∏ j, splitMinorRows A E s (σ j) j
  let g (t : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :=
    if s.card = t.card then ((Equiv.Perm.sign σ : ℤ) : ℂ) *
      ∏ j, splitMinorEntries A E s t (σ j) j else 0
  have hg (t : Finset (Fin n)) :
      (if s.card = t.card then (splitMinorEntries A E s t).det else 0) = ∑ σ, g t σ := by
    by_cases ht : s.card = t.card <;> simp [g,ht,det_apply']
  simp_rw [hg]
  rw [Finset.sum_comm, det_apply']
  change (∑ σ, f σ) = ∑ σ, ∑ t, g t σ
  apply Finset.sum_congr rfl
  intro σ _
  let t₀ := s.map σ.symm.toEmbedding
  have ht₀ (j : Fin n) : j ∈ t₀ ↔ σ j ∈ s := by
    simp only [t₀, Finset.mem_map, Equiv.toEmbedding_apply]
    exact ⟨fun ⟨a,ha,h⟩ => by rwa [← h, Equiv.apply_symm_apply],
      fun h => ⟨σ j,h,σ.symm_apply_apply j⟩⟩
  rw [Finset.sum_eq_single t₀]
  · simp only [g, t₀, Finset.card_map, ite_true, f]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    exact (ite_eq_left (ht₀ j).symm).symm
  · intro t _ ht
    by_cases hc : s.card = t.card
    · have h : ∃ j, ¬ (σ j ∈ s ↔ j ∈ t) := by
        by_contra! h
        apply ht
        ext j
        exact (h j).symm.trans (ht₀ j).symm
      obtain ⟨j,hj⟩ := h
      have hz : (∏ i, splitMinorEntries A E s t (σ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp [splitMinorEntries,hj])
      simp [g,hc,hz]
    · simp [g,hc]
  · simp

private noncomputable def splitMinorEquiv {n : ℕ} (s : Finset (Fin n)) :
    Fin s.card ⊕ Fin (sᶜ : Finset (Fin n)).card ≃ Fin n := by
  classical
  exact (Equiv.sumCongr
    (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    ((Fintype.equivFinOfCardEq (Fintype.card_coe (sᶜ : Finset (Fin n)))).symm.trans
      (Equiv.subtypeEquivRight fun i => Finset.mem_compl))).trans (Equiv.sumCompl (· ∈ s))

private theorem splitMinorEquiv_inl {n : ℕ} (s : Finset (Fin n)) (i : Fin s.card) :
    splitMinorEquiv s (.inl i) ∈ s :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm i).property

private theorem splitMinorEquiv_inr {n : ℕ} (s : Finset (Fin n))
    (i : Fin (sᶜ : Finset (Fin n)).card) : splitMinorEquiv s (.inr i) ∉ s :=
  Finset.mem_compl.mp
    (((Fintype.equivFinOfCardEq (Fintype.card_coe (sᶜ : Finset (Fin n)))).symm i).property)

private theorem splitMinorEntries_norm_le
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A E : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ (m : ℕ) (r c : Fin m ↪ Fin n), ‖(A.submatrix r c).det‖ ≤ 1)
    (U W : Fin n → H) (hE : ∀ i j, E i j = ⟪U i,W j⟫_ℂ)
    (s t : Finset (Fin n)) (hst : s.card = t.card) :
    ‖(splitMinorEntries A E s t).det‖ ≤ (∏ i ∈ s, ‖U i‖) * ∏ j ∈ t, ‖W j‖ := by
  classical
  have hst' : (sᶜ : Finset (Fin n)).card = (tᶜ : Finset (Fin n)).card := by
    rw [Finset.card_compl,Finset.card_compl,hst]
  let r := splitMinorEquiv s
  let c := (Equiv.sumCongr (finCongr hst) (finCongr hst')).trans (splitMinorEquiv t)
  let re := Function.Embedding.inl.trans r.toEmbedding
  let ce := Function.Embedding.inl.trans c.toEmbedding
  let ra := Function.Embedding.inr.trans r.toEmbedding
  let ca := Function.Embedding.inr.trans c.toEmbedding
  have he : (splitMinorEntries A E s t).submatrix r c =
      fromBlocks (E.submatrix re ce) 0 0 (A.submatrix ra ca) := by
    have hr₁ i : r (.inl i) ∈ s := splitMinorEquiv_inl s i
    have hr₂ i : r (.inr i) ∉ s := splitMinorEquiv_inr s i
    have hc₁ i : c (.inl i) ∈ t := splitMinorEquiv_inl t (i.cast hst)
    have hc₂ i : c (.inr i) ∉ t := splitMinorEquiv_inr t (i.cast hst')
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [splitMinorEntries, splitMinorRows, submatrix_apply, of_apply, hr₁, hr₂, hc₁,
        hc₂, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        true_iff, false_iff, not_true_eq_false, not_false_eq_true, ite_true, ite_false, Matrix.zero_apply] <;>
      rfl
  rw [← norm_det_submatrix_equiv r c, he, det_fromBlocks_zero₂₁, norm_mul]
  have hGram : E.submatrix re ce = Matrix.of fun i j => ⟪U (re i),W (ce j)⟫_ℂ := by
    ext i j
    exact hE _ _
  rw [hGram]
  refine (mul_le_mul (gramHadamardNode _ _ _) (hA _ ra ca)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [mul_one]
  congr 1
  · rw [← Finset.prod_map Finset.univ re (fun i => ‖U i‖)]
    congr 1
    ext i
    change i ∈ Finset.univ.map re ↔ i ∈ s
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact splitMinorEquiv_inl _ _
    · intro hi
      refine Finset.mem_map.mpr ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe s)) ⟨i,hi⟩, Finset.mem_univ _,?_⟩
      simp [re, r, splitMinorEquiv]
  · rw [← Finset.prod_map Finset.univ ce (fun j => ‖W j‖)]
    congr 1
    ext i
    change i ∈ Finset.univ.map ce ↔ i ∈ t
    constructor
    · rintro hi
      obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
      exact splitMinorEquiv_inl t (j.cast hst)
    · intro hi
      refine Finset.mem_map.mpr ⟨((Fintype.equivFinOfCardEq (Fintype.card_coe t)) ⟨i,hi⟩).cast hst.symm,
        Finset.mem_univ _,?_⟩
      simp [ce, c, splitMinorEquiv]

/-- Perturb a matrix whose square minors have norm at most one.
A Gram perturbation adds one to each of its vector norms in the
product estimate. The base matrix needs no Gram representation. -/
theorem vacuumFirstChange_det_add_le_of_unitMinors
    {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A E : Matrix (Fin n) (Fin n) ℂ)
    (hA : ∀ (m : ℕ) (r c : Fin m ↪ Fin n), ‖(A.submatrix r c).det‖ ≤ 1)
    (U W : Fin n → H) (hE : ∀ i j, E i j = ⟪U i,W j⟫_ℂ) :
    ‖(A + E).det‖ ≤ (∏ i, (1 + ‖U i‖)) * ∏ j, (1 + ‖W j‖) := by
  classical
  have ht : (A + E).det = ∑ s : Finset (Fin n), (splitMinorRows A E s).det := by
    rw [add_comm]
    have h := (Matrix.detRowAlternating (n := Fin n) (R := ℂ)).map_add_univ E A
    change (E+A).det = ∑ s : Finset (Fin n), Matrix.det (s.piecewise E A) at h
    rw [h]
    apply Finset.sum_congr rfl
    intro s _
    congr 1
    ext i j
    by_cases hs : i ∈ s <;> simp [Finset.piecewise,splitMinorRows,hs]
  have hProd (x : Fin n → H) : (∏ i, (1 + ‖x i‖)) = ∑ s : Finset (Fin n), ∏ i ∈ s, ‖x i‖ := by
    simp only [add_comm (1 : ℝ), Fintype.prod_add, Finset.prod_const_one, mul_one]
  rw [ht, hProd U, hProd W, Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [splitMinorRows_det_eq_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  by_cases hst : s.card = t.card
  · simpa only [if_pos hst] using splitMinorEntries_norm_le A E hA U W hE s t hst
  · simp only [if_neg hst, norm_zero]
    positivity

end TiltedIsing.Impl.RG.Packet3

