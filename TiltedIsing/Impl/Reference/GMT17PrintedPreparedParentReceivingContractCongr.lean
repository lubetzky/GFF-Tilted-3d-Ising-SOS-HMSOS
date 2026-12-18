-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondInheritedChildSum
import Mathlib.Tactic

/-! # Replacing finitely many child polynomials in the signed contraction -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Two finite printed polynomials agree in each degree on every ordered
multilinear test. -/
def TreeWords.ResponseEq (P Q : TreeWords) : Prop :=
  ∀ (d : ℕ) (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ),
    P.response d R = Q.response d R

private theorem read_eq_sum_response (P : TreeWords) (S : Finset ℕ)
    (hS : ∀ M ∈ P, M.1 ∈ S)
    (R : ∀ d : ℕ, MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    P.read (fun u => R u.1 u.2) = ∑ d ∈ S, P.response d (R d) := by
  classical
  induction P with
  | nil => simp [TreeWords.read, TreeWords.sumWords, TreeWords.response]
  | cons M P ih =>
    have hM := hS M (List.mem_cons_self)
    have hP (N : WeightedWord) (hN : N ∈ P) := hS N (List.mem_cons_of_mem M hN)
    simp only [TreeWords.read, TreeWords.sumWords, TreeWords.response, List.map_cons,
      List.sum_cons, Finset.sum_add_distrib, wordShape] at ih ⊢
    rw [← ih hP]
    congr 1
    rw [Finset.sum_eq_single_of_mem M.1 hM]
    · let t (h : M.1 = M.1) : ℂ := M.2.weight * R M.1 (h ▸ M.2.field)
      change t rfl = dite (M.1 = M.1) t (fun _ => 0)
      exact (dite_eq_left (t := t) (e := fun _ => (0 : ℂ)) (Eq.refl M.1)).symm
    · intro d _ hd
      exact dite_eq_right (Ne.symm hd)

/-- A word test that is multilinear in each degree respects the
degreewise responses. The same finite degree set can be used for both
polynomials. -/
theorem TreeWords.read_eq_of_responseEq {P Q : TreeWords} (h : P.ResponseEq Q)
    (f : WordShape → ℂ)
    (hf : ∀ d, ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ,
      ∀ F, f ⟨d, F⟩ = R F) :
    P.read f = Q.read f := by
  classical
  choose R hR using hf
  have he : f = fun u => R u.1 u.2 := by
    funext u
    obtain ⟨d, F⟩ := u
    exact hR d F
  let S := ((P ++ Q).map Sigma.fst).toFinset
  have hp (M : WeightedWord) (hm : M ∈ P) : M.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_left Q hm, rfl⟩)
  have hq (M : WeightedWord) (hm : M ∈ Q) : M.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_right P hm, rfl⟩)
  rw [he, read_eq_sum_response P S hp, read_eq_sum_response Q S hq]
  exact Finset.sum_congr rfl fun d _ => h d (R d)

private noncomputable def wordTupleRead {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → TreeWords) (f : (I → WordShape) → ℂ) : ℂ :=
  ∑ u : ∀ i, Fin (P i).length, (∏ i, ((P i).get (u i)).2.weight) *
    f (fun i => wordShape ((P i).get (u i)))

private noncomputable def wordTupleReadRest {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → WordShape) → ℂ) (i : I) (R : {k : I // k ≠ i} → TreeWords) (A : TreeWords) : ℂ :=
  ∑ v : ∀ k, Fin (R k).length, (∏ k, ((R k).get (v k)).2.weight) *
    A.read (fun u => f (fun k => if hk : k = i then u else wordShape ((R ⟨k, hk⟩).get (v ⟨k, hk⟩))))

private theorem wordTupleRead_update {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → WordShape) → ℂ) (P : I → TreeWords) (i : I) :
    wordTupleRead P f = wordTupleReadRest f i (fun k => P k) (P i) := by
  classical
  let e := (Equiv.prodComm _ _).trans (Equiv.piSplitAt i (fun k => Fin (P k).length)).symm
  unfold wordTupleRead wordTupleReadRest
  rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  rw [TreeWords.read_eq_sum_get, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  let W (k : I) := (P k).get (e (v, u) k)
  have hi : W i = (P i).get u := by simp [W, e, Equiv.piSplitAt]
  have hj (k : {k : I // k ≠ i}) : W k = (P k).get (v k) := by
    simp [W, e, Equiv.piSplitAt, k.property]
  have hF : (fun k => wordShape (W k)) =
      fun k => if hk : k = i then wordShape ((P i).get u)
        else wordShape ((P k).get (v ⟨k, hk⟩)) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp [hi]
    · rw [dite_eq_right hk, hj ⟨k, hk⟩]
  change (∏ k, (W k).2.weight) * f (fun k => wordShape (W k)) = _
  rw [hF]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hp : (∏ k ∈ Finset.univ.erase i, (W k).2.weight) =
      ∏ k : {k : I // k ≠ i}, ((P k).get (v k)).2.weight := by
    rw [Finset.prod_subtype (p := fun k => k ≠ i) (Finset.univ.erase i)
      (fun k => by simp) (fun k => (W k).2.weight)]
    exact Finset.prod_congr rfl fun k _ => congrArg (fun M : WeightedWord => M.2.weight) (hj k)
  rw [hi, hp]
  ring

private theorem wordTupleRead_congr {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → WordShape) → ℂ)
    (hf : ∀ (i : I) (U : I → WordShape) (d : ℕ),
      ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ,
        ∀ F, f (Function.update U i ⟨d, F⟩) = R F)
    (P Q : I → TreeWords) (h : ∀ i, (P i).ResponseEq (Q i)) :
    wordTupleRead P f = wordTupleRead Q f := by
  classical
  have step (V : I → TreeWords) (i : I) (A : TreeWords) (hA : (V i).ResponseEq A) :
      wordTupleRead V f = wordTupleRead (Function.update V i A) f := by
    rw [wordTupleRead_update f V i, wordTupleRead_update f (Function.update V i A) i]
    have hother : (fun k : {k : I // k ≠ i} => Function.update V i A k) = fun k : {k : I // k ≠ i} => V k.1 :=
      funext fun k => Function.update_of_ne k.property _ _
    rw [hother, Function.update_self]
    unfold wordTupleReadRest
    apply Finset.sum_congr rfl
    intro v _
    apply congrArg (_ * ·)
    apply TreeWords.read_eq_of_responseEq hA
    intro d
    let U (k : I) : WordShape :=
      if hk : k = i then ⟨0, fun _ => 0⟩ else wordShape ((V k).get (v ⟨k, hk⟩))
    obtain ⟨R, hR⟩ := hf i U d
    refine ⟨R, fun F => ?_⟩
    rw [← hR]
    apply congrArg f
    funext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [U, hk]
  let V (S : Finset I) (i : I) := if i ∈ S then Q i else P i
  have hV (S : Finset I) : wordTupleRead P f = wordTupleRead (V S) f := by
    induction S using Finset.induction_on with
    | empty => simp [V]
    | @insert i S hi ih =>
      rw [ih]
      have he : V (insert i S) = Function.update (V S) i (Q i) := by
        funext k
        by_cases hk : k = i
        · subst k
          simp [V]
        · simp [V, hk]
      rw [he]
      apply step
      simpa [V, hi] using h i
  simpa [V] using hV Finset.univ

private noncomputable def fastResponseMap {s d : ℕ} (j : ℕ) (z : ℝ)
    (degree : Fin (s + 1) → ℕ)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ := by
  classical
  exact ((s + 1).factorial : ℂ)⁻¹ •
    ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * (d + 1)) ↪ PlaneSlot degree =>
      StrictMono fun i => (planeSlots degree).idxOf (e i)),
        printedContractSelection (dressedLine j z) e R

private theorem contractFastWords_response_map {s d : ℕ} (j : ℕ) (z : ℝ)
    (M : Fin (s + 1) → WeightedWord)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (contractFastWords j z M).response d R =
      (∏ i, (M i).2.weight) *
        fastResponseMap j z (fun i => (M i).1) R (fun b => (M b.1).2.field b.2) := by
  rw [printedContractFastWords_response]
  simp only [fastResponseMap, smul_apply, _root_.sum_apply, smul_eq_mul]
  ring

private theorem contractFastChildren_response_map {s d : ℕ} (j : ℕ) (z : ℝ)
    (P : Fin (s + 1) → TreeWords)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (contractFastChildren j z P).response d R =
      wordTupleRead P (fun U => fastResponseMap j z (fun i => (U i).1) R
        (fun b => (U b.1).2 b.2)) := by
  classical
  change TreeWords.sumWords (contractFastChildren j z P)
    (fun M => if h : M.1 = d then M.2.weight * R (h ▸ M.2.field) else 0) = _
  rw [contractFastChildren, TreeWords.sumWords_flatMap, Finset.sum_map_toList]
  unfold wordTupleRead
  exact Finset.sum_congr rfl fun u _ => contractFastWords_response_map j z _ R

/-- One may replace every finite child polynomial by another with the
same degreewise responses inside the actual signed connected contraction. -/
theorem printedContractChildren_response_congr {s : ℕ} (j : ℕ) (z : ℝ)
    {P Q : Fin (s + 1) → TreeWords} (h : ∀ i, (P i).ResponseEq (Q i)) :
    (contractChildren j z P).ResponseEq (contractChildren j z Q) := by
  classical
  intro d R
  simp only [contractChildren]
  change (TreeWords.response ((if s = 0 then P 0 else []) ++ _) d R) =
    (TreeWords.response ((if s = 0 then Q 0 else []) ++ _) d R)
  rw [treeWords_response_append, treeWords_response_append,
    contractFastChildren_response_map, contractFastChildren_response_map]
  congr 1
  · split_ifs
    · exact h 0 d R
    · rfl
  apply wordTupleRead_congr _ _ P Q h
  intro i U m
  let degree (k : Fin (s + 1)) := if k = i then m else (U k).1
  let e : {b : PlaneSlot degree // b.1 = i} ≃ Fin (2 * (m + 1)) :=
    (childSlotEquiv degree i).trans (finCongr (congrArg (fun n => 2 * (n + 1))
      (ite_eq_left rfl : degree i = m)))
  let L := fastResponseMap j z degree R
  let G (b : {b : PlaneSlot degree // b.1 ≠ i}) :=
    (U b.val.1).2 (Fin.cast (congrArg (fun n => 2 * (n + 1))
      (ite_eq_right b.property : degree b.val.1 = (U b.val.1).1)) b.val.2)
  refine ⟨(L.domDomRestrict (fun b => b.1 = i) G).domDomCongr e, ?_⟩
  intro W
  let X (b : PlaneSlot degree) := if h : b.1 = i then W (e ⟨b, h⟩) else G ⟨b, h⟩
  have hX : Function.update U i (⟨m, W⟩ : WordShape) =
      fun k => ⟨degree k, fun b => X ⟨k, b⟩⟩ := by
    funext k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      refine Sigma.ext (ite_eq_left rfl).symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1))
        (ite_eq_left rfl : degree i = m).symm)).mpr
      intro a
      simp only [X, dite_true]
      apply congrArg W
      apply Fin.ext
      rfl
    · rw [Function.update_of_ne hk]
      refine Sigma.ext (ite_eq_right hk).symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1))
        (ite_eq_right hk : degree k = (U k).1).symm)).mpr
      intro a
      simp only [X, dite_eq_right hk, G]
      apply congrArg (U k).2
      apply Fin.ext
      rfl
  rw [hX]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
