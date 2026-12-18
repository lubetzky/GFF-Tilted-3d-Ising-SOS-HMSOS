-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchGroupedConserving
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchFiniteFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentPoint
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import Mathlib.Tactic

/-! # The complete signed branch on one conserving fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def branchSymbolResponse {s d J : ℕ} (z : ℝ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (W : Fin (s + 2) → WordShape) : ℂ :=
  secondParentMultilinear (dressedLine J z) c k
    (fun b : PlaneSlot (fun i => (W i).1) => (W b.1).2 b.2)

private theorem branchSymbolResponse_fixed_degree {s d J : ℕ}
    (z : ℝ) (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (r : Fin (s + 2)) (O : {i : Fin (s + 2) // i ≠ r} → WordShape) (m : ℕ) :
    let degree (i : Fin (s + 2)) := if h : i = r then m else (O ⟨i, h⟩).1
    let hr : degree r = m := dite_eq_left rfl
    let V (b : {b : PlaneSlot degree // b.1 ≠ r}) : PlaneField :=
      (O ⟨b.val.1, b.property⟩).2
        (Fin.cast (congrArg (fun i => 2 * (i + 1)) (dite_eq_right b.property)) b.val.2)
    let R := secondParentChildResponse (dressedLine J z) c k r
      (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0)
    ∀ W : Fin (2 * (m + 1)) → PlaneField,
      branchSymbolResponse (J := J) z c k
        (fun i => if h : i = r then ⟨m, W⟩ else O ⟨i, h⟩) =
      R (W ∘ finCongr (congrArg (fun i => 2 * (i + 1)) hr)) := by
  classical
  intro degree hr V R W
  let E : Fin (2 * (degree r + 1)) ≃ Fin (2 * (m + 1)) :=
    finCongr (congrArg (fun i => 2 * (i + 1)) hr)
  let F (b : PlaneSlot degree) := if h : b.1 = r then (W ∘ E) (h ▸ b.2)
    else V ⟨b, h⟩
  have he : (fun i => if h : i = r then (⟨m, W⟩ : WordShape) else O ⟨i, h⟩) =
      fun i => ⟨degree i, fun b => F ⟨i, b⟩⟩ := by
    funext i
    by_cases hi : i = r
    · subst i
      rw [dite_eq_left rfl]
      refine Sigma.ext hr.symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1)) hr.symm)).mpr
      intro j
      simp only [F, dite_true, Function.comp_apply, E, finCongr_apply]
      exact congrArg W (Fin.ext rfl)
    · rw [dite_eq_right hi]
      have hdegree : degree i = (O ⟨i, hi⟩).1 := dite_eq_right hi
      refine Sigma.ext hdegree.symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1)) hdegree.symm)).mpr
      intro j
      simp only [F, dite_eq_right hi, V]
      exact congrArg (O ⟨i, hi⟩).2 (Fin.ext rfl)
  rw [he]
  simp only [branchSymbolResponse, R, secondParentChildResponse_apply, F]
  apply congrArg (secondParentMultilinear (dressedLine J z) c k)
  funext b
  by_cases h : b.1 = r <;> simp [h, E]

/-- Fix the sibling placements, keeping all their grouped fields, and sum
the receiving translation and internal placements of the selected child.
The complete signed contraction has one common value for both children. -/
theorem printedBranchConservingFibre_hasSum_of_childSymbols {s d j : ℕ}
    (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (r : Fin (s + 2))
    (O : {i : Fin (s + 2) // i ≠ r} → TreeWords) (S : Finset ℕ)
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum)
    (hk : ∀ i, k i ∈ allowedModes (j + 2))
    {I : Type} [Countable I] {w : I → ℝ} {P Q : Position → I → TreeWords} {N : ℕ}
    (hP : PlacedWordControl w P N) (hQ : PlacedWordControl w Q N)
    (hw : Summable fun i => (w i ^ 4)⁻¹) (Echart : TiltedIsing.Impl.RG.InfraredShellData)
    (hEq : ∀ (d : ℕ) (c : Fin (2 * (d + 1)) → Fin 4) (p : FreeMomenta (2 * d + 1)),
      let k := torusConservingMomenta c p
      (∀ i, k i ∈ allowedModes (j + 1)) →
      (∑' i, (P 0 i).symbol d c k) = ∑' i, (Q 0 i).symbol d c k)
    (hCap : ∀ i M, M ∈ P 0 i ∨ M ∈ Q 0 i → M.1 ∈ S) :
    let F (W : TreeWords) (x : Position) (i : Fin (s + 2)) :=
      if h : i = r then (W.map (translatePrintedWord x)).flatMap (prepareWord z) else O ⟨i, h⟩
    let f (H : Position → I → TreeWords) (v : I × Position) :=
      (contractChildren (j + 1) z (F (H 0 v.1) v.2)).symbol d c k
    Summable (f P) → Summable (f Q) →
    ∃ b : ℂ, HasSum (f P) b ∧ HasSum (f Q) b := by
  classical
  intro F f hFP hFQ
  let L := ∀ i, Fin (O i).length
  let a (l : L) := ∏ i, ((O i).get (l i)).2.weight
  let B : ℂ := ((s + 2).factorial : ℂ)⁻¹
  let shape (l : L) (i : {i : Fin (s + 2) // i ≠ r}) := wordShape ((O i).get (l i))
  let degree (l : L) (m : ℕ) (i : Fin (s + 2)) :=
    if h : i = r then m else (shape l ⟨i, h⟩).1
  let hr (l : L) (m : ℕ) : degree l m r = m := dite_eq_left rfl
  let V (l : L) (m : ℕ) (b : {b : PlaneSlot (degree l m) // b.1 ≠ r}) : PlaneField :=
    (shape l ⟨b.val.1, b.property⟩).2
      (Fin.cast (congrArg (fun i => 2 * (i + 1)) (dite_eq_right b.property)) b.val.2)
  let R (l : L) (m : ℕ) :=
    secondParentChildResponse (dressedLine (j + 1) z) c k r
      (fun b => if h : b.1 ≠ r then V l m ⟨b, h⟩ else 0)
  let U (W : TreeWords) (x : Position) : TreeWords := (W.map (translatePrintedWord x)).flatMap (prepareWord z)
  let T (l : L) (m : ℕ) (W : TreeWords) (x : Position) :=
    (U W x).response (degree l m r) (R l m)
  have hT (l : L) (m : ℕ) := printedBranchGroupedConserving_hasSum
    z hz r (V l m) c k hk hP hQ hw Echart hEq
  choose b hLeft hRight using fun (l : L) (m : ℕ) => (hT l m).2
  have hCap' (W : TreeWords) (hW : ∀ M ∈ W, M.1 ∈ S) (x : Position) :
      ∀ M ∈ U W x, M.1 ∈ S := by
    intro M hM
    obtain ⟨H, hH, hMH⟩ := List.mem_flatMap.mp hM
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hH
    rw [prepareWord_mem_degree hMH]
    exact hW K hK
  let g := branchSymbolResponse (s := s) (d := d) (J := j + 1) z c k
  have heval (W : TreeWords) (hW : ∀ M ∈ W, M.1 ∈ S) (x : Position) :
      (contractChildren (j + 1) z (F W x)).symbol d c k =
        B * ∑ l : L, a l * ∑ m ∈ S, T l m W x := by
    have hs : (contractChildren (j + 1) z (F W x)).symbol d c k = B * wordTupleRead (F W x) g := by
      rw [show contractChildren (j + 1) z (F W x) =
        contractFastChildren (j + 1) z (F W x) from rfl, contractFastChildren_symbol_ordered]
      simp only [wordTupleRead, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by
        simp only [g, branchSymbolResponse, secondParentMultilinear_apply, B, wordShape]
        rw [Finset.mul_sum]
        simp only [mul_assoc]
        rw [← Finset.mul_sum]
    rw [hs, wordTupleRead_update g (F W x) r]
    have hRest : (fun i : {i : Fin (s + 2) // i ≠ r} => F W x i.val) = O :=
      funext fun i => dite_eq_right i.property
    rw [hRest, show F W x r = U W x from dite_eq_left rfl]
    unfold wordTupleReadRest
    apply congrArg (B * ·)
    apply Finset.sum_congr rfl
    intro l _
    apply congrArg (a l * ·)
    have hl : (fun u => g (fun i => if h : i = r then u else shape l ⟨i, h⟩)) =
        fun u : WordShape =>
          ((R l u.1).domDomCongr (finCongr (congrArg (fun i => 2 * (i + 1)) (hr l u.1)))) u.2 := by
      funext u
      obtain ⟨m, W⟩ := u
      exact branchSymbolResponse_fixed_degree z c k r (shape l) m W
    change (U W x).read (fun u => g (fun i => if h : i = r then u else shape l ⟨i, h⟩)) =
      ∑ m ∈ S, T l m W x
    let R' (m : ℕ) := (R l m).domDomCongr (finCongr (congrArg (fun i => 2 * (i + 1)) (hr l m)))
    rw [hl]
    change (U W x).read (fun u => R' u.1 u.2) = _
    rw [read_eq_sum_response _ _ (hCap' W hW x) R']
    exact Finset.sum_congr rfl fun m _ => (branchResponse_domDomCongr (hr l m) _ _).symm
  let M (H : Position → I → TreeWords) (i : I) :=
    B * ∑ l : L, a l * ∑ m ∈ S, ∑' x, T l m (H 0 i) x
  have hfibre (H : Position → I → TreeWords) (hH : ∀ i M, M ∈ H 0 i → M.1 ∈ S) (i : I) :
      HasSum (fun x => f H (i, x)) (M H i) :=
    ((hasSum_sum (s := Finset.univ) fun l _ =>
      (hasSum_sum (s := S) fun m _ => ((hT l m).1 (H 0 i)).hasSum).mul_left (a l)).mul_left B).congr_fun
      (fun x => heval (H 0 i) (hH i) x)
  have hsum (H : Position → I → TreeWords)
      (h : ∀ l m, HasSum (fun i => ∑' x, T l m (H 0 i) x) (b l m)) :
      HasSum (M H) (B * ∑ l : L, a l * ∑ m ∈ S, b l m) :=
    (hasSum_sum (s := Finset.univ) fun l _ =>
      (hasSum_sum (s := S) fun m _ => h l m).mul_left (a l)).mul_left B
  have hconvert (H : Position → I → TreeWords)
      (hH : ∀ i M, M ∈ H 0 i → M.1 ∈ S) (hs : Summable (f H))
      (hb : HasSum (M H) (B * ∑ l : L, a l * ∑ m ∈ S, b l m)) :
      HasSum (f H) (B * ∑ l : L, a l * ∑ m ∈ S, b l m) := by
    have ht := hs.hasSum.prod_fiberwise (hfibre H hH)
    exact (ht.unique hb) ▸ hs.hasSum
  exact ⟨_, hconvert P (fun i M h => hCap i M (.inl h)) hFP (hsum P hLeft),
    hconvert Q (fun i M h => hCap i M (.inr h)) hFQ (hsum Q hRight)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
