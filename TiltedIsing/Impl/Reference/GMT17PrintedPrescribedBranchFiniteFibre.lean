-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedBranchResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedIntegratedParentTest
import all TiltedIsing.Impl.Reference.GMT17PrintedPrescribedInheritedTopReflection
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparedChildTranslation
import all TiltedIsing.Impl.Reference.GMT17PrintedTopCarrySum
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentRegrouping
import Mathlib.Tactic

/-! # The signed parent on a translated finite child polynomial -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private noncomputable def branchTupleResponse {J s d : ℕ}
    (z : ℝ) (q : Probe (J + 1) (2 * (d + 1))) (W : Fin (s + 1) → WordShape) : ℂ :=
  torusPairing q (fun k => secondParentMultilinear (dressedLine J z) q.color k
    (fun b : PlaneSlot (fun i => (W i).1) => (W b.1).2 b.2))

private theorem branchTupleResponse_eq_ordered {J s d : ℕ}
    (z : ℝ) (q : Probe (J + 1) (2 * (d + 1))) (P : Fin (s + 1) → TreeWords) :
    torusPairing q ((contractFastChildren J z P).symbol d q.color) =
      ((s + 1).factorial : ℂ)⁻¹ * wordTupleRead P (branchTupleResponse z q) := by
  classical
  let I := ∀ i, Fin (P i).length
  let M (t : I) (i) := (P i).get (t i)
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let w (t : I) := ∏ i, (M t i).2.weight
  let F (t : I) (k : Fin (2 * (d + 1)) → Momentum) :=
    secondParentMultilinear (dressedLine J z) q.color k
      (fun b : PlaneSlot (fun i => (M t i).1) => (M t b.1).2.field b.2)
  have hF (t : I) : Continuous (F t) := by
    simp only [F, secondParentMultilinear_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _
  have hsymbol : (contractFastChildren J z P).symbol d q.color =
      fun k => B * ∑ t : I, w t * F t k := by
    funext k
    calc
      _ = ∑ t : I, (B * w t) * F t k := by
        simpa only [F, secondParentMultilinear_apply, B, w, M] using
          contractFastChildren_symbol_ordered J z P d q.color k
      _ = ∑ t : I, B * (w t * F t k) := Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
      _ = _ := (Finset.mul_sum Finset.univ (fun t : I => w t * F t k) B).symm
  change _ = B * ∑ t : I, w t * torusPairing q (F t)
  calc
    _ = torusPairing q (fun k => B * ∑ t : I, w t * F t k) := congrArg (torusPairing q) hsymbol
    _ = B * torusPairing q (fun k => ∑ t : I, w t * F t k) :=
      positiveParent_torusPairing_const_mul q B _
    _ = B * ∑ t : I, torusPairing q (fun k => w t * F t k) :=
      congrArg (B * ·) (branchPairing_sum q _ (fun t => continuous_const.mul (hF t)))
    _ = _ := congrArg (B * ·) (Finset.sum_congr rfl (fun _ _ => positiveParent_torusPairing_const_mul q _ _))

private theorem branchResponse_domDomCongr {k m : ℕ} (h : k = m) (P : TreeWords)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (k + 1)) => PlaneField) ℂ) :
    P.response k R =
      P.response m (R.domDomCongr (finCongr (congrArg (fun n => 2 * (n + 1)) h))) := by
  subst m
  rfl

private theorem branchTupleResponse_read_child {J s d : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (s + 2))
    (O : {i : Fin (s + 2) // i ≠ r} → WordShape) (m : ℕ) :
    let f (U : WordShape) := branchTupleResponse z q (fun i => if h : i = r then U else O ⟨i, h⟩)
    ∃ A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ,
      ∃ R : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ,
        (∀ W, f ⟨m, W⟩ = R W) ∧
        ∀ P : TreeWords,
          HasSum (fun x : Position =>
            TreeWords.response ((P.map (translatePrintedWord x)).flatMap (prepareWord z)) m R)
            (rescaleEven z m * P.response m A.toMultilinearMap) := by
  classical
  intro f
  let degree (i : Fin (s + 2)) := if h : i = r then m else (O ⟨i, h⟩).1
  have hr : degree r = m := dite_eq_left rfl
  let E : Fin (2 * (degree r + 1)) ≃ Fin (2 * (m + 1)) :=
    finCongr (congrArg (fun i => 2 * (i + 1)) hr)
  let V (b : {b : PlaneSlot degree // b.1 ≠ r}) : PlaneField :=
    (O ⟨b.val.1, b.property⟩).2
      (Fin.cast (congrArg (fun i => 2 * (i + 1)) (dite_eq_right b.property)) b.val.2)
  let Rt k := secondParentChildResponse (dressedLine J z) q.color k r
    (fun b => if h : b.1 ≠ r then V ⟨b, h⟩ else 0)
  obtain ⟨A, hA⟩ := printedPreparedBranch_groupedFields_hasSum hJ z hz hD hZ r V q
  let R (k : Fin (2 * (d + 1)) → Momentum) := (Rt k).domDomCongr E
  let PResponse : MultilinearMap ℂ (fun _ : Fin (2 * (m + 1)) => PlaneField) ℂ :=
    secondChildTranslationMultilinear m (fun u => torusPairing q (fun k => R k (fun i => planeFieldAt (u i)))) 0
  have hR (W : Fin (2 * (m + 1)) → PlaneField) :
      PResponse W = torusPairing q (fun k => R k W) := by
    have hpoint (u : Fin (2 * (m + 1)) → Leg) :
        PResponse (fun i => planeFieldAt (u i)) = torusPairing q (fun k => R k (fun i => planeFieldAt (u i))) := by
      change secondChildTranslationMultilinear m _ 0 (fun i => planeFieldAt (u i)) = _
      rw [secondChildTranslationMultilinear_at]
      have hphase (c : Fin 4) : fermiPhase c 0 = 1 := by simp [fermiPhase, positionCharacter]
      simp [translatedChildTerm, translateResolvedWord, hphase]
    rw [fieldMultilinear_eq_sum_at]
    simp_rw [hpoint]
    let S := Fintype.piFinset (fun i => (W i).support)
    let g (u : S) (k : Fin (2 * (d + 1)) → Momentum) :=
      (∏ i, W i (u.val i)) * R k (fun i => planeFieldAt (u.val i))
    have hcont (u : S) : Continuous (g u) := by
      apply continuous_const.mul
      simp only [R, Rt, MultilinearMap.domDomCongr_apply, secondParentChildResponse_apply,
        secondParentMultilinear_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _
    have heq : (fun k => ∑ u : S, g u k) = fun k => R k W := by
      funext k
      rw [fieldMultilinear_eq_sum_at (R k) W]
      exact Finset.sum_coe_sort S (fun u => (∏ i, W i (u i)) * R k (fun i => planeFieldAt (u i)))
    calc
      _ = ∑ u : S, torusPairing q (g u) := by
        refine Eq.trans ?_ (Finset.sum_coe_sort S (fun u =>
          torusPairing q (fun k => (∏ i, W i (u i)) * R k (fun i => planeFieldAt (u i))))).symm
        exact Finset.sum_congr rfl fun _ _ => (positiveParent_torusPairing_const_mul q _ _).symm
      _ = _ := (branchPairing_sum q g hcont).symm.trans (congrArg (torusPairing q) heq)
  have hf (W : Fin (2 * (m + 1)) → PlaneField) : f ⟨m, W⟩ = PResponse W := by
    rw [hR]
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
    change branchTupleResponse z q _ = _
    rw [he]
    apply congrArg (torusPairing q)
    funext k
    simp only [R, Rt, MultilinearMap.domDomCongr_apply,
      secondParentChildResponse_apply]
    apply congrArg (secondParentMultilinear (dressedLine J z) q.color k)
    funext b
    by_cases h : b.1 = r <;> simp [F, h]
  refine ⟨A.domDomCongr E, PResponse, hf, fun P => ?_⟩
  have hp (U : TreeWords) (k : Fin (2 * (d + 1)) → Momentum) :
      U.response (degree r) (Rt k) = U.response m (R k) :=
    branchResponse_domDomCongr hr U (Rt k)
  have hAeval : P.response (degree r) A =
      P.response m (A.domDomCongr E).toMultilinearMap :=
    branchResponse_domDomCongr hr P A.toMultilinearMap
  have hs : rescaleEven z (degree r) * P.response (degree r) A =
      rescaleEven z m * P.response m (A.domDomCongr E).toMultilinearMap :=
    congrArg₂ (· * ·) (congrArg (rescaleEven z) hr) hAeval
  rw [← hs]
  refine (hA P).congr_fun fun x => ?_
  let U : TreeWords := (P.map (translatePrintedWord x)).flatMap (prepareWord z)
  symm
  change torusPairing q (fun k => U.response (degree r) (Rt k)) = U.response m PResponse
  simp only [hp]
  have hc (W) : Continuous (fun k => R k W) := by
    simp only [R, Rt, MultilinearMap.domDomCongr_apply, secondParentChildResponse_apply,
      secondParentMultilinear_apply]
    exact continuous_finsetSum _ fun _ _ => continuous_parentOrderedSymbol _ _ _ _
  have hU (L : TreeWords) : Continuous (fun k => L.response m (R k)) := by
    unfold TreeWords.response
    induction L with
    | nil => exact continuous_const
    | cons N L hL =>
      obtain ⟨l, N⟩ := N
      simp only [List.map_cons, List.sum_cons]
      apply Continuous.add _ hL
      by_cases hl : l = m
      · subst l
        simp only [dite_true]
        exact continuous_const.mul (hc _)
      · simp only [dite_eq_right hl]
        exact continuous_const
  unfold TreeWords.response
  induction U with
  | nil => simp [torusPairing]
  | cons M U ih =>
    obtain ⟨k, M⟩ := M
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    by_cases hk : k = m
    · subst k
      simp only [dite_true]
      rw [hR, ← ih]
      exact (torusPairing_add_of_continuous q (continuous_const.mul (hc _)) (hU U)).trans
        (congrArg₂ (· + ·) (positiveParent_torusPairing_const_mul q _ _) rfl)
    · simpa only [dite_eq_right hk, zero_add] using ih

/-- Reflection can be substituted in a complete finite parent fibre
once the two original child polynomials agree on alternating tests.
The translated child is summed before that equality is used, including
when the child originally occupied the first slot. -/
theorem printedPreparedBranch_translation_hasSum_of_alternating {J s d : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (s + 2))
    (O : {i : Fin (s + 2) // i ≠ r} → TreeWords)
    (P Q : TreeWords)
    (hPQ : ∀ (m : ℕ) (A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      P.response m A = Q.response m A) :
    let F (W : TreeWords) (x : Position) (i : Fin (s + 2)) :=
      if h : i = r then (W.map (translatePrintedWord x)).flatMap (prepareWord z) else O ⟨i, h⟩
    ∃ c : ℂ,
      HasSum (fun x => torusPairing q ((contractChildren J z (F P x)).symbol d q.color)) c ∧
      HasSum (fun x => torusPairing q ((contractChildren J z (F Q x)).symbol d q.color)) c := by
  classical
  intro F
  let S := ((P ++ Q).map Sigma.fst).toFinset
  have hS (W : TreeWords) (hW : ∀ M ∈ W, M.1 ∈ S) (x : Position) :
      ∀ M ∈ (W.map (translatePrintedWord x)).flatMap (prepareWord z), M.1 ∈ S := by
    intro M hM
    obtain ⟨L, hL, hML⟩ := List.mem_flatMap.mp hM
    obtain ⟨K, hK, rfl⟩ := List.mem_map.mp hL
    rw [prepareWord_mem_degree hML]
    exact hW K hK
  have hP (M : WeightedWord) (hM : M ∈ P) : M.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_left _ hM, rfl⟩)
  have hQ (M : WeightedWord) (hM : M ∈ Q) : M.1 ∈ S :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨M, List.mem_append_right _ hM, rfl⟩)
  let I := ∀ i, Fin (O i).length
  let shape (l : I) (i : {i : Fin (s + 2) // i ≠ r}) := wordShape ((O i).get (l i))
  let w (l : I) := ∏ i, ((O i).get (l i)).2.weight
  let B : ℂ := ((s + 2).factorial : ℂ)⁻¹
  choose A R hR hs using fun (l : I) m =>
    branchTupleResponse_read_child hJ z hz hD hZ q r (shape l) m
  let V (W : TreeWords) (l : I) := ∑ m ∈ S, rescaleEven z m * W.response m (A l m).toMultilinearMap
  have hV (l : I) : V P l = V Q l :=
    Finset.sum_congr rfl fun m _ => congrArg (rescaleEven z m * ·) (hPQ m (A l m))
  have hsum (W : TreeWords) (hW : ∀ M ∈ W, M.1 ∈ S) :
      HasSum (fun x => torusPairing q ((contractChildren J z (F W x)).symbol d q.color))
        (B * ∑ l : I, w l * V W l) := by
    let U (x : Position) : TreeWords := (W.map (translatePrintedWord x)).flatMap (prepareWord z)
    let f := branchTupleResponse (s := s + 1) z q
    have hd (x : Position) (l : I) :
        (U x).read (fun u => f (fun i => if h : i = r then u else shape l ⟨i, h⟩)) =
          ∑ m ∈ S, (U x).response m (R l m) := by
      have he : (fun u => f (fun i => if h : i = r then u else shape l ⟨i, h⟩)) =
          fun u : WordShape => R l u.1 u.2 := by
        funext u
        obtain ⟨m, W⟩ := u
        exact hR l m W
      rw [he, read_eq_sum_response _ _ (hS W hW x)]
    have H (l : I) : HasSum (fun x : Position => w l * ∑ m ∈ S, (U x).response m (R l m))
        (w l * V W l) :=
      (hasSum_sum (s := S) (fun m _ => hs l m W)).mul_left (w l)
    refine ((hasSum_sum (s := Finset.univ) (fun l _ => H l)).mul_left B).congr_fun fun x => ?_
    rw [show contractChildren J z (F W x) = contractFastChildren J z (F W x) from rfl,
      branchTupleResponse_eq_ordered, wordTupleRead_update f (F W x) r]
    have he : (fun i : {i : Fin (s + 2) // i ≠ r} => F W x i.val) = O := by
      funext i
      exact dite_eq_right i.property
    rw [he, show F W x r = U x from dite_eq_left rfl]
    unfold wordTupleReadRest
    exact congrArg (B * ·) (Finset.sum_congr rfl (fun l _ => congrArg (w l * ·) (hd x l)))
  have he : (∑ l : I, w l * V P l) = ∑ l : I, w l * V Q l :=
    Finset.sum_congr rfl fun l _ => congrArg (w l * ·) (hV l)
  exact ⟨_, hsum P hP, (congrArg (B * ·) he).symm ▸ hsum Q hQ⟩

/-- At a positive receiving branch, a reflected inherited child may
be replaced inside its full translation fibre by the child at a
reflected internal placement, provided those original polynomials have
the same alternating responses at the compensated anchor. The other
children retain their actual prepared polynomials. -/
theorem printedPreparedBranch_horizontal_fibre_hasSum_of_alternating {J s d j : ℕ}
    (hJ : 1 ≤ J) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (hD : dressingDefined J z) (hZ : 1 + z ≠ 0)
    (q : Probe (J + 1) (2 * (d + 1))) (r : Fin (s + 2))
    (O : {i : Fin (s + 2) // i ≠ r} → TreeWords)
    (a : ℝ) (past : ShellHistory j) (τ : ShellTree j) (p p' : τ.Positions j) (δ : Position)
    (hchild : ∀ (m : ℕ) (A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      TreeWords.response ((τ.words a j past 0 p).map printedHorizontalWord) m A =
        (τ.words a j past δ p').response m A) :
    let input (U : Position → TreeWords) (x : Position) (i : Fin (s + 2)) :=
      if h : i = r then (U x).flatMap (prepareWord z) else O ⟨i, h⟩
    let T (U : Position → TreeWords) (x : Position) :=
      torusPairing q ((contractChildren J z (input U x)).symbol d q.color)
    ∃ c : ℂ,
      HasSum (T (fun x => (τ.words a j past (reflectY x) p).map printedHorizontalWord)) c ∧
      HasSum (T (fun x => τ.words a j past x p')) c := by
  classical
  intro input T
  let P := (τ.words a j past 0 p).map printedHorizontalWord
  let Q := τ.words a j past δ p'
  have hs := printedPreparedBranch_translation_hasSum_of_alternating hJ z hz hD hZ q r O P Q hchild
  obtain ⟨c, hP, hQ⟩ := hs
  have hLift (U V : TreeWords) (he : U.ResponseEq V) (x : Position) :
      torusPairing q
        ((contractChildren J z (fun i => if h : i = r then U.flatMap (prepareWord z) else O ⟨i, h⟩)).symbol
          d q.color) =
        torusPairing q
          ((contractChildren J z (fun i => if h : i = r then V.flatMap (prepareWord z) else O ⟨i, h⟩)).symbol
            d q.color) := by
    have h₀ (i : Fin (s + 2)) : TreeWords.ResponseEq
        (if h : i = r then U.flatMap (prepareWord z) else O ⟨i, h⟩)
        (if h : i = r then V.flatMap (prepareWord z) else O ⟨i, h⟩) := by
      by_cases h : i = r
      · simp only [dite_eq_left h]
        exact printedPreparedPolynomial_response_congr z he
      · simp only [dite_eq_right h]
        exact fun _ _ => rfl
    exact (printedContractChildren_response_congr J z h₀).torusPairing_eq q
  have hP' (x : Position) :
      TreeWords.ResponseEq ((τ.words a j past (reflectY x) p).map printedHorizontalWord)
        (P.map (translatePrintedWord x)) := by
    have ht := printedTreeWords_translateFrom_response a j past τ p 0 (reflectY x)
    rw [zero_add] at ht
    intro m R
    rw [printedHorizontalTreeWords_response, ht]
    have h := printedHorizontalTreeWords_response
      ((τ.words a j past 0 p).map (translatePrintedWord (reflectY x))) m R
    have eqMap : ((τ.words a j past 0 p).map (translatePrintedWord (reflectY x))).map
        printedHorizontalWord = P.map (translatePrintedWord x) := by
      simp only [P, List.map_map]
      congr 1
      funext M
      obtain ⟨n, M⟩ := M
      simp only [Function.comp_apply, printedHorizontalWord, translatePrintedWord]
      have he : (printedHorizontalField ∘ fun i => printedFieldTranslate (reflectY x) (M.field i)) =
          (fun i => printedFieldTranslate x (printedHorizontalField (M.field i))) := by
        funext i
        change printedHorizontalField (printedFieldTranslate (reflectY x) (M.field i)) = _
        rw [horizontalField_translate, show reflectY (reflectY x) = x by simp [reflectY]]
      exact congrArg (fun f => (⟨n, ⟨star M.weight, f⟩⟩ : WeightedWord)) he
    rw [eqMap] at h
    exact h.symm
  let e : Position ≃ Position := Equiv.addLeft δ
  have hQ' (x : Position) :
      (τ.words a j past (e x) p').ResponseEq (Q.map (translatePrintedWord x)) :=
    printedTreeWords_translateFrom_response a j past τ p' δ x
  exact ⟨c, hP.congr_fun (fun x => hLift _ _ (hP' x) x),
    e.hasSum_iff.mp (hQ.congr_fun fun x => hLift _ _ (hQ' x) x)⟩

end TiltedIsing.Impl.Reference.GMT17Printed
