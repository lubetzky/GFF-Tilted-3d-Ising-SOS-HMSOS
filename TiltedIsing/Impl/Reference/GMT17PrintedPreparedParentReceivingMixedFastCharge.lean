-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshChargeResponse
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedTreeCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingChargeResponse
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondPreparationTranslate
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingAlternatingContraction
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedCharge
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingContractCongr
import Mathlib.Tactic

/-! # Charge cancellation in a fast parent with fresh and inherited children -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem fastResponseMap_alternating_child {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ)
    (i : Fin (s + 1)) (U : Fin (s + 1) → WordShape) (m : ℕ) :
    ∃ A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ, ∀ W,
      let V := Function.update U i (⟨m, W⟩ : WordShape)
      fastResponseMap j z (fun k => (V k).1) R.toMultilinearMap
        (fun b => (V b.1).2 b.2) = A W := by
  classical
  let degree (k : Fin (s + 1)) := if k = i then m else (U k).1
  have hi : degree i = m := ite_eq_left rfl
  let e : Fin (2 * (degree i + 1)) ≃ Fin (2 * (m + 1)) :=
    finCongr (congrArg (fun n => 2 * (n + 1)) hi)
  let F (b : PlaneSlot degree) : PlaneField :=
    if hk : b.1 = i then 0 else
      (U b.1).2 (Fin.cast (congrArg (fun n => 2 * (n + 1)) (ite_eq_right hk)) b.2)
  refine ⟨(printedFastAlternatingChildResponse j z hz R i F).domDomCongr e, fun W => ?_⟩
  simp only [AlternatingMap.domDomCongr_apply, printedFastAlternatingChildResponse_apply]
  let X (b : PlaneSlot degree) := if hk : b.1 = i then (W ∘ e) (hk ▸ b.2) else F b
  have hX : Function.update U i (⟨m, W⟩ : WordShape) =
      fun k => ⟨degree k, fun b => X ⟨k, b⟩⟩ := by
    funext k
    by_cases hk : k = i
    · subst k
      rw [Function.update_self]
      refine Sigma.ext hi.symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1)) hi.symm)).mpr
      intro a
      simp only [X, dite_true, Function.comp_apply]
      apply congrArg W
      apply Fin.ext
      rfl
    · rw [Function.update_of_ne hk]
      refine Sigma.ext (ite_eq_right hk : degree k = (U k).1).symm ?_
      apply (Fin.heq_fun_iff (congrArg (fun n : ℕ => 2 * (n + 1))
        (ite_eq_right hk : degree k = (U k).1).symm)).mpr
      intro a
      simp only [X, dite_eq_right hk, F]
      apply congrArg (U k).2
      apply Fin.ext
      rfl
  rw [hX]

private theorem read_eq_of_alternating_responses {P Q : TreeWords}
    (h : ∀ (d : ℕ) (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ),
      P.response d R = Q.response d R)
    (f : WordShape → ℂ)
    (hf : ∀ d, ∃ R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ, ∀ F, f ⟨d, F⟩ = R F) :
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
  rw [he]
  change P.read (fun u => (R u.1).toMultilinearMap u.2) =
    Q.read (fun u => (R u.1).toMultilinearMap u.2)
  rw [read_eq_sum_response P S hp (fun d => (R d).toMultilinearMap),
    read_eq_sum_response Q S hq (fun d => (R d).toMultilinearMap)]
  exact Finset.sum_congr rfl fun d _ => h d (R d)

private theorem fastResponse_replace_child {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (i : Fin (s + 1)) (Q : TreeWords)
    (hQ : ∀ (m : ℕ) (A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      (P i).response m A = Q.response m A)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z P).response d R =
      (contractFastChildren j z (Function.update P i Q)).response d R := by
  classical
  change (contractFastChildren j z P).response d R.toMultilinearMap =
    (contractFastChildren j z (Function.update P i Q)).response d R.toMultilinearMap
  rw [contractFastChildren_response_map, contractFastChildren_response_map]
  rw [wordTupleRead_update _ P i, wordTupleRead_update _ (Function.update P i Q) i]
  have hother : (fun k : {k : Fin (s + 1) // k ≠ i} => Function.update P i Q k) =
      fun k : {k : Fin (s + 1) // k ≠ i} => P k.1 :=
    funext fun k => Function.update_of_ne k.property _ _
  rw [hother, Function.update_self]
  unfold wordTupleReadRest
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (_ * ·)
  apply read_eq_of_alternating_responses hQ
  intro m
  let U (k : Fin (s + 1)) : WordShape :=
    if hk : k = i then ⟨0, fun _ => 0⟩ else wordShape ((P k).get (v ⟨k, hk⟩))
  obtain ⟨A, hA⟩ := fastResponseMap_alternating_child j z hz R i U m
  refine ⟨A, fun W => ?_⟩
  rw [← hA]
  have he : Function.update U i (⟨m, W⟩ : WordShape) =
      fun k => if hk : k = i then ⟨m, W⟩ else wordShape ((P k).get (v ⟨k, hk⟩)) := by
    funext k
    by_cases hk : k = i
    · subst k
      simp
    · simp [U, hk]
  rw [he]

private theorem fastResponse_replace_children {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P Q : Fin (s + 1) → TreeWords)
    (h : ∀ (i : Fin (s + 1)) (m : ℕ) (A : PlaneField [⋀^Fin (2 * (m + 1))]→ₗ[ℂ] ℂ),
      (P i).response m A = (Q i).response m A)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z P).response d R = (contractFastChildren j z Q).response d R := by
  classical
  let V (S : Finset (Fin (s + 1))) (i : Fin (s + 1)) := if i ∈ S then Q i else P i
  have hV (S : Finset (Fin (s + 1))) :
      (contractFastChildren j z P).response d R = (contractFastChildren j z (V S)).response d R := by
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
      apply fastResponse_replace_child j z hz _ i _ _ R
      simpa [V, hi] using h i
  simpa [V] using hV Finset.univ

/-- The signed fast parent at a fixed placement permits simultaneous
charge resolution of fresh onsite and ordered charge-balanced inherited
children when the retained fields are tested by an alternating response. -/
theorem printedContractFastMixedChildren_eq_balanced {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (hP : ∀ i, (P i).OrderedChargeBalanced ∨ ∃ w x, P i = localWord w x)
    (R : PlaneField [⋀^Fin (2 * (d + 1))]→ₗ[ℂ] ℂ) :
    (contractFastChildren j z P).response d R =
      (contractFastChildren j z (fun i => balancedChildPart (P i))).response d R := by
  apply fastResponse_replace_children j z hz _ _ _ R
  intro i m A
  rcases hP i with h | ⟨w, x, hw⟩
  · exact balancedChildPart_responseEq h m A.toMultilinearMap
  · rw [hw]
    exact printedFreshWord_alternatingResponse_eq_balanced w x m A

/-- An unbalanced retained charge assignment gives zero in the complete
fast sum for a finite mixed parent, after the exterior permutation sum.
The incoming child substitutions use the same signed contraction. -/
theorem printedContractFastMixedChildren_alternatization_eq_zero {s d : ℕ}
    (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (P : Fin (s + 1) → TreeWords)
    (hP : ∀ i, (P i).OrderedChargeBalanced ∨ ∃ w x, P i = localWord w x)
    (a : Fin (2 * (d + 1)) → Fin 4) (ha : ¬ InfraredBalancedLabels a)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    (contractFastChildren j z P).response d
      (MultilinearMap.alternatization
        (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i)))) = 0 := by
  classical
  rw [printedContractFastMixedChildren_eq_balanced j z hz P hP]
  let K := contractFastChildren j z (fun i => balancedChildPart (P i))
  let T (π : Equiv.Perm (Fin (2 * (d + 1)))) :=
    (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i))).domDomCongr π
  have he (π : Equiv.Perm (Fin (2 * (d + 1)))) :
      T π = (R.domDomCongr π).compLinearMap (fun i =>
        printedColorMap (printedChargeRow (a (π.symm i)))) := by
    ext V
    simp only [T, MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply]
    congr 1
    funext i
    simp
  have hsum (L : TreeWords) :
      L.response d (MultilinearMap.alternatization
        (R.compLinearMap fun i => printedColorMap (printedChargeRow (a i)))) =
        ∑ π, π.sign • L.response d (T π) := by
    induction L with
    | nil => simp [TreeWords.response]
    | cons M L ih =>
      obtain ⟨m, M⟩ := M
      simp only [TreeWords.response, List.map_cons, List.sum_cons] at ih ⊢
      simp only [smul_add, Finset.sum_add_distrib]
      rw [ih]
      congr 1
      by_cases hm : m = d
      · subst m
        simp only [dite_true, MultilinearMap.alternatization_apply, Finset.mul_sum, T]
        refine Finset.sum_congr rfl fun π _ => ?_
        simp only [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul]
        ring
      · simp [hm]
  rw [hsum K]
  apply Finset.sum_eq_zero
  intro π _
  rw [he]
  have hb : ¬ InfraredBalancedLabels (a ∘ π.symm) := fun h =>
    ha ((jetBalanced_comp (fun i => (a i, JetMultiIndex.zero)) π.symm).mp h)
  have h := fast_balancedParts_response_eq_zero j z hz P (a ∘ π.symm) hb (R.domDomCongr π)
  change π.sign • K.response d
    ((R.domDomCongr π).compLinearMap (fun i => printedColorMap (printedChargeRow ((a ∘ π.symm) i)))) = 0
  change K.response d _ = 0 at h
  rw [h, smul_zero]

private theorem remainderMultilinear_eq_of_high {d : ℕ} (hd : 2 ≤ d)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    remainderMultilinear d R = R := by
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  change remainderMultilinear d R (fun i => planeFieldAt (u i)) =
    R (fun i => planeFieldAt (u i))
  rw [remainderMultilinear_at]
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 2 := ⟨d - 2, by omega⟩
  change (∑ _ : Fin 1, 1 * R (fun i => planeFieldAt (u i))) = _
  rw [Fin.sum_univ_one, one_mul]

private theorem alternatization_chargeRow_eq_zero_at_commonSite
    (b : Fin 4 → Fin 4) (hb : ¬ InfraredBalancedLabels b)
    (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) (x : Position)
    (c : Fin 4 → Fin 4) :
    MultilinearMap.alternatization
      (R.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))
      (fun i => planeFieldAt (x, c i)) = 0 := by
  classical
  have hn : ¬ Function.Injective b := by
    intro h
    let π := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card _).mpr ⟨h, rfl⟩)
    exact hb ((jetBalanced_comp jetQuarticWord π).mpr jetQuarticWord_balanced)
  obtain ⟨i, l, he, hne⟩ := Function.not_injective_iff.mp hn
  let M : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun k i => chartMajoranaInverseEntry (c k) (b i)
  have hm : M.det = 0 :=
    Matrix.det_zero_of_column_eq hne (fun k => congrArg (chartMajoranaInverseEntry (c k)) he)
  have hfield (a γ : Fin 4) :
      printedColorMap (printedChargeRow a) (planeFieldAt (x, γ)) =
        chartMajoranaInverseEntry γ a • planeFieldAt (x, 0) := by
    rw [printedColorMap_at, Finset.sum_eq_single 0]
    · simp [printedChargeRow]
    · intro u _ hu
      simp [printedChargeRow, hu]
    · simp
  rw [MultilinearMap.alternatization_apply]
  calc
    _ = M.det * R (fun _ => planeFieldAt (x, 0)) := by
      rw [Matrix.det_apply', Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro π _
      simp only [MultilinearMap.domDomCongr_apply, MultilinearMap.compLinearMap_apply,
        hfield, R.map_smul_univ, Units.smul_def,
        ← Int.cast_smul_eq_zsmul ℂ, smul_eq_mul, M, Matrix.of_apply, mul_assoc]
    _ = 0 := by rw [hm, zero_mul]

private theorem remainderMultilinear_eq_of_unbalanced_quartic
    (b : Fin 4 → Fin 4) (hb : ¬ InfraredBalancedLabels b)
    (R : MultilinearMap ℂ (fun _ : Fin 4 => PlaneField) ℂ) :
    let T := MultilinearMap.alternatization
      (R.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))
    remainderMultilinear 1 T.toMultilinearMap = T.toMultilinearMap := by
  intro T
  apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
  intro u
  have hc : T (fun i => planeFieldAt (secondCollapsedWord u i)) = 0 :=
    alternatization_chargeRow_eq_zero_at_commonSite b hb R (u 0).1 (fun i => (u i).2)
  change remainderMultilinear 1 T.toMultilinearMap (fun i => planeFieldAt (u i)) =
    T (fun i => planeFieldAt (u i))
  rw [remainderMultilinear_at]
  change (∑ j : Fin 2, secondRemainderTermWeight 1 u j *
    T (fun i => planeFieldAt (secondRemainderTermWord 1 u j i))) = _
  rw [Fin.sum_univ_two]
  change 1 * T (fun i => planeFieldAt (u i)) +
    (-1) * T (fun i => planeFieldAt (secondCollapsedWord u i)) =
    T (fun i => planeFieldAt (u i))
  rw [hc, mul_zero, add_zero, one_mul]

/-- In every degree of at least four, the actual prepared words at a
mixed branching vertex vanish on an unbalanced charge packet after
exterior alternation. The quartic subtraction also vanishes because
its collapsed fields have a common site and the charge packet repeats
a label. Inherited predecessors can have arbitrary depth and arity
with only inherited children at positive shells. -/
theorem printedPreparedMixedBranch_response_eq_zero_of_pos {j k : ℕ}
    (a : ℝ) (s : ShellHistory (j + 1)) (children : Fin (k + 2) → Unit ⊕ ShellTree j)
    (hchildren : ∀ i, match children i with | .inl _ => True | .inr τ => τ.OnlyInherited j)
    (hzero : (s 0).2 = 0) (hguard : ∀ i, ‖((s i).2 : ℂ)‖ < 1)
    (p : ShellTree.Positions (j + 1) (.inr ⟨k, children⟩)) (x : Position) (z : ℝ)
    (d : ℕ) (hd : 0 < d)
    (b : Fin (2 * (d + 1)) → Fin 4) (hb : ¬ InfraredBalancedLabels b)
    (R : MultilinearMap ℂ (fun _ : Fin (2 * (d + 1)) => PlaneField) ℂ) :
    TreeWords.response
      ((ShellTree.words a (j + 1) s (.inr ⟨k, children⟩) x p).flatMap (prepareWord z)) d
      (MultilinearMap.alternatization
        (R.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))) = 0 := by
  let zin := (s (Fin.last (j + 1))).2
  let w := (s (Fin.last (j + 1))).1
  let P (t : Unit ⊕ ShellTree j) : Type :=
    match t with
    | .inl _ => Unit
    | .inr τ => τ.Positions j
  let W (t : Unit ⊕ ShellTree j) (y : Position) : P t → TreeWords :=
    match t with
    | .inl _ => fun _ => localWord w y
    | .inr τ => fun u => (τ.words a j (s ∘ Fin.castSucc) y u).flatMap (prepareWord zin)
  let T (i : Fin (k + 2)) : TreeWords := Fin.cases (motive := fun _ => TreeWords)
    (W (children 0) x p.1)
    (fun l => W (children l.succ) (x + (p.2 l).1) (p.2 l).2) i
  have hW (t : Unit ⊕ ShellTree j) (y : Position)
      (ht : match t with | .inl _ => True | .inr τ => τ.OnlyInherited j) (u : P t) :
      (W t y u).OrderedChargeBalanced ∨ ∃ w' x', W t y u = localWord w' x' := by
    rcases t with _ | τ
    · exact Or.inr ⟨w, y, rfl⟩
    · exact Or.inl (printedPreparedTree_orderedChargeBalanced_of_onlyInherited
        a j (s ∘ Fin.castSucc) τ ht hzero (fun i => hguard i.castSucc) u y zin)
  have hT (i : Fin (k + 2)) : (T i).OrderedChargeBalanced ∨ ∃ w' x', T i = localWord w' x' := by
    refine Fin.cases ?_ (fun l => ?_) i
    · exact hW (children 0) x (hchildren 0) p.1
    · exact hW (children l.succ) (x + (p.2 l).1) (hchildren l.succ) (p.2 l).2
  have hwords :
      ShellTree.words a (j + 1) s (.inr ⟨k, children⟩) x p =
        placedChildren (P := fun i => P (children i)) (j + 1) zin x p (fun i => W (children i)) := by
    rw [ShellTree.words]
    congr 1
    funext i
    cases children i <;> rfl
  change TreeWords.response
    ((ShellTree.words a (j + 1) s (.inr ⟨k, children⟩) x p).flatMap (prepareWord z)) d
    (MultilinearMap.alternatization
      (R.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))).toMultilinearMap = 0
  have hrem :
      let T := MultilinearMap.alternatization
        (R.compLinearMap fun i => printedColorMap (printedChargeRow (b i)))
      remainderMultilinear d T.toMultilinearMap = T.toMultilinearMap := by
    by_cases h : d = 1
    · subst d
      exact remainderMultilinear_eq_of_unbalanced_quartic b hb R
    · exact remainderMultilinear_eq_of_high (by omega) _
  rw [prepareWords_response, hrem, hwords]
  change rescaleEven z d * (contractChildren (j + 1) zin (s := k + 1) T).response d _ = _
  simp only [contractChildren, Nat.succ_ne_zero, ite_false, List.nil_append]
  exact mul_eq_zero_of_right _
    (printedContractFastMixedChildren_alternatization_eq_zero _ _ (hguard _) T hT b hb R)

end TiltedIsing.Impl.Reference.GMT17Printed
