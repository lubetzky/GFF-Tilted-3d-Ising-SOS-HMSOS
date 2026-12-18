-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondJointChildBound
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingChild
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.Multilinear.Curry
import Mathlib.Tactic

/-! # Replacing the children under the joint relative translation sum -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- A point word at a fixed degree, with its letters in their given order. -/
abbrev SecondChildPointWord (m : ℕ) := Fin (2 * (m + 1)) → Leg

/-- At fixed child degrees, a finitely supported linear combination of
point words based at the original child anchor. -/
abbrev SecondChildPointWords (m : ℕ) := SecondChildPointWord m →₀ ℂ

/-- Translation phases multiply the signed parent at the translated
positions. Coefficients at the original anchors are supplied separately. -/
noncomputable def secondParentPointTupleTest {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1)))
    (u : ∀ i, SecondChildPointWord (degree i)) (x : Fin (s + 1) → Position) : ℂ :=
  (∏ i, ∏ j, fermiPhase (u i j).2 (x i)) *
    ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
      torusPairing q (parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (translateResolvedWord (u b.1) (x b.1) b.2)) e q.color)

/-- The joint relative placement sum as a multilinear map in the
finitely many lists of child words. Its point basis uses the pin at child zero. -/
noncomputable def secondParentJointChildTest {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1))) :
    MultilinearMap ℂ (fun i => SecondChildPointWords (degree i)) ℂ :=
  ((MultilinearMap.fromDFinsuppEquiv (fun i => SecondChildPointWord (degree i)) ℂ)
    (fun u => MultilinearMap.mkPiRing ℂ _
      (∑' x : Fin s → Position, secondParentPointTupleTest z q u (Fin.cases 0 x)))).compLinearMap
      (fun _ => (finsuppLequivDFinsupp ℂ).toLinearMap)

private theorem secondParentJointChildTest_single {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1))) (u : ∀ i, SecondChildPointWord (degree i)) :
    secondParentJointChildTest z q (fun i => Finsupp.single (u i) 1) =
      ∑' x : Fin s → Position, secondParentPointTupleTest z q u (Fin.cases 0 x) := by
  change MultilinearMap.fromDFinsuppEquiv (fun i => SecondChildPointWord (degree i)) ℂ
    (fun v => MultilinearMap.mkPiRing ℂ _
      (∑' x : Fin s → Position, secondParentPointTupleTest z q v (Fin.cases 0 x)))
      (fun i => (Finsupp.single (u i) (1 : ℂ)).toDFinsupp) = _
  simp only [Finsupp.toDFinsupp_single, MultilinearMap.fromDFinsuppEquiv_single,
    MultilinearMap.mkPiRing_apply, Finset.prod_const_one, one_smul]

private theorem secondParentPointTupleTest_summable {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (q : Probe 2 (2 * (d + 1)))
    (u : ∀ i, SecondChildPointWord (degree i)) :
    Summable (fun x : Fin s → Position => secondParentPointTupleTest z q u (Fin.cases 0 x)) := by
  classical
  let U (b : PlaneSlot degree) := u b.1 b.2
  let f (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) (x : Fin s → Position) :=
    torusPairing q (parentOrderedSymbol (dressedLine 1 z)
      (fun b => planeFieldAt (secondParentPlacedLegs U x b)) e q.color)
  have hf (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : Summable (f e) :=
    (torusPairing_hasSum_of_norm_bound q _ (fun _ => continuous_parentOrderedSymbol _ _ _ _)
      (secondParentRelativeSymbol_norm_summable z hD hZ U e q.color 0)
      (fun x k => (norm_parentOrderedSymbol_point_eq_at_zero _ (secondParentPlacedLegs U x) e q.color k).le)).summable
  have hs : Summable (fun x : Fin s → Position => ∑ e, f e x) :=
    (hasSum_sum (s := Finset.univ) (fun e _ => (hf e).hasSum)).summable
  apply Summable.of_norm
  refine hs.norm.congr fun x => ?_
  simp only [secondParentPointTupleTest, f, U, secondParentPlacedLegs, translateResolvedWord,
    norm_mul, norm_prod, norm_fermiPhase_eq_one, Finset.prod_const_one, one_mul]

private theorem secondParentPointTupleTest_repin {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1))) (u : ∀ i, SecondChildPointWord (degree i))
    (i p : Fin (s + 1)) (x : {x : Fin (s + 1) → Position // x i = 0}) :
    secondParentPointTupleTest z q u x.val =
      secondParentPointTupleTest z q u (secondParentAnchorEquiv i p x).val := by
  classical
  let U (b : PlaneSlot degree) := u b.1 b.2
  let A : ℂ := (∏ i, ∏ j, fermiPhase (u i j).2 (u i j).1)⁻¹
  have h (y : Fin (s + 1) → Position) :
      secondParentPointTupleTest z q u y =
        A * ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          torusPairing q (secondPhasedParentSymbol z (fun b => ((U b).1 + y b.1, (U b).2)) e q.color) := by
    let Φ : ℂ := ∏ i, ∏ j, fermiPhase (u i j).2 (u i j).1
    let Ψ : ℂ := ∏ i, ∏ j, fermiPhase (u i j).2 (y i)
    have hΦ : Φ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun j _ => Complex.exp_ne_zero _
    let V (b : PlaneSlot degree) := ((U b).1 + y b.1, (U b).2)
    let R (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
      parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (V b)) e q.color
    have hphase : (∏ i, ∏ j : Fin (2 * (degree i + 1)),
        fermiPhase (V ⟨i, j⟩).2 (V ⟨i, j⟩).1) = Φ * Ψ := by
      simp only [V, U, fermiPhase_add, Finset.prod_mul_distrib, Φ, Ψ]
    have htest (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :
        torusPairing q (secondPhasedParentSymbol z V e q.color) =
          (Φ * Ψ) * torusPairing q (R e) := by
      change torusPairing q (fun k => (∏ i, ∏ j : Fin (2 * (degree i + 1)),
        fermiPhase (V ⟨i, j⟩).2 (V ⟨i, j⟩).1) * R e k) = _
      rw [hphase, torusPairing_const_mul]
    change Ψ * (∑ e, torusPairing q (R e)) = Φ⁻¹ * ∑ e,
      torusPairing q (secondPhasedParentSymbol z V e q.color)
    simp only [htest, ← Finset.mul_sum]
    rw [← mul_assoc Φ⁻¹, ← mul_assoc Φ⁻¹, inv_mul_cancel₀ hΦ, one_mul]
  rw [h, h]
  apply congrArg (A * ·)
  exact Finset.sum_congr rfl fun e _ =>
    secondPhasedParentTest_eq_of_rooted z _ _ e q (parentRootedLegs_eq_of_newChildAnchor i p U x e)

private theorem secondParentPointTupleTest_update {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (q : Probe 2 (2 * (d + 1))) (r : Fin (s + 1))
    (u : ∀ i, SecondChildPointWord (degree i)) (x : Fin (s + 1) → Position)
    (v : SecondChildPointWord (degree r)) (y : Position) :
    secondParentPointTupleTest z q (Function.update u r v) (Function.update x r y) =
      (∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j, fermiPhase (u i j).2 (x i)) *
        translatedChildTerm (secondParentPointChildTest z r
          (fun b => translateResolvedWord (u b.1) (x b.1) b.2) q) v y := by
  classical
  unfold secondParentPointTupleTest translatedChildTerm secondParentPointChildTest
  rw [Fintype.prod_eq_mul_prod_compl r (fun i => ∏ j,
    fermiPhase (Function.update u r v i j).2 (Function.update x r y i))]
  simp only [Function.update_self]
  have hphase :
      (∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j,
        fermiPhase (Function.update u r v i j).2 (Function.update x r y i)) =
      ∏ i ∈ ({r}ᶜ : Finset (Fin (s + 1))), ∏ j, fermiPhase (u i j).2 (x i) := by
    apply Finset.prod_congr rfl
    intro i hi
    have hn : i ≠ r := by simpa using hi
    rw [Function.update_of_ne hn, Function.update_of_ne hn]
  have hword (b : PlaneSlot degree) :
      translateResolvedWord (Function.update u r v b.1) (Function.update x r y b.1) b.2 =
        secondParentInsertPointChild r
          (fun a => translateResolvedWord (u a.1) (x a.1) a.2) (translateResolvedWord v y) b := by
    obtain ⟨i, j⟩ := b
    by_cases h : i = r
    · subst i
      simp [secondParentInsertPointChild]
    · simp [secondParentInsertPointChild, h]
  simp only [hphase, hword]
  rw [mul_comm (∏ j, fermiPhase (v j).2 y), mul_assoc]

private theorem secondParentJointChildTest_eq_of_slice {s d : ℕ}
    {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (q : Probe 2 (2 * (d + 1)))
    (r : Fin (s + 2)) (A B : SecondChildPointWords (degree r))
    (h : ∀ v : PlaneSlot degree → Leg,
      let F := secondParentPointChildTest z r v q
      (∑ j ∈ A.support, A j * ∑' y : Position, translatedChildTerm F j y) =
        ∑ j ∈ B.support, B j * ∑' y : Position, translatedChildTerm F j y)
    (u : ∀ i, SecondChildPointWord (degree i)) :
    let J := secondParentJointChildTest (degree := degree) z q
    let U := fun i => Finsupp.single (u i) (1 : ℂ)
    J (Function.update U r A) = J (Function.update U r B) := by
  classical
  intro J U
  obtain ⟨p, hp⟩ := exists_ne r
  let r' : {i : Fin (s + 2) // i ≠ p} := ⟨r, Ne.symm hp⟩
  let Q := (secondPinnedPositions p).trans (Equiv.funSplitAt r' Position)
  let E := ((secondPinnedAtZero (s + 1)).trans (secondParentAnchorEquiv 0 p)).trans Q
  let X (x : Position × _) := (Q.symm x).val
  have hpos (y : Position) (rest : {i : {i : Fin (s + 2) // i ≠ p} // i ≠ r'} → Position) :
      X (y, rest) = Function.update (X (0, rest)) r y := by
    funext i
    by_cases hi : i = p
    · subst i
      rw [show X (y, rest) p = 0 from (Q.symm (y, rest)).property, Function.update_of_ne hp]
      exact (Q.symm (0, rest)).property.symm
    · by_cases hir : i = r
      · subst i
        simp [X, Q, secondPinnedPositions, Equiv.funSplitAt, Equiv.piSplitAt, r', hi]
      · rw [Function.update_of_ne hir]
        have hn : (⟨i, hi⟩ : {i : Fin (s + 2) // i ≠ p}) ≠ r' :=
          fun he => hir (congrArg Subtype.val he)
        simp [X, Q, secondPinnedPositions, Equiv.funSplitAt, Equiv.piSplitAt, hi, hn]
  let G (j : SecondChildPointWord (degree r)) (x : Position × _) :=
    secondParentPointTupleTest z q (Function.update u r j) (X x)
  have hrepin (j : SecondChildPointWord (degree r)) (x : Fin (s + 1) → Position) :
      secondParentPointTupleTest z q (Function.update u r j) (Fin.cases 0 x) = G j (E x) := by
    have hx : X (E x) = (secondParentAnchorEquiv 0 p (secondPinnedAtZero (s + 1) x)).val :=
      congrArg Subtype.val (Q.symm_apply_apply _)
    simp only [G, hx]
    exact secondParentPointTupleTest_repin z q _ 0 p (secondPinnedAtZero (s + 1) x)
  have hG (j : SecondChildPointWord (degree r)) : Summable (G j) :=
    E.summable_iff.mp ((secondParentPointTupleTest_summable z hD hZ q _).congr (hrepin j))
  have hsingle (j : SecondChildPointWord (degree r)) :
      J (Function.update U r (Finsupp.single j 1)) = ∑' x, G j x := by
    have hU : Function.update U r (Finsupp.single j 1) =
        fun i => Finsupp.single (Function.update u r j i) 1 := by
      funext i
      by_cases hi : i = r
      · subst i
        simp only [Function.update_self]
      · simp only [U, Function.update_of_ne hi]
    rw [hU, secondParentJointChildTest_single]
    exact (tsum_congr (hrepin j)).trans (Equiv.tsum_eq E (G j))
  have heval (C : SecondChildPointWords (degree r)) :
      J (Function.update U r C) = ∑' x, ∑ j ∈ C.support, C j * G j x := by
    have hC : C = ∑ j ∈ C.support, C j • Finsupp.single j 1 := by
      simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
      change C = C.sum Finsupp.single
      exact (Finsupp.sum_single C).symm
    calc
      _ = ∑ j ∈ C.support, J (Function.update U r (C j • Finsupp.single j 1)) :=
        (congrArg (fun c => J (Function.update U r c)) hC).trans (J.map_update_sum _ _ _ _)
      _ = ∑ j ∈ C.support, C j * ∑' x, G j x := by
        simp only [J.map_update_smul, smul_eq_mul, hsingle]
      _ = _ := by
        have hsum := hasSum_sum (s := C.support) (fun j _ => (hG j).hasSum.mul_left (C j))
        exact hsum.tsum_eq.symm
  rw [heval, heval]
  have hGsum (C : SecondChildPointWords (degree r)) :
      Summable (fun x : ({i : {i : Fin (s + 2) // i ≠ p} // i ≠ r'} → Position) × Position =>
        ∑ j ∈ C.support, C j * G j (x.2, x.1)) :=
    (hasSum_sum (s := C.support) (fun j _ => ((hG j).comp_injective
      (Equiv.prodComm _ _).injective).hasSum.mul_left (C j))).summable
  have hsum (C : SecondChildPointWords (degree r)) :
      (∑' x, ∑ j ∈ C.support, C j * G j x) = ∑' rest, ∑' y, ∑ j ∈ C.support, C j * G j (y, rest) := by
    rw [← Equiv.tsum_eq (Equiv.prodComm _ _)]
    exact (hGsum C).tsum_prod
  rw [hsum, hsum]
  apply tsum_congr
  intro rest
  let x := X (0, rest)
  let v (b : PlaneSlot degree) := translateResolvedWord (u b.1) (x b.1) b.2
  let D : ℂ := ∏ i ∈ ({r}ᶜ : Finset (Fin (s + 2))), ∏ j, fermiPhase (u i j).2 (x i)
  let F := secondParentPointChildTest z r v q
  have hg (j : SecondChildPointWord (degree r)) (y : Position) :
      G j (y, rest) = D * translatedChildTerm F j y := by
    unfold G
    rw [hpos]
    exact secondParentPointTupleTest_update z q r u x j y
  have hrest (C : SecondChildPointWords (degree r)) :
      (∑' y, ∑ j ∈ C.support, C j * G j (y, rest)) =
        D * ∑ j ∈ C.support, C j * ∑' y : Position, translatedChildTerm F j y := by
    rw [Finset.mul_sum]
    have H := hasSum_sum (s := C.support) (fun j _ =>
      ((secondParentPointChildTest_translated_summable z hD hZ r v q j).hasSum.mul_left
        (C j)).mul_left D)
    refine (H.congr_fun fun y => ?_).tsum_eq
    exact Finset.sum_congr rfl fun j _ => by rw [hg]; ring
  rw [hrest, hrest]
  exact congrArg (D * ·) (h v)

/-- At a fixed branching parent, equality of every integrated one-child
slice permits simultaneous replacement of all children under the joint
relative placement sum. The proof uses
`secondParentRelativeSymbol_norm_summable` to change the pin and take
the child translation before using the slice identity. The insertion
factorial can multiply either side of this equality. -/
theorem secondParentJointChildTest_eq_of_slices {s d : ℕ} {degree : Fin (s + 2) → ℕ}
    (z : ℝ) (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0) (q : Probe 2 (2 * (d + 1)))
    (A B : ∀ i, SecondChildPointWords (degree i))
    (h : ∀ (r : Fin (s + 2)) (v : PlaneSlot degree → Leg),
      let F := secondParentPointChildTest z r v q
      (∑ j ∈ (A r).support, A r j * ∑' y : Position, translatedChildTerm F j y) =
        ∑ j ∈ (B r).support, B r j * ∑' y : Position, translatedChildTerm F j y) :
    secondParentJointChildTest z q A = secondParentJointChildTest z q B := by
  classical
  let J := secondParentJointChildTest (degree := degree) z q
  have hreplace (r : Fin (s + 2)) :
      J.curryMid r (A r) = J.curryMid r (B r) := by
    apply Module.Basis.ext_multilinear (fun _ => Finsupp.basisSingleOne)
    intro words
    let u : ∀ i, SecondChildPointWord (degree i) := r.insertNth (fun _ => (0, 0)) words
    have hu : r.removeNth (fun i => Finsupp.single (u i) (1 : ℂ)) =
        fun j => Finsupp.single (words j) 1 := by
      funext j
      change Finsupp.single (u (r.succAbove j)) (1 : ℂ) = _
      rw [show u (r.succAbove j) = words j from
        Fin.insertNth_apply_succAbove (α := fun i => SecondChildPointWord (degree i)) r
          (fun _ => ((0 : Position), (0 : Fin 4))) words j]
    change J (r.insertNth (A r) (fun j => Finsupp.single (words j) 1)) =
      J (r.insertNth (B r) (fun j => Finsupp.single (words j) 1))
    rw [← hu, Fin.insertNth_removeNth, Fin.insertNth_removeNth]
    exact secondParentJointChildTest_eq_of_slice z hD hZ q r (A r) (B r) (h r) u
  let childrenAt (S : Finset (Fin (s + 2))) (i : Fin (s + 2)) := if i ∈ S then B i else A i
  have hchildrenAt (S : Finset (Fin (s + 2))) : J (childrenAt S) = J A := by
    induction S using Finset.induction_on with
    | empty => simp [childrenAt]
    | insert r S hr ih =>
      have hu : childrenAt (insert r S) = Function.update (childrenAt S) r (B r) := by
        funext i
        by_cases hi : i = r
        · subst i
          simp [childrenAt]
        · simp [childrenAt, hi]
      have ha : Function.update (childrenAt S) r (A r) = childrenAt S := by
        rw [show A r = childrenAt S r by simp [childrenAt, hr], Function.update_eq_self]
      have he := congrArg (fun M : MultilinearMap ℂ _ ℂ => M (r.removeNth (childrenAt S))) (hreplace r)
      change J (r.insertNth (A r) (r.removeNth (childrenAt S))) =
        J (r.insertNth (B r) (r.removeNth (childrenAt S))) at he
      simp only [Fin.insertNth_removeNth] at he
      rw [hu, ← he, ha, ih]
  change J A = J B
  exact (hchildrenAt Finset.univ).symm.trans (by simp only [childrenAt, Finset.mem_univ, ite_true])

end TiltedIsing.Impl.Reference.GMT17Printed
