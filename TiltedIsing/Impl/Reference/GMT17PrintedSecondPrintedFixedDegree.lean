-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedPointEvaluation
import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentFiniteReassembly
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedRelative
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingTestExpansion
import Mathlib.Tactic

/-! # The finite signed parent on fixed-degree point polynomials -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- Read a list of equal-degree grouped monomials as a printed polynomial. -/
def secondFixedDegreeWords {m : ℕ} (P : List (PlaneGroupedMonomial m)) : TreeWords :=
  P.map fun M => ⟨m, M⟩

private theorem secondFixedDegreeWords_coeff {m : ℕ}
    (P : List (PlaneGroupedMonomial m)) (u : SecondChildPointWord m) :
    secondTreeWordsPointCoefficients m (secondFixedDegreeWords P) u =
      ∑ l : Fin P.length, (P.get l).weight * ∏ j, (P.get l).field j (u j) := by
  classical
  rw [secondTreeWordsPointCoefficients_apply]
  simp only [secondFixedDegreeWords, List.map_map, Function.comp_def, dite_true]
  let F (M : PlaneGroupedMonomial m) := M.weight * ∏ j, M.field j (u j)
  change (P.map F).sum = _
  calc
    _ = ((List.ofFn P.get).map F).sum := congrArg (fun L : List _ => (L.map F).sum) (List.ofFn_get P).symm
    _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- The fast symbol of grouped child lists of prescribed degrees is
the parent symbol on the finite point polynomials of those lists. -/
theorem secondFixedDegreeChildren_symbol_eq_pointCoefficients {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (P : ∀ i, List (PlaneGroupedMonomial (degree i)))
    (c : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let A (i : Fin (s + 1)) := secondTreeWordsPointCoefficients (degree i) (secondFixedDegreeWords (P i))
    (contractFastChildren 1 z (fun i => secondFixedDegreeWords (P i))).symbol d c k =
      ((s + 1).factorial : ℂ)⁻¹ *
        ∑ u ∈ Fintype.piFinset (fun i => (A i).support), (∏ i, A i (u i)) *
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree, parentOrderedSymbol (dressedLine 1 z)
            (fun b => planeFieldAt (u b.1 b.2)) e c k := by
  classical
  intro A
  let N := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let T : Finset Leg := Finset.univ.biUnion fun i : Fin (s + 1) =>
    Finset.univ.biUnion fun m : Fin (P i).length =>
      Finset.univ.biUnion fun j => ((P i).get m).field j |>.support
  have hT (i : Fin (s + 1)) (m : Fin (P i).length) (j : Fin (2 * (degree i + 1))) :
      (((P i).get m).field j).support ⊆ T := by
    intro b hb
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨m, Finset.mem_univ _, Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hb⟩⟩⟩
  let M (m : ∀ i, Fin (P i).length) (i : Fin (s + 1)) : Σ d, PlaneGroupedMonomial d :=
    ⟨degree i, (P i).get (m i)⟩
  have hp : (contractFastChildren 1 z (fun i => secondFixedDegreeWords (P i))).symbol d c k =
      ∑ m : ∀ i, Fin (P i).length, (contractFastWords 1 z (M m)).symbol d c k := by
    let B (i : Fin (s + 1)) := secondFixedDegreeWords (P i)
    let J := ∀ i, Fin (B i).length
    have hp₀ : (contractFastChildren 1 z B).symbol d c k =
        ∑ t : J, (contractFastWords 1 z (fun i => (B i).get (t i))).symbol d c k := by
      simp only [TreeWords.symbol, contractFastChildren, list_sum_map_flatMap, Finset.sum_map_toList]
      rfl
    rw [hp₀]
    let E : J ≃ ∀ i, Fin (P i).length :=
      Equiv.piCongrRight fun i => finCongr (List.length_map _)
    apply Fintype.sum_equiv E
    intro t
    apply congrArg (fun W => (contractFastWords 1 z W).symbol d c k)
    funext i
    change ((P i).map (fun V => (⟨degree i, V⟩ : WeightedWord)))[(t i).val]'((t i).isLt) =
      ⟨degree i, (P i)[(E t i).val]'((E t i).isLt)⟩
    exact List.getElem_map (fun V => (⟨degree i, V⟩ : WeightedWord))
  rw [hp, secondFastParent_sum_children_eq_sum_pointCoefficients degree P z c k T hT]
  let f (u : ∀ i, SecondChildPointWord (degree i)) (e : N) :=
    (∏ i, A i (u i)) * parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b.1 b.2)) e c k
  let E : (PlaneSlot degree → T) ↪ (∀ i, SecondChildPointWord (degree i)) :=
    ⟨fun u i j => (u ⟨i, j⟩).val, fun u v h => by
      funext b
      obtain ⟨i, j⟩ := b
      exact Subtype.ext (congrFun (congrFun h i) j)⟩
  have hpoint (u : PlaneSlot degree → T) (i : Fin (s + 1)) :
      (∑ m : Fin (P i).length, ((P i).get m).weight *
        ∏ j : Fin (2 * (degree i + 1)), ((P i).get m).field j (u ⟨i, j⟩).val) = A i (E u i) :=
    (secondFixedDegreeWords_coeff (P i) (E u i)).symm
  simp only [hpoint]
  change ((s + 1).factorial : ℂ)⁻¹ * (∑ e : N, ∑ u : PlaneSlot degree → T, f (E u) e) = _
  apply congrArg (((s + 1).factorial : ℂ)⁻¹ * ·)
  let S := Fintype.piFinset (fun i => (A i).support)
  let V := Finset.univ.map E
  have hSV : S ⊆ V := by
    intro u hu
    have hs (i : Fin (s + 1)) : u i ∈ (A i).support := (Fintype.mem_piFinset.mp hu) i
    have ht (i : Fin (s + 1)) (j : Fin (2 * (degree i + 1))) : u i j ∈ T := by
      by_contra h
      have hz : A i (u i) = 0 := by
        rw [show A i (u i) = _ from secondFixedDegreeWords_coeff (P i) (u i)]
        apply Finset.sum_eq_zero
        intro m _
        have hf : ((P i).get m).field j (u i j) = 0 :=
          Finsupp.notMem_support_iff.mp (fun hh => h (hT i m j hh))
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hf, mul_zero]
      exact (Finsupp.mem_support_iff.mp (hs i)) hz
    exact Finset.mem_map.mpr ⟨fun b => ⟨u b.1 b.2, ht b.1 b.2⟩, Finset.mem_univ _, rfl⟩
  have hzero (u : ∀ i, SecondChildPointWord (degree i)) (hu : u ∉ S) (e : N) : f u e = 0 := by
    have hh : ¬∀ i, u i ∈ (A i).support := fun h => hu (Fintype.mem_piFinset.mpr h)
    obtain ⟨i, hi⟩ := not_forall.mp hh
    have hi' := Finsupp.notMem_support_iff.mp hi
    unfold f
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi', zero_mul]
  have he (e : N) : (∑ u : PlaneSlot degree → T, f (E u) e) = ∑ u ∈ S, f u e := by
    rw [← show (∑ u ∈ V, f u e) = ∑ u : PlaneSlot degree → T, f (E u) e from Finset.sum_map Finset.univ E (fun v => f v e)]
    exact (Finset.sum_subset hSV (fun u _ hu => hzero u hu e)).symm
  simp only [he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [f, Finset.mul_sum]
  rfl

/-- The conserving probe of the fixed-degree contraction equals the
finite test of its ordered point polynomials. -/
theorem secondFixedDegreeChildren_test_eq_pointCoefficients {s d : ℕ} {degree : Fin (s + 1) → ℕ}
    (z : ℝ) (P : ∀ i, List (PlaneGroupedMonomial (degree i))) (q : Probe 2 (2 * (d + 1))) :
    let A (i : Fin (s + 1)) := secondTreeWordsPointCoefficients (degree i) (secondFixedDegreeWords (P i))
    torusPairing q ((contractFastChildren 1 z (fun i => secondFixedDegreeWords (P i))).symbol d q.color) =
      ((s + 1).factorial : ℂ)⁻¹ *
        ∑ u ∈ Fintype.piFinset (fun i => (A i).support), (∏ i, A i (u i)) *
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
            torusPairing q (parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b.1 b.2)) e q.color) := by
  classical
  intro A
  let B : ℂ := ((s + 1).factorial : ℂ)⁻¹
  let S := Fintype.piFinset (fun i => (A i).support)
  let G (u : ∀ i, SecondChildPointWord (degree i))
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) :=
    parentOrderedSymbol (dressedLine 1 z) (fun b => planeFieldAt (u b.1 b.2)) e q.color
  let w (u : ∀ i, SecondChildPointWord (degree i)) := ∏ i, A i (u i)
  let F (u : S) (k : Fin (2 * (d + 1)) → Momentum) := w u.val * ∑ e, G u.val e k
  have hs : (contractFastChildren 1 z (fun i => secondFixedDegreeWords (P i))).symbol d q.color =
      fun k => B * ∑ u : S, F u k := by
    funext k
    exact (secondFixedDegreeChildren_symbol_eq_pointCoefficients z P q.color k).trans
      (congrArg (B * ·) (Finset.sum_coe_sort S (fun u => w u * ∑ e, G u e k)).symm)
  have hG (u : ∀ i, SecondChildPointWord (degree i))
      (e : Fin (2 * (d + 1)) ↪ PlaneSlot degree) : Continuous (G u e) :=
    continuous_parentOrderedSymbol _ _ _ _
  have hF (u : S) : Continuous (F u) :=
    continuous_const.mul (continuous_finsetSum _ fun e _ => hG u.val e)
  calc
    _ = B * torusPairing q (fun k => ∑ u : S, F u k) :=
      (congrArg (torusPairing q) hs).trans (torusPairing_const_mul q B _)
    _ = B * ∑ u : S, torusPairing q (F u) :=
      congrArg (B * ·) (torusPairing_sum_of_continuous q F hF)
    _ = _ := by
      apply congrArg (B * ·)
      calc
        _ = ∑ u : S, w u.val * ∑ e, torusPairing q (G u.val e) := by
          apply Finset.sum_congr rfl
          intro u _
          exact (torusPairing_const_mul q (w u.val) _).trans
            (congrArg (w u.val * ·) (torusPairing_sum_of_continuous q (G u.val) (hG u.val)))
        _ = _ :=
          Finset.sum_coe_sort S (fun u => w u * ∑ e, torusPairing q (G u e))

end TiltedIsing.Impl.Reference.GMT17Printed
