-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedFixedDegree
import TiltedIsing.Impl.Reference.GMT17PrintedSecondBranchingTestExpansion
import Mathlib.Tactic

/-! # Collecting the finitely many child degrees at a printed parent -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private abbrev DegreeWordIndex (P : TreeWords) (m : ℕ) :=
  {j : Fin P.length // (P.get j).1 = m}

private def degreeWord (P : TreeWords) (m : ℕ) (j : DegreeWordIndex P m) :
    PlaneGroupedMonomial m :=
  j.property ▸ (P.get j.val).2

private noncomputable def degreeWords (P : TreeWords) (m : ℕ) :
    List (PlaneGroupedMonomial m) :=
  List.ofFn fun i => degreeWord P m ((Fintype.equivFin (DegreeWordIndex P m)).symm i)

private theorem degreeWord_sigma (P : TreeWords) (m : ℕ) (j : DegreeWordIndex P m) :
    (⟨m, degreeWord P m j⟩ : WeightedWord) = P.get j.val :=
by
  have h (M : WeightedWord) (h : M.1 = m) :
      (⟨m, h ▸ M.2⟩ : WeightedWord) = M := by
    rcases M with ⟨k, M⟩
    change k = m at h
    subst k
    rfl
  exact h _ j.property

private theorem degreeWords_coeff (P : TreeWords) (m : ℕ) :
    secondTreeWordsPointCoefficients m (secondFixedDegreeWords (degreeWords P m)) =
      secondTreeWordsPointCoefficients m P := by
  classical
  ext u
  rw [secondTreeWordsPointCoefficients_apply, secondTreeWordsPointCoefficients_apply]
  let F (M : WeightedWord) : ℂ :=
    if h : M.1 = m then M.2.weight * ∏ i, (h ▸ M.2.field : Fin (2 * (m + 1)) → PlaneField) i (u i) else 0
  change ((secondFixedDegreeWords (degreeWords P m)).map F).sum = (P.map F).sum
  have hP : (P.map F).sum = ∑ j : Fin P.length, F (P.get j) := by
    calc
      _ = ((List.ofFn P.get).map F).sum :=
        congrArg (fun L : TreeWords => (L.map F).sum) (List.ofFn_get P).symm
      _ = _ := by rw [List.map_ofFn, List.sum_ofFn]; rfl
  rw [hP]
  simp only [secondFixedDegreeWords, degreeWords, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply]
  let E := Fintype.equivFin (DegreeWordIndex P m)
  calc
    ∑ i, F ⟨m, degreeWord P m (E.symm i)⟩ =
        ∑ j : DegreeWordIndex P m, F (P.get j.val) := by
      apply Fintype.sum_equiv E.symm
      intro i
      exact congrArg F (degreeWord_sigma P m (E.symm i))
    _ = ∑ j : Fin P.length, F (P.get j) := by
      let S := (Finset.univ : Finset (Fin P.length)).filter (fun j => (P.get j).1 = m)
      calc
        _ = ∑ j ∈ S, F (P.get j) := by
          symm
          apply Finset.sum_subtype
          intro j
          simp [S]
        _ = _ := by
          rw [show S = _ from rfl, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs with hj
          · rfl
          · simp only [F, dite_eq_right hj]

private theorem degreeWords_test (z : ℝ) {s d : ℕ} (q : Probe 2 (2 * (d + 1)))
    (P : Fin (s + 1) → TreeWords) (m : Fin (s + 1) → ℕ) :
    let A i := secondTreeWordsPointCoefficients (m i) (P i)
    torusPairing q ((contractFastChildren 1 z
      (fun i => secondFixedDegreeWords (degreeWords (P i) (m i)))).symbol d q.color) =
      ((s + 1).factorial : ℂ)⁻¹ *
        ∑ u ∈ Fintype.piFinset (fun i => (A i).support), (∏ i, A i (u i)) *
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot m,
            torusPairing q (parentOrderedSymbol (dressedLine 1 z)
              (fun b => planeFieldAt (u b.1 b.2)) e q.color) := by
  intro A
  simpa only [degreeWords_coeff] using
    secondFixedDegreeChildren_test_eq_pointCoefficients z (fun i => degreeWords (P i) (m i)) q

/-- The finite parent can be collected by the degrees of its input
words. The bound is a separate cap for each fixed child. -/
theorem contractFastChildren_test_eq_sum_degrees (z : ℝ) {s d : ℕ}
    (q : Probe 2 (2 * (d + 1))) (P : Fin (s + 1) → TreeWords)
    (B : Fin (s + 1) → ℕ) (hB : ∀ i, ∀ M ∈ P i, M.1 < B i) :
    torusPairing q ((contractFastChildren 1 z P).symbol d q.color) =
      ∑ m : ∀ i, Fin (B i),
        let A i := secondTreeWordsPointCoefficients (m i).val (P i)
        ((s + 1).factorial : ℂ)⁻¹ *
          ∑ u ∈ Fintype.piFinset (fun i => (A i).support), (∏ i, A i (u i)) *
            ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (m i).val),
              torusPairing q (parentOrderedSymbol (dressedLine 1 z)
                (fun b => planeFieldAt (u b.1 b.2)) e q.color) := by
  classical
  let I := ∀ i, Fin (P i).length
  let J := ∀ i, Fin (B i)
  let degree (t : I) : J := fun i => ⟨((P i).get (t i)).1, hB i _ (List.get_mem ..)⟩
  let F (M : Fin (s + 1) → WeightedWord) :=
    (∏ i, (M i).2.weight) *
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun i => (M i).1),
        torusPairing q (parentOrderedSymbol (dressedLine 1 z)
          (fun b => (M b.1).2.field b.2) e q.color)
  have h := contractFastChildren_torusPairing_eq_ordered z P q
  change _ = ((s + 1).factorial : ℂ)⁻¹ * ∑ t : I, F (fun i => (P i).get (t i)) at h
  rw [h]
  simp only [← degreeWords_test]
  simp only [contractFastChildren_torusPairing_eq_ordered, ← Finset.mul_sum]
  apply congrArg (((s + 1).factorial : ℂ)⁻¹ * ·)
  let E := Equiv.sigmaFiberEquiv degree
  rw [← Fintype.sum_equiv E (fun t => F (fun i => (P i).get (t.2.val i)))
    (fun t => F (fun i => (P i).get (t i))) (fun _ => rfl), Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro m _
  let L (i : Fin (s + 1)) := degreeWords (P i) (m i).val
  let e (i : Fin (s + 1)) : DegreeWordIndex (P i) (m i).val ≃ Fin (L i).length :=
    (Fintype.equivFin _).trans (finCongr List.length_ofFn.symm)
  let E' : {t : I // degree t = m} ≃ ∀ i, Fin (L i).length :=
    (Equiv.subtypeEquivRight fun t =>
      ⟨fun h i => congrArg Fin.val (congrFun h i), fun h => funext fun i => Fin.ext (h i)⟩).trans
      ((Equiv.subtypePiEquivPi (p := fun i (j : Fin (P i).length) =>
        ((P i).get j).1 = (m i).val)).trans (Equiv.piCongrRight e))
  change (∑ t : {t : I // degree t = m}, F (fun i => (P i).get (t.val i))) =
    ∑ t : ∀ i, Fin (secondFixedDegreeWords (L i)).length,
      F (fun i => (secondFixedDegreeWords (L i)).get (t i))
  let E'' := E'.trans (Equiv.piCongrRight fun i =>
    finCongr (List.length_map (f := fun W => (⟨(m i).val, W⟩ : WeightedWord)) (as := L i)).symm)
  apply Fintype.sum_equiv E''
  intro t
  apply congrArg F
  funext i
  let j : DegreeWordIndex (P i) (m i).val :=
    ⟨t.val i, congrArg Fin.val (congrFun t.property i)⟩
  have hj : ((E'' t i).val : ℕ) = ((Fintype.equivFin _) j).val := rfl
  simp only [secondFixedDegreeWords, List.get_eq_getElem, List.getElem_map, L,
    degreeWords, List.getElem_ofFn]
  have he : (⟨(E'' t i).val, by rw [hj]; exact ((Fintype.equivFin _) j).isLt⟩ :
      Fin (Fintype.card (DegreeWordIndex (P i) (m i).val))) = (Fintype.equivFin _) j :=
    Fin.ext hj
  have he' := congrArg (fun k => (⟨(m i).val,
    degreeWord (P i) (m i).val ((Fintype.equivFin _).symm k)⟩ : WeightedWord)) he
  rw [Equiv.symm_apply_apply] at he'
  exact (degreeWord_sigma (P i) (m i).val j).symm.trans he'.symm

end TiltedIsing.Impl.Reference.GMT17Printed
