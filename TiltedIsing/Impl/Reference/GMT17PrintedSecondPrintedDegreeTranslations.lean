-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondParentDegreeSum
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondPrintedJointFiber
import Mathlib.Tactic

/-! # Summing the actual prepared child polynomials in the original anchors -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private def translatePointWordEquiv (m : ℕ) (x : Position) :
    SecondChildPointWord m ≃ SecondChildPointWord m where
  toFun u := translateResolvedWord u x
  invFun u := translateResolvedWord u (-x)
  left_inv u := by funext i; simp [translateResolvedWord, add_assoc]
  right_inv u := by funext i; simp [translateResolvedWord, add_assoc]

private theorem phaseProduct_ne_zero {m : ℕ} (u : SecondChildPointWord m) (x : Position) :
    (∏ j, fermiPhase (u j).2 x) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  exact Complex.exp_ne_zero _

/-- The polynomial entering the printed parent at its prescribed child
translation. Local endpoints enter already rescaled. -/
noncomputable def secondPlacedChildWords (a w z : ℝ) (c : Unit ⊕ ShellTree 0) :
    secondPrintedChildPositions c → Position → TreeWords :=
  match c with
  | .inl _ => fun _ x => localWord w x
  | .inr τ => fun p x => (τ.words a 0 (fun _ => (w, 0)) x p).flatMap (prepareWord z)

/-- A single valence cap valid at all translations of a fixed child. -/
def secondPrintedChildCap : Unit ⊕ ShellTree 0 → ℕ
  | .inl _ => 2
  | .inr τ => τ.valenceCap 0

theorem secondPlacedChildWords_degree_lt (a w z : ℝ) (c : Unit ⊕ ShellTree 0)
    (p : secondPrintedChildPositions c) (x : Position)
    (M : WeightedWord) (hM : M ∈ secondPlacedChildWords a w z c p x) :
    M.1 < secondPrintedChildCap c := by
  cases c with
  | inl u =>
    change M ∈ localWord w x at hM
    obtain rfl := List.mem_singleton.mp hM
    change 1 < 2
    decide
  | inr τ =>
    change M ∈ (τ.words a 0 (fun _ => (w, 0)) x p).flatMap (prepareWord z) at hM
    obtain ⟨N, hN, hMN⟩ := List.mem_flatMap.mp hM
    rw [prepareWord_mem_degree hMN]
    exact τ.words_mem_valence_le a 0 (fun _ => (w, 0)) x p N hN

private theorem secondPlacedChildWords_coeff (a w z : ℝ) (m : ℕ)
    (c : Unit ⊕ ShellTree 0) (p : secondPrintedChildPositions c)
    (x : Position) (u : SecondChildPointWord m) :
    secondTreeWordsPointCoefficients m (secondPlacedChildWords a w z c p x) u =
      (∏ j, fermiPhase (u j).2 x) * secondPrintedChildPointCoefficients a w z m c p
        (translateResolvedWord u (-x)) := by
  cases c <;> exact secondPrintedChildPointCoefficients_placed_apply a w z m _ p x u

/-- At fixed degrees, sum the conserving test on the actual translated
polynomials. The majorant is the finite point expansion of
`secondParentRelativeSymbol_norm_summable`. -/
theorem secondPrintedDegreeTest_hasSum {s d : ℕ} (a w z : ℝ)
    (hD : dressingDefined 1 z) (hZ : 1 + z ≠ 0)
    (degree : Fin (s + 1) → ℕ) (child : Fin (s + 1) → SecondPrintedChildDatum)
    (q : Probe 2 (2 * (d + 1))) :
    HasSum (fun x : Fin s → Position =>
      let A i := secondTreeWordsPointCoefficients (degree i)
        (secondPlacedChildWords a w z (child i).1 (child i).2 (Fin.cases 0 x i))
      ((s + 1).factorial : ℂ)⁻¹ *
        ∑ u ∈ Fintype.piFinset (fun i => (A i).support), (∏ i, A i (u i)) *
          ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
            torusPairing q (parentOrderedSymbol (dressedLine 1 z)
              (fun b => planeFieldAt (u b.1 b.2)) e q.color))
      (((s + 1).factorial : ℂ)⁻¹ * secondParentJointChildTest z q
        (fun i => secondPrintedChildPointCoefficients a w z (degree i) (child i).1 (child i).2)) := by
  classical
  let A i := secondPrintedChildPointCoefficients a w z (degree i) (child i).1 (child i).2
  let I (i : Fin (s + 1)) := (A i).support
  have H := secondParentJointChildTest_hasSum_of_indexed_words z hD hZ q
    (I := fun i => ↥(I i)) (fun _ t => t.val) (fun i t => A i t.val)
  have hA (i : Fin (s + 1)) : (∑ t : I i, Finsupp.single t.val (A i t.val)) = A i := by
    exact (Finset.sum_coe_sort (I i) (fun t => Finsupp.single t (A i t))).trans
      (Finsupp.sum_single (A i))
  simp only [hA] at H
  refine (H.mul_left (((s + 1).factorial : ℂ)⁻¹)).congr_fun fun x => ?_
  let y : Fin (s + 1) → Position := Fin.cases 0 x
  let B i := secondTreeWordsPointCoefficients (degree i)
    (secondPlacedChildWords a w z (child i).1 (child i).2 (y i))
  let E (i : Fin (s + 1)) := translatePointWordEquiv (degree i) (y i)
  have hB (i : Fin (s + 1)) (u : SecondChildPointWord (degree i)) :
      B i (E i u) = (∏ j, fermiPhase (u j).2 (y i)) * A i u := by
    have h := secondPlacedChildWords_coeff a w z (degree i)
      (child i).1 (child i).2 (y i) (E i u)
    change B i (E i u) =
      (∏ j, fermiPhase ((E i u) j).2 (y i)) * A i ((E i).symm (E i u)) at h
    rw [Equiv.symm_apply_apply] at h
    exact h
  let W := Fintype.piFinset (fun i => (B i).support)
  let T := Fintype.piFinset (fun i => (A i).support)
  have hmem (u : ∀ i, SecondChildPointWord (degree i)) :
      (fun i => E i (u i)) ∈ W ↔ u ∈ T := by
    simp only [T, W, Fintype.mem_piFinset, Finsupp.mem_support_iff, hB, mul_ne_zero_iff]
    exact forall_congr' (fun i => and_iff_right (phaseProduct_ne_zero (m := degree i) (u i) (y i)))
  let e₁ : T ≃ W := (Equiv.piCongrRight E).subtypeEquiv (fun u => (hmem u).symm)
  let e₂ : T ≃ ∀ i, I i :=
    (Equiv.subtypeEquivRight (fun u => Fintype.mem_piFinset)).trans Equiv.subtypePiEquivPi
  let e : (∀ i, I i) ≃ W := e₂.symm.trans e₁
  let G (u : ∀ i, SecondChildPointWord (degree i)) :=
    (∏ i, B i (u i)) * ∑ f : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
      torusPairing q (parentOrderedSymbol (dressedLine 1 z)
        (fun b => planeFieldAt (u b.1 b.2)) f q.color)
  symm
  change _ * (∑ t : ∀ i, I i, (∏ i, A i (t i).val) *
    secondParentPointTupleTest z q (fun i => (t i).val) y) = _ * ∑ u ∈ W, G u
  apply congrArg (((s + 1).factorial : ℂ)⁻¹ * ·)
  rw [← Finset.sum_coe_sort W]
  apply Fintype.sum_equiv e
  intro t
  have he : (e t).val = fun i => E i (t i).val := rfl
  rw [he]
  simp only [G, hB, Finset.prod_mul_distrib, secondParentPointTupleTest]
  rw [mul_left_comm, mul_assoc]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
