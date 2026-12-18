-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryPrintedTest
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryRetained
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDeterminant
import TiltedIsing.Impl.RG.DiracParityWickGraphs
import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # Signed fast matchings of the two original printed fresh vertices -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The static charge mask of the ordered local quartic. -/
@[expose] def printedPreparedFreshBinaryBlack (b : PrintedFreshBinarySlot) : Bool :=
  b.2.val % 2 == 0

private theorem freshBinary_pairing_skew (j : ℕ) (z : ℂ)
    (α β : Fin 4) (x y : Position) :
    chartChargeFourierLine j z α β x y = -chartChargeFourierLine j z β α y x := by
  simp only [chartChargeFourierLine]
  by_cases h : infraredLabelFlavor α = infraredLabelFlavor β
  · rw [ite_eq_left h, ite_eq_left h.symm]
    by_cases hab : α.val % 2 = 0 ∧ β.val % 2 = 1
    · have hn : ¬ (β.val % 2 = 0 ∧ α.val % 2 = 1) := by omega
      rw [ite_eq_left hab, ite_eq_right hn, ite_eq_left hab, neg_neg]
    · by_cases hba : β.val % 2 = 0 ∧ α.val % 2 = 1
      · rw [ite_eq_right hab, ite_eq_left hba, ite_eq_left hba]
      · rw [ite_eq_right hab, ite_eq_right hba, ite_eq_right hba, ite_eq_right hab, neg_zero]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), neg_zero]

private theorem freshBinary_pairing_zero_of_same_charge
    (j : ℕ) (z : ℂ) (x : Fin 2 → Position)
    (i k : PrintedFreshBinarySlot)
    (h : printedPreparedFreshBinaryBlack i = printedPreparedFreshBinaryBlack k) :
    chartChargeFourierLine j z i.2 k.2 (x i.1) (x k.1) = 0 := by
  have hn : ¬ (i.2.val % 2 = 0 ∧ k.2.val % 2 = 1) := by
    rintro ⟨hi, hk⟩
    simp [printedPreparedFreshBinaryBlack, hi, hk] at h
  have hn' : ¬ (k.2.val % 2 = 0 ∧ i.2.val % 2 = 1) := by
    rintro ⟨hk, hi⟩
    simp [printedPreparedFreshBinaryBlack, hi, hk] at h
  simp [chartChargeFourierLine, hn, hn']

/-- The printed fast weight at each retained embedding, including its
printed external shuffle. -/
@[expose] noncomputable def printedPreparedFreshBinaryFastWeight
    (j : ℕ) (z : ℂ) (x : Fin 2 → Position) {d : ℕ}
    (r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot) : ℂ :=
  let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
  let fast := planeInternalSlots P
  if fast.isEmpty then 0 else
    planeExternalSign P * planeGroupedConnectedPfaffian (chartNativeFourierLine j z)
      Sigma.fst fast (fun b => preparedParentPhysicalCharge b.2 (x b.1))

/-- Unbalanced retained embeddings contribute zero before either
spatial sum in the original printed contraction. -/
theorem printedPreparedFreshBinaryFastWeight_eq_zero_of_unbalanced
    (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (x : Fin 2 → Position) {d : ℕ}
    (r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot)
    (h : r ∉ Set.range (Subtype.val :
      PrintedPreparedFreshBinaryRetained d printedPreparedFreshBinaryBlack → _)) :
    printedPreparedFreshBinaryFastWeight j z x r = 0 := by
  let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
  let B := printedPreparedFreshBinaryBlack
  let F (b : PrintedFreshBinarySlot) := preparedParentPhysicalCharge b.2 (x b.1)
  have hB (i : PrintedFreshBinarySlot) : (B i == true) = B i := by cases B i <;> rfl
  have hW (i : PrintedFreshBinarySlot) : (B i == false) = !B i := by cases B i <;> rfl
  have hbal : ((planeInternalSlots P).filter B).length ≠
      ((planeInternalSlots P).filter (fun i => !B i)).length := by
    intro he
    refine h ⟨⟨r, ?_⟩, rfl⟩
    change ((planeInternalSlots P).filter (fun i => B i == false)).length =
      ((planeInternalSlots P).filter (fun i => B i == true)).length
    simpa only [hB, hW] using he.symm
  have hPair (i k : PrintedFreshBinarySlot) :
      planeFieldCovariance (chartNativeFourierLine j z) (F i) (F k) =
        chartChargeFourierLine j z i.2 k.2 (x i.1) (x k.1) :=
    preparedParentPhysicalCharge_pairing j z hz _ _ _ _
  have hzero := preparedParentConnectedPfaffian_eq_zero_of_fastImbalance P B
    (chartNativeFourierLine j z) F
    (fun i k => by
      rw [hPair i k, hPair k i]
      exact freshBinary_pairing_skew j z _ _ _ _)
    (fun i k he => (hPair i k).trans (freshBinary_pairing_zero_of_same_charge j z x i k he))
    hbal
  change (if (planeInternalSlots P).isEmpty then 0 else
    planeExternalSign P * planeGroupedConnectedPfaffian (chartNativeFourierLine j z)
      Sigma.fst (planeInternalSlots P) F) = 0
  rw [hzero, mul_zero, ite_self]

/-- On the same retained embedding as the chart Wick row, the exact
printed fast weight is the finite connected matching sum. It carries
the two complete-word signs, the original Wick sign and the retained
permutation sign. -/
theorem printedPreparedFreshBinaryFastWeight_eq_wick
    (j : ℕ) (z : ℂ) (hz : ‖z‖ < 1) (x : Fin 2 → Position) {d : ℕ}
    (S : PrintedPreparedFreshBinarySector d) (π : Equiv.Perm (Fin S.val.external))
    (ρ : Fin 2 → Equiv.Perm (Fin 4))
    (hm : S.originalBlack = printedPreparedFreshBinaryBlack ∘ Equiv.sigmaCongrRight ρ) :
    let A := S.val
    let E := printedPreparedBareBranchSlots S
    let T : Equiv.Perm PrintedFreshBinarySlot := Equiv.sigmaCongrRight ρ
    let r : Fin (2 * (d + 1)) ↪ PrintedFreshBinarySlot := (S.retainedEmbedding π).trans T.toEmbedding
    let b (i : Fin A.pairs) := T (E.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i)))
    let w (i : Fin A.pairs) := T (E.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i)))
    printedPreparedFreshBinaryFastWeight j z x r =
      ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) * A.family.wickSign * (Equiv.Perm.sign π : ℂ)) *
      ∑ σ : Equiv.Perm (Fin A.pairs),
        if (diracWickContractionGraph A.family.blackVertex A.family.whiteVertex σ).reachableSetoid = ⊤
        then (Equiv.Perm.sign σ : ℂ) * ∏ k : Fin A.pairs,
          chartChargeFourierLine j z (b (σ k)).2 (w k).2 (x (b (σ k)).1) (x (w k).1)
        else 0 := by
  intro A E T r b w
  let P : PlaneWickDatum 2 d := ⟨fun _ => BareEndpoint.plaquette.degree, r, fun _ => 0⟩
  let fast := planeInternalSlots P
  let F (a : PrintedFreshBinarySlot) := preparedParentPhysicalCharge a.2 (x a.1)
  obtain ⟨hf, τ, hτ⟩ : ∃ (hf : fast.length = A.pairs + A.pairs)
      (τ : Equiv.Perm (Fin fast.length)), ∀ i : Fin (A.pairs + A.pairs),
        T (E.symm (Fin.castAdd A.external i)) = fast.get (τ (Fin.cast hf.symm i)) :=
    printedPreparedBareBranch_fastOrdering S ρ π
  have hList : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
    have h₁ : List.ofFn (fast.get ∘ τ) =
        List.ofFn (fun i : Fin (A.pairs + A.pairs) => fast.get (τ (Fin.cast hf.symm i))) :=
      List.ofFn_congr hf (fast.get ∘ τ)
    have h₂ : (fun i : Fin (A.pairs + A.pairs) => fast.get (τ (Fin.cast hf.symm i))) =
        fun i => T (E.symm (Fin.castAdd A.external i)) := funext fun i => (hτ i).symm
    rw [h₁, h₂]
    exact List.ofFn_add
  have hSign := printedPreparedBareBranch_wickSign_transport S ρ π r hf τ (fun _ => rfl) hτ
  have hPair (i k : PrintedFreshBinarySlot) :
      planeFieldCovariance (chartNativeFourierLine j z) (F i) (F k) =
        chartChargeFourierLine j z i.2 k.2 (x i.1) (x k.1) :=
    preparedParentPhysicalCharge_pairing j z hz _ _ _ _
  have hBlack (i : Fin A.pairs) : printedPreparedFreshBinaryBlack (b i) = true :=
    (congrFun hm _).symm.trans (S.originalBlack_fast.1 i)
  have hOwner (i : Fin (A.pairs + A.pairs + A.external)) :
      A.family.owner i = (T (E.symm i)).1 := by
    have H := S.owner_slot (E.symm i).1 (E.symm i).2
    change A.family.owner (E (E.symm i)) = (E.symm i).1 at H
    rwa [Equiv.apply_symm_apply] at H
  have hb : Sigma.fst ∘ b = A.family.blackVertex := funext fun i => (hOwner _).symm
  have hw : Sigma.fst ∘ w = A.family.whiteVertex := funext fun i => (hOwner _).symm
  let C : Matrix (Fin A.pairs) (Fin A.pairs) ℂ :=
    Matrix.of fun i k => chartChargeFourierLine j z (b i).2 (w k).2 (x (b i).1) (x (w k).1)
  have hMat : (Matrix.of fun i k =>
      planeFieldCovariance (chartNativeFourierLine j z) (F (b i)) (F (w k))) = C := by
    ext i k
    exact hPair _ _
  refine Eq.trans ?_ (congrArg
    (fun m : ℂ => ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)) * m)
    (diracReplicaConnectedMoment_wick_graph_sum A.family.blackVertex A.family.whiteVertex C))
  change _ = ((∏ i, (Equiv.Perm.sign (ρ i) : ℂ)) * A.family.wickSign *
    (Equiv.Perm.sign π : ℂ)) * gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex C
  change (if fast.isEmpty then 0 else
    planeExternalSign P * planeGroupedConnectedPfaffian (chartNativeFourierLine j z)
      Sigma.fst fast F) = _
  refine Eq.trans ?_ (congrArg (fun a => a *
    gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex C) hSign.symm)
  change _ = (planeExternalSign P * (Equiv.Perm.sign τ : ℂ) * pairNormalization A.pairs) *
    gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex C
  by_cases he : fast.isEmpty
  · rw [ite_eq_left he]
    have hl := List.isEmpty_iff_length_eq_zero.mp he
    have hp : A.pairs = 0 := by omega
    let : Nontrivial (Fin 2) := Fin.nontrivial_iff_two_le.mpr le_rfl
    have hzEmpty := gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex
      A.family.blackVertex A.family.whiteVertex C (0 : Fin 2)
      (fun i => (Nat.not_lt_zero i.val (hp ▸ i.isLt)).elim)
      (fun i => (Nat.not_lt_zero i.val (hp ▸ i.isLt)).elim)
    rw [hzEmpty, mul_zero]
  · rw [ite_eq_right he, preparedParent_groupedPfaffian_eq_replica_of_reorder _ Sigma.fst
      fast F b w τ hList
      (fun (i k : PrintedFreshBinarySlot) => by
        rw [hPair i k, hPair k i]
        exact freshBinary_pairing_skew j z _ _ _ _)
      (fun i k => (hPair _ _).trans
        (freshBinary_pairing_zero_of_same_charge j z x _ _ ((hBlack i).trans (hBlack k).symm))),
      hMat, hb, hw]
    simp only [mul_assoc]
    exact Eq.refl _

end TiltedIsing.Impl.Reference.GMT17Printed
