-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchStartSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedOccurrenceRow
import Mathlib.Tactic

/-! # Sum prepared children at an actual signed occurrence -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- At fixed complete input degrees and a canonical selection, the
original prepared words and physical starts assemble inside the
actual signed occurrence. This interchange retains the full replica
moment and includes no restriction on the balance of each child. -/
theorem printedPreparedBranchOccurrence_hasSum_childCoefficients_of_packet_le {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (degree : Fin (r + 2) → ℕ) (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (α : PlaneSlot degree → Fin 4)
    (hmask : S.originalBlack = fun u => (α (Equiv.sigmaCongrRight σ u)).val % 2 == 0)
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let A := S.val
    let n (i : Fin (r + 2)) := 2 * degree i + 1
    let len (i : Fin (r + 2)) : 2 * (degree i + 1) = n i + 1 := rfl
    let P (i : Fin (r + 2)) := PrintedPreparedChildSector a j s w z (children i) (n i) × Position
    let X := ∀ i, Fin (n i + 1) → Position
    let U := Fin (A.pairs + A.pairs + A.external)
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let slot (k : U) := T (e.symm k)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let label (k : U) : JetLeg := (α (slot k), JetMultiIndex.zero)
    let weight : ℂ := ∏ i : Fin (r + 2), if (children i).isLeft then 2 else 1
    let coef (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (children u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val
          (Fin.cast ((len u.1).trans (p u.1).1.property.symm) u.2)))
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let L (x : X) (k : U) :=
      (label k, x (slot k).1 (Fin.cast (len (slot k).1) (slot k).2))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let parent (x : X) := gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g (fun k => L x (Fin.castAdd A.external k))) *
      ∏ k, (preparedParentCellProbe D q).jetValue (c (π k))
        (L x (Fin.natAdd (A.pairs + A.pairs) k)).1 (L x (Fin.natAdd (A.pairs + A.pairs) k)).2
    let α' (i : Fin (r + 2)) (k : Fin (n i + 1)) := α ⟨i, Fin.cast (len i).symm k⟩
    let C (x : X) (i : Fin (r + 2)) (start : Position) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) start (α' i)
        (fun k => x i k.succ - x i 0)
    let χ (x : X) (i : Fin (r + 2)) := renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun k => (α' i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × (U → Fin 2 → ℤ) =>
      ‖weight * coef v.1 * printedPreparedBranchOccurrenceRow D h S σ π α (F v.1) q v.2‖) ∧
      HasSum (fun p : ∀ i, P i =>
        weight * coef p * ∑' v, printedPreparedBranchOccurrenceRow D h S σ π α (F p) q v)
        (sign * ∑' x, parent x * ∏ i,
          (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i) := by
  classical
  intro A n len P X U T e slot c label weight coef F g L sign parent α' C χ
  let V := Σ i, Fin (n i + 1)
  let E : U ≃ V := (e.symm.trans T).trans (Equiv.sigmaCongrRight fun i => finCongr (len i))
  let y : X ≃ (U → Fin 2 → ℤ) :=
    (Equiv.piCurry (fun (i : Fin (r + 2)) (_ : Fin (n i + 1)) => Position)).symm.trans
      (Equiv.arrowCongr' E.symm (finTwoArrowEquiv ℤ).symm)
  let left (i : Fin A.pairs) := Fin.castAdd A.external (Fin.castAdd A.pairs i)
  let right (i : Fin A.pairs) := Fin.castAdd A.external (Fin.natAdd A.pairs i)
  let out (i : Fin A.external) := Fin.natAdd (A.pairs + A.pairs) i
  let b := E ∘ left
  let w' := E ∘ right
  let ret := E ∘ out ∘ (π.trans c).symm
  have hα (k : U) : α' (E k).1 (E k).2 = α (slot k) := by
    change α ⟨(slot k).1, Fin.cast (len (slot k).1).symm
      (Fin.cast (len (slot k).1) (slot k).2)⟩ = _
    simp only [Fin.cast_eq_self]
  have hblack (i : Fin A.pairs) : (α' (b i).1 (b i).2).val % 2 = 0 := by
    change (α' (E (left i)).1 (E (left i)).2).val % 2 = 0
    rw [hα]
    have h := S.originalBlack_fast.1 i
    rw [hmask] at h
    exact beq_iff_eq.mp h
  have hwhite (i : Fin A.pairs) : (α' (w' i).1 (w' i).2).val % 2 = 1 := by
    change (α' (E (right i)).1 (E (right i)).2).val % 2 = 1
    rw [hα]
    have h := S.originalBlack_fast.2 i
    rw [hmask] at h
    have hne := beq_eq_false_iff_ne.mp h
    change (α (slot (right i))).val % 2 ≠ 0 at hne
    omega
  let L' (x : X) (u : V) := ((α' u.1 u.2, JetMultiIndex.zero), x u.1 u.2)
  have hL (x : X) (k : U) : L' x (E k) = L x k := by
    change ((α' (E k).1 (E k).2, JetMultiIndex.zero), x (E k).1 (E k).2) = _
    rw [hα]
    rfl
  have howner (k : U) : (E k).1 = A.family.owner k := by
    have H := S.owner_slot (e.symm k).1 (e.symm k).2
    change A.family.owner (e (e.symm k)) = (e.symm k).1 at H
    rw [e.apply_symm_apply] at H
    exact H.symm
  let H (x : X) :=
    gaussianReplicaConnectedMoment (fun i => (b i).1) (fun i => (w' i).1)
      (Matrix.of fun i k => g (L' x (b i)) (L' x (w' k))) *
      ∏ i, (preparedParentCellProbe D q).jetValue i (L' x (ret i)).1 (L' x (ret i)).2
  have hparent (x : X) : H x = parent x := by
    have hB : (fun i => (b i).1) = A.family.blackVertex := funext fun i => howner (left i)
    have hW : (fun i => (w' i).1) = A.family.whiteVertex := funext fun i => howner (right i)
    have hm :
        (Matrix.of fun i k => g (L' x (b i)) (L' x (w' k))) =
          jetKernelOneStepCovariance g (fun k => L x (Fin.castAdd A.external k)) := by
      apply Matrix.ext
      intro i k
      change g (L' x (E (left i))) (L' x (E (right k))) = _
      rw [hL, hL]
      rfl
    let packet := (preparedParentCellProbe D q).jetValue
    have hp : (∏ i, packet i (L' x (ret i)).1 (L' x (ret i)).2) =
        ∏ i : Fin A.external, packet (c (π i)) (L x (out i)).1 (L x (out i)).2 := by
      symm
      refine Fintype.prod_equiv (π.trans c) _ _ fun i => ?_
      change _ = packet (c (π i))
        (L' x (E (out ((π.trans c).symm ((π.trans c) i))))).1
        (L' x (E (out ((π.trans c).symm ((π.trans c) i))))).2
      rw [Equiv.symm_apply_apply, hL]
    unfold H parent
    rw [hB, hW, hm, hp]
    rfl
  let child (p : ∀ i, P i) (x : X) := ∏ i,
    (if (children i).isLeft then 2 else 1) *
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun k => branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))
        (α' i) (p i).1.val.2.coefficient
        (if (children i).isLeft then chartCellDisplacement (p i).2 else (p i).2) (x i)
  let f (p : ∀ i, P i) (x : X) := H x * child p x
  let assembled (x : X) := ∏ i,
    (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i
  have hs : Summable (fun v : (∀ i, P i) × X => ‖f v.1 v.2‖) ∧
      HasSum (fun p => ∑' x, f p x) (∑' x, H x * assembled x) :=
    printedPreparedSampledBranch_hasSum_mixedStarts_of_packet_le D a s hZ hD
      w z h hz children n α' b w' ret hblack hwhite hjl q
  have hy (x : X) (k : U) : (y x k 0, y x k 1) = (L x k).2 := by
    apply (finTwoArrowEquiv ℤ).apply_symm_apply (x (E k).1 (E k).2)
  have hrow (p : ∀ i, P i) (x : X) :
      sign * f p x = weight * coef p * printedPreparedBranchOccurrenceRow D h S σ π α (F p) q (y x) := by
    let sample (i : Fin (r + 2)) (k : Fin (n i + 1)) :=
      preparedParentSampledFastField D (j + 1) (α' i k)
        (printedFieldTranslate
          (if (children i).isLeft then chartCellDisplacement (p i).2 else (p i).2)
          (planeFieldAt (branchPointLeg (p i).1.val (Fin.cast (p i).1.property.symm k))))
        ![(x i k).1, (x i k).2]
    have hp : (∏ k : U, preparedParentSampledFastField D (j + 1) (α (slot k))
        (F p (slot k)) (y x k)) = ∏ i, ∏ k, sample i k := by
      rw [← Fintype.prod_sigma']
      apply Fintype.prod_equiv E
      intro k
      have hpos : y x k = ![(x (E k).1 (E k).2).1, (x (E k).1 (E k).2).2] := by
        funext i
        fin_cases i
        · exact congrArg Prod.fst (hy x k)
        · exact congrArg Prod.snd (hy x k)
      rw [hpos]
      simp only [sample, F, hα]
      rfl
    have hc : child p x = weight * (coef p * ∏ i, ∏ k, sample i k) := by
      simp only [child, printedPreparedUnpinnedPointRow, Finset.prod_mul_distrib, weight, coef, sample]
    unfold f
    rw [hparent, hc]
    unfold printedPreparedBranchOccurrenceRow
    dsimp only
    rw [hp]
    simp only [hy]
    unfold parent
    ring
  let eX := (Equiv.refl (∀ i, P i)).prodCongr y
  refine ⟨eX.summable_iff.mp ?_, ?_⟩
  · exact (hs.1.mul_left ‖sign‖).congr fun v => by
      rw [← norm_mul, hrow]
      rfl
  · change HasSum _ (sign * ∑' x, parent x * assembled x)
    have htotal : (∑' x, H x * assembled x) = ∑' x, parent x * assembled x :=
      tsum_congr fun x => congrArg (· * assembled x) (hparent x)
    rw [← htotal]
    refine (hs.2.mul_left sign).congr_fun fun p => ?_
    let row := printedPreparedBranchOccurrenceRow D h S σ π α (F p) q
    symm
    change sign * (∑' x, f p x) = (weight * coef p) * ∑' v, row v
    calc
      _ = ∑' x, sign * f p x := (tsum_mul_left).symm
      _ = ∑' x, (weight * coef p) * row (y x) := tsum_congr (hrow p)
      _ = (weight * coef p) * ∑' v, row v := by rw [tsum_mul_left, y.tsum_eq row]

/-- At fixed complete input degrees and a canonical selection, the
original prepared words and physical starts assemble inside the
actual signed occurrence. This interchange retains the full replica
moment and includes no restriction on the balance of each child. -/
theorem printedPreparedBranchOccurrence_hasSum_childCoefficients {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (degree : Fin (r + 2) → ℕ) (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (α : PlaneSlot degree → Fin 4)
    (hmask : S.originalBlack = fun u => (α (Equiv.sigmaCongrRight σ u)).val % 2 == 0)
    (q : Probe (j + 2) (2 * (d + 1))) :
    let A := S.val
    let n (i : Fin (r + 2)) := 2 * degree i + 1
    let len (i : Fin (r + 2)) : 2 * (degree i + 1) = n i + 1 := rfl
    let P (i : Fin (r + 2)) := PrintedPreparedChildSector a j s w z (children i) (n i) × Position
    let X := ∀ i, Fin (n i + 1) → Position
    let U := Fin (A.pairs + A.pairs + A.external)
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let slot (k : U) := T (e.symm k)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let label (k : U) : JetLeg := (α (slot k), JetMultiIndex.zero)
    let weight : ℂ := ∏ i : Fin (r + 2), if (children i).isLeft then 2 else 1
    let coef (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (children u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val
          (Fin.cast ((len u.1).trans (p u.1).1.property.symm) u.2)))
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let L (x : X) (k : U) :=
      (label k, x (slot k).1 (Fin.cast (len (slot k).1) (slot k).2))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let parent (x : X) := gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
      (jetKernelOneStepCovariance g (fun k => L x (Fin.castAdd A.external k))) *
      ∏ k, (preparedParentCellProbe D q).jetValue (c (π k))
        (L x (Fin.natAdd (A.pairs + A.pairs) k)).1 (L x (Fin.natAdd (A.pairs + A.pairs) k)).2
    let α' (i : Fin (r + 2)) (k : Fin (n i + 1)) := α ⟨i, Fin.cast (len i).symm k⟩
    let C (x : X) (i : Fin (r + 2)) (start : Position) :=
      printedPreparedChildCoefficient D a j s w z (children i) (n i) start (α' i)
        (fun k => x i k.succ - x i 0)
    let χ (x : X) (i : Fin (r + 2)) := renormalizedLatticeCharacter
      (jetWordMomentum chartCellFermi (fun k => (α' i k, JetMultiIndex.zero))) (x i 0)
    Summable (fun v : (∀ i, P i) × (U → Fin 2 → ℤ) =>
      ‖weight * coef v.1 * printedPreparedBranchOccurrenceRow D h S σ π α (F v.1) q v.2‖) ∧
      HasSum (fun p : ∀ i, P i =>
        weight * coef p * ∑' v, printedPreparedBranchOccurrenceRow D h S σ π α (F p) q v)
        (sign * ∑' x, parent x * ∏ i,
          (if (children i).isLeft then 2 * C x i 0 else C x i 0 + C x i (1, 0)) * χ x i) :=
  printedPreparedBranchOccurrence_hasSum_childCoefficients_of_packet_le D a s hZ hD w z h hz
    children degree S σ π α hmask (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
