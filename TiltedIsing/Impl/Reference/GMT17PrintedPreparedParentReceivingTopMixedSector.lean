-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchOccurrenceSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChartRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingTopMixedPointProduct
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedBranchCoefficients
import all TiltedIsing.Impl.RG.JetKernelOneStepWickDatumSlice
import Mathlib.Tactic

/-! # Signed shell-one branch rows at fixed input valences and charge mask -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The identical scalar test of the fast moment and the retained packets
on both sides of the point-to-chart reindexing. -/
@[expose] noncomputable def printedPreparedBranchPacketTest {r j d l : ℕ}
    (D : InfraredShellData) (h : Hist j) {degree : Fin (r + 2) → ℕ}
    (S : PrintedPreparedBranchSector degree d) (π : Equiv.Perm (Fin S.val.external))
    (q : Probe l (2 * (d + 1)))
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → JetLeg × Position) : ℂ :=
  let A := S.val
  let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
    finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
  gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
    (jetKernelOneStepCovariance ((chartTwoStartUnitCandidate D).pair h).value
      (fun k => v (Fin.castAdd A.external k))) *
    ∏ k, (preparedParentCellProbe D q).jetValue (c (π k))
      (v (Fin.natAdd (A.pairs + A.pairs) k)).1 (v (Fin.natAdd (A.pairs + A.pairs) k)).2

private theorem branchPacketRow_eq_test {r j d l : ℕ}
    (D : InfraredShellData) (h : Hist j) {degree : Fin (r + 2) → ℕ}
    (S : PrintedPreparedBranchSector degree d) (π : Equiv.Perm (Fin S.val.external))
    (K : Fin (r + 2) → JetKernel chartCellFermi) (q : Probe l (2 * (d + 1)))
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → JetLeg × Position) :
    let A := S.val
    let g := (chartTwoStartUnitCandidate D).pair h
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    printedPreparedBranchPacketRow g K A (fun k => preparedParentCellProbe D q (c k)) π v =
      jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K) v *
        printedPreparedBranchPacketTest D h S π q v := by
  intros
  unfold printedPreparedBranchPacketRow printedPreparedBranchPacketTest
  dsimp only [JetLowFamily.jetValue]
  rw [mul_assoc]
  rfl

private theorem branchPacket_inputProduct_eq {r d : ℕ}
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (K : Fin (r + 2) → JetKernel chartCellFermi)
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hβ : S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0)
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → Position) :
    let A := S.val
    let e := printedPreparedBranchSlots S
    jetKernelOneStepInputProduct A.family (jetKernelOneStepMaskedInput A.family A.mask K)
        (fun k => ((β k, JetMultiIndex.zero), v k)) =
      ∏ i, (K i).value (2 * (degree i + 1))
        (fun k => (β (e ⟨i, k⟩), JetMultiIndex.zero)) (fun k => v (e ⟨i, k⟩)) := by
  intro A e
  unfold jetKernelOneStepInputProduct jetKernelOneStepMaskedInput
  apply Finset.prod_congr rfl
  intro i _
  have hl : (A.family.words i).length = 2 * (degree i + 1) := by
    simp only [A, S.val.length, S.property.1, Nat.mul_add, Nat.mul_one]
  have he (k : Fin (A.family.words i).length) :
      (A.family.words i).get k = e ⟨i, Fin.cast hl k⟩ := by
    change _ = (A.family.words i).get (Fin.cast hl.symm (Fin.cast hl k))
    rw [Fin.cast_cast, Fin.cast_eq_self]
  have hcolor (k : Fin (A.family.words i).length) :
      A.color i (Fin.cast (A.length i) k) =
        ((β (e ⟨i, Fin.cast hl k⟩)).val % 2 == 0) := by
    have H := congrFun hβ ⟨i, Fin.cast hl k⟩
    unfold PrintedPreparedBranchSector.originalBlack at H
    simpa only [A, e, Fin.cast_cast] using H
  have hm : A.mask i (fun k => (β ((A.family.words i).get k), JetMultiIndex.zero)) := by
    intro k
    change (β ((A.family.words i).get k)).val % 2 = 0 ↔
      A.color i (Fin.cast (A.length i) k) = true
    simp only [he, hcolor, beq_iff_eq]
  rw [ite_eq_left hm]
  simp only [he]
  exact value_cast_word (K i) hl
    (fun k => (β (e ⟨i, k⟩), JetMultiIndex.zero)) (fun k => v (e ⟨i, k⟩))

private theorem branchOccurrenceRow_eq_test {r j d l : ℕ}
    (D : InfraredShellData) (h : Hist j)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe l (2 * (d + 1)))
    (F : PlaneSlot degree → PlaneField)
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 2 → ℤ) :
    let A := S.val
    let e := printedPreparedBranchSlots S
    let T := Equiv.sigmaCongrRight σ
    printedPreparedBranchOccurrenceRow D h S σ π (β ∘ e ∘ T.symm) F q v =
      ((∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
        (A.family.wickSign * (Equiv.Perm.sign π : ℂ)) *
        printedPreparedBranchPacketTest D h S π q
          (fun k => ((β k, JetMultiIndex.zero), (v k 0, v k 1)))) *
      ∏ k, preparedParentSampledFastField D j (β k) (F (T (e.symm k))) (v k) := by
  dsimp only
  unfold printedPreparedBranchOccurrenceRow printedPreparedBranchPacketTest
  simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  ac_rfl

private theorem mixed_packetRow_eq_signedPoints_of_coefficients {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1))
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe l (2 * (d + 1)))
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hβ : S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0)
    (v : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 2 → ℤ) :
    let A := S.val
    let e := printedPreparedBranchSlots S
    let U := Fin (A.pairs + A.pairs + A.external)
    let P (i : Fin (r + 2)) :=
      PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1) × Position
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let chart (v : U → Fin 2 → ℤ) :=
      printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
        (fun k => preparedParentCellProbe D q (c k)) π
        (fun k => ((β k, JetMultiIndex.zero), (v k 0, v k 1)))
    let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
    let coeff (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (trees u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)))
    let point (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
        (p : ∀ i, P i) (v : U → Fin 2 → ℤ) :=
      let T := Equiv.sigmaCongrRight (fun i => (σ i).symm)
      weight * coeff p * printedPreparedBranchOccurrenceRow D h S (fun i => (σ i).symm) π (β ∘ e ∘ T.symm) (F p) q v
    A.family.wickSign * (Equiv.Perm.sign π : ℂ) * chart v =
      ∑ σ, ∑' p, point σ p v := by
  classical
  intro A e U P L c chart weight coeff F point
  let Perms := (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1)))
  let sign := A.family.wickSign * (Equiv.Perm.sign π : ℂ)
  let site (v : U → Fin 2 → ℤ) (k : U) : Position := (v k 0, v k 1)
  let row (v : U → Fin 2 → ℤ) (k : U) : JetLeg × Position := ((β k, JetMultiIndex.zero), site v k)
  let test (v : U → Fin 2 → ℤ) := printedPreparedBranchPacketTest D h S π q (row v)
  let α (i : Fin (r + 2)) (k : Fin (2 * (degree i + 1))) := β (e ⟨i, k⟩)
  let x (i : Fin (r + 2)) (k : Fin (2 * (degree i + 1))) := site v (e ⟨i, k⟩)
  let sample (σ : Perms) (i : Fin (r + 2)) (p : P i) :=
    (if (trees i).isLeft then 2 else 1) *
      printedPreparedUnpinnedPointRow D (j + 1)
        (fun j => branchPointLeg p.1.val (Fin.cast p.1.property.symm j))
        (α i ∘ σ i) p.1.val.2.coefficient
        (if (trees i).isLeft then chartCellDisplacement p.2 else p.2) (x i ∘ σ i)
  have hs (σ : Perms) (i : Fin (r + 2)) : Summable (sample σ i) := by
    suffices ∀ t : Unit ⊕ ShellTree j, Summable (fun p :
        PrintedPreparedChildSector a j s w z t (2 * degree i + 1) × Position =>
      (if t.isLeft then (2 : ℂ) else 1) * printedPreparedUnpinnedPointRow D (j + 1)
        (fun j => branchPointLeg p.1.val (Fin.cast p.1.property.symm j))
        (α i ∘ σ i) p.1.val.2.coefficient
        (if t.isLeft then chartCellDisplacement p.2 else p.2) (x i ∘ σ i))
      from this (trees i)
    intro t
    rcases t with _ | τ
    · have hf := (printedPreparedChildCoefficient_hasSum_unpinned D a j s
        hZ hD w z (.inl ()) (2 * degree i + 1)
        0 (α i ∘ σ i) (x i ∘ σ i)).summable.mul_left (2 : ℂ)
      simpa only [Sum.isLeft_inl, ite_true, zero_add] using hf
    · have hf := (printedPreparedInheritedChildCoefficient_hasSum_physical D a j s
        hZ hD w z τ (2 * degree i + 1)
        (α i ∘ σ i) (x i ∘ σ i)).summable
      simpa only [Sum.isLeft_inr, Bool.false_eq_true, ite_false, one_mul] using hf
  have he (σ : Perms) (p : ∀ i, P i) :
      point σ p v = ((∏ i, (Equiv.Perm.sign (σ i) : ℂ)) * sign * test v) *
        ∏ i, sample σ i (p i) := by
    let T := Equiv.sigmaCongrRight σ
    let E := T.trans e
    let f (u : PlaneSlot degree) :=
      preparedParentSampledFastField D (j + 1) (β (E u)) (F p u) (v (E u))
    have hprod : (∏ k : U,
        preparedParentSampledFastField D (j + 1) (β k) (F p (E.symm k)) (v k)) =
        ∏ u : PlaneSlot degree, f u := by
      apply Fintype.prod_equiv E.symm
      intro k
      simp only [f, Equiv.apply_symm_apply]
    have hf : (∏ u : PlaneSlot degree, f u) =
        ∏ i, ∏ k : Fin (2 * (degree i + 1)), f ⟨i, k⟩ :=
      Fintype.prod_sigma' (fun i k => f ⟨i, k⟩)
    have hsample : (∏ i, sample σ i (p i)) =
        weight * coeff p * ∏ u : PlaneSlot degree, f u := by
      rw [hf]
      simp only [sample, printedPreparedUnpinnedPointRow, Finset.prod_mul_distrib,
        weight, coeff, f, E, T, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
        α, x, site, Function.comp_apply]
      have hv (k : U) : ![v k 0, v k 1] = v k := by
        funext i
        fin_cases i <;> rfl
      simp only [hv, F, mul_assoc]
      rfl
    let τ : Perms := fun i => (σ i).symm
    have htest : point σ p v = (weight * coeff p) *
        (((∏ i, (Equiv.Perm.sign (σ i) : ℂ)) * sign * test v) *
        ∏ k : U, preparedParentSampledFastField D (j + 1) (β k) (F p (E.symm k)) (v k)) := by
      have H := branchOccurrenceRow_eq_test D h S τ π q (F p) β v
      dsimp only at H
      unfold point
      change (weight * coeff p) * printedPreparedBranchOccurrenceRow D h S τ π
        (β ∘ e ∘ (Equiv.sigmaCongrRight τ).symm) (F p) q v = _
      have he (k : U) : (Equiv.sigmaCongrRight τ) (e.symm k) = E.symm k := by
        simp only [E, T, τ, Equiv.symm_trans_apply, Equiv.sigmaCongrRight_symm]
      have hr : printedPreparedBranchOccurrenceRow D h S τ π
          (β ∘ e ∘ (Equiv.sigmaCongrRight τ).symm) (F p) q v =
          ((∏ i, (Equiv.Perm.sign (τ i) : ℂ)) * sign * test v) *
          ∏ k : U, preparedParentSampledFastField D (j + 1) (β k)
            (F p ((Equiv.sigmaCongrRight τ) (e.symm k))) (v k) := H
      simp only [hr, he, τ, Equiv.Perm.sign_symm]
    rw [htest, hprod, hsample]
    ac_rfl
  have hp (σ : Perms) : (∑' p, point σ p v) =
      ((∏ i, (Equiv.Perm.sign (σ i) : ℂ)) * sign * test v) *
        ∏ i, ∑' p : P i, sample σ i p := by
    rw [tsum_congr (he σ), tsum_mul_left]
    exact congrArg (_ * ·) (hasSum_ordered_product _ _ (fun i => (hs σ i).hasSum)).tsum_eq
  simp only [hp]
  have ht : chart v = jetKernelOneStepInputProduct A.family
      (jetKernelOneStepMaskedInput A.family A.mask L) (row v) * test v :=
    branchPacketRow_eq_test D h S π L q (row v)
  change sign * chart v = _
  rw [ht]
  have hi : jetKernelOneStepInputProduct A.family
      (jetKernelOneStepMaskedInput A.family A.mask L) (row v) =
      ∏ i, (L i).value (2 * (degree i + 1))
        (fun k => (α i k, JetMultiIndex.zero)) (x i) :=
    branchPacket_inputProduct_eq S L β hβ (site v)
  rw [hi]
  have hval := printedPreparedMixedChildProduct_eq_signed_points_of_coefficients D a s w z trees hFull degree α x
  change (∏ i, (L i).value (2 * (degree i + 1))
    (fun k => (α i k, JetMultiIndex.zero)) (x i)) =
    ∑ σ : Perms, (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      ∏ i, ∑' p : P i, sample σ i p at hval
  change sign * ((∏ i, (L i).value _ (fun k => (α i k, JetMultiIndex.zero)) (x i)) * test v) = _
  rw [hval, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => by ac_rfl

private theorem tsum_signedPointRows {I P X : Type*} [Fintype I]
    (c : ℂ) (chart : X → ℂ) (point : I → P → X → ℂ)
    (hs : ∀ i, Summable (fun y : P × X => ‖point i y.1 y.2‖))
    (hrow : ∀ x, c * chart x = ∑ i, ∑' p, point i p x) :
    c * (∑' x, chart x) = ∑ i, ∑' p, ∑' x, point i p x := by
  classical
  calc
    _ = ∑' x, c * chart x := tsum_mul_left.symm
    _ = ∑' x, ∑ i, ∑' p, point i p x := tsum_congr hrow
    _ = ∑ i, ∑' x, ∑' p, point i p x :=
      Summable.tsum_finsetSum fun i _ => by
        have h := (hs i).of_norm.prod_symm
        exact (h.hasSum.prod_fiberwise fun x => (h.prod_factor x).hasSum).summable
    _ = _ := Finset.sum_congr rfl fun i _ => Summable.tsum_comm (hs i).of_norm

/-- A fixed positive-shell mask and retained permutation applied to the sampled
children is the signed average of the original prepared point rows. The
point and lattice sums stay absolutely convergent for each input
permutation. -/
theorem printedPreparedMixed_sectorPacket_eq_signedPoints_of_coefficients_of_packet_le {r d j l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1)))
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hβ : S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0) :
    let A := S.val
    let e := printedPreparedBranchSlots S
    let U := Fin (A.pairs + A.pairs + A.external)
    let P (i : Fin (r + 2)) :=
      PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1) × Position
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let chart (v : U → Fin 2 → ℤ) :=
      printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
        (fun k => preparedParentCellProbe D q (c k)) π
        (fun k => ((β k, JetMultiIndex.zero), (v k 0, v k 1)))
    let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
    let coeff (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (trees u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)))
    let point (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
        (p : ∀ i, P i) (v : U → Fin 2 → ℤ) :=
      let T := Equiv.sigmaCongrRight (fun i => (σ i).symm)
      weight * coeff p * printedPreparedBranchOccurrenceRow D h S (fun i => (σ i).symm) π (β ∘ e ∘ T.symm) (F p) q v
    (∀ σ, Summable (fun y : (∀ i, P i) × (U → Fin 2 → ℤ) => ‖point σ y.1 y.2‖)) ∧
      A.family.wickSign * (Equiv.Perm.sign π : ℂ) * (∑' v, chart v) =
        ∑ σ, ∑' p, ∑' v, point σ p v := by
  classical
  intro A e U P L c chart weight coeff F point
  let Perms := (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1)))
  let sign := A.family.wickSign * (Equiv.Perm.sign π : ℂ)
  have H (σ : Perms) : Summable (fun y : (∀ i, P i) × (U → Fin 2 → ℤ) =>
      ‖point σ y.1 y.2‖) := by
    let T := Equiv.sigmaCongrRight (fun i => (σ i).symm)
    let α := β ∘ e ∘ T.symm
    have hm : S.originalBlack = fun u => (α (T u)).val % 2 == 0 := by
      simpa only [α, Function.comp_apply, Equiv.symm_apply_apply] using hβ
    exact (printedPreparedBranchOccurrence_hasSum_childCoefficients_of_packet_le D a s
      hZ hD w z h hz trees degree S (fun i => (σ i).symm) π α hm hjl q).1
  exact ⟨H, tsum_signedPointRows sign chart point H
    (mixed_packetRow_eq_signedPoints_of_coefficients D a s hZ hD w z h trees hFull S π q β hβ)⟩

/-- A fixed positive-shell mask and retained permutation applied to the sampled
children is the signed average of the original prepared point rows. The
point and lattice sums stay absolutely convergent for each input
permutation. -/
theorem printedPreparedMixed_sectorPacket_eq_signedPoints_of_coefficients {r d j : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i, 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (h : Hist (j + 1)) (hz : ‖KernelChart.z h‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hFull : ∀ i, PrintedPreparedSampledChildFullCoefficient D a j s w z (trees i))
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe (j + 2) (2 * (d + 1)))
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hβ : S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0) :
    let A := S.val
    let e := printedPreparedBranchSlots S
    let U := Fin (A.pairs + A.pairs + A.external)
    let P (i : Fin (r + 2)) :=
      PrintedPreparedChildSector a j s w z (trees i) (2 * degree i + 1) × Position
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a j s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let chart (v : U → Fin 2 → ℤ) :=
      printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
        (fun k => preparedParentCellProbe D q (c k)) π
        (fun k => ((β k, JetMultiIndex.zero), (v k 0, v k 1)))
    let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
    let coeff (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (trees u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)))
    let point (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
        (p : ∀ i, P i) (v : U → Fin 2 → ℤ) :=
      let T := Equiv.sigmaCongrRight (fun i => (σ i).symm)
      weight * coeff p * printedPreparedBranchOccurrenceRow D h S (fun i => (σ i).symm) π (β ∘ e ∘ T.symm) (F p) q v
    (∀ σ, Summable (fun y : (∀ i, P i) × (U → Fin 2 → ℤ) => ‖point σ y.1 y.2‖)) ∧
      A.family.wickSign * (Equiv.Perm.sign π : ℂ) * (∑' v, chart v) =
        ∑ σ, ∑' p, ∑' v, point σ p v :=
  printedPreparedMixed_sectorPacket_eq_signedPoints_of_coefficients_of_packet_le D a s hZ hD w z h hz
    trees hFull S π (Nat.le_succ _) q β hβ

/-- A fixed shell-one mask and retained permutation applied to the sampled
children is the signed average of the original prepared point rows. The
point and lattice sums stay absolutely convergent for each input
permutation. -/
theorem printedPreparedShellOne_sectorPacket_eq_signedPoints {r d : ℕ}
    (D : InfraredShellData) (a w z : ℝ) (h : Hist 1) (hz : ‖KernelChart.z h‖ < 1)
    (trees : Fin (r + 2) → Unit ⊕ ShellTree 0)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (π : Equiv.Perm (Fin S.val.external)) (q : Probe 2 (2 * (d + 1)))
    (β : Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 4)
    (hβ : S.originalBlack = fun u => (β (printedPreparedBranchSlots S u)).val % 2 == 0) :
    let s : ShellHistory 0 := fun _ => (bareCoordinate a, 0)
    let A := S.val
    let e := printedPreparedBranchSlots S
    let U := Fin (A.pairs + A.pairs + A.external)
    let P (i : Fin (r + 2)) :=
      PrintedPreparedChildSector a 0 s w z (trees i) (2 * degree i + 1) × Position
    let L (i : Fin (r + 2)) := printedPreparedSampledChildKernel D a 0 s w z (trees i)
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let chart (v : U → Fin 2 → ℤ) :=
      printedPreparedBranchPacketRow ((chartTwoStartUnitCandidate D).pair h) L A
        (fun k => preparedParentCellProbe D q (c k)) π
        (fun k => ((β k, JetMultiIndex.zero), (v k 0, v k 1)))
    let weight : ℂ := ∏ i, if (trees i).isLeft then 2 else 1
    let coeff (p : ∀ i, P i) : ℂ := ∏ i, (p i).1.val.2.coefficient
    let F (p : ∀ i, P i) (u : PlaneSlot degree) :=
      printedFieldTranslate
        (if (trees u.1).isLeft then chartCellDisplacement (p u.1).2 else (p u.1).2)
        (planeFieldAt (branchPointLeg (p u.1).1.val (Fin.cast (p u.1).1.property.symm u.2)))
    let point (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
        (p : ∀ i, P i) (v : U → Fin 2 → ℤ) :=
      let T := Equiv.sigmaCongrRight (fun i => (σ i).symm)
      weight * coeff p * printedPreparedBranchOccurrenceRow D h S (fun i => (σ i).symm) π (β ∘ e ∘ T.symm) (F p) q v
    (∀ σ, Summable (fun y : (∀ i, P i) × (U → Fin 2 → ℤ) => ‖point σ y.1 y.2‖)) ∧
      A.family.wickSign * (Equiv.Perm.sign π : ℂ) * (∑' v, chart v) =
        ∑ σ, ∑' p, ∑' v, point σ p v := by
  intro s A e U P L c chart weight coeff F point
  exact printedPreparedMixed_sectorPacket_eq_signedPoints_of_coefficients D a s
    (by simp [s]) (by simp [s, dressingDefined]) w z h hz trees
    (fun i => printedPreparedSampledTopChild_fullCoefficient D a w z (trees i)) S π q β hβ

end TiltedIsing.Impl.Reference.GMT17Printed
