-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSignedRow
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChartRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import TiltedIsing.Impl.RG.TruncatedExpectationEmpty
import Mathlib.Tactic

/-! # One sampled row on the complete chart occurrence tuple -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

private theorem preparedParentCellAnchor_zero :
    preparedParentCellAnchorEquiv (0, 0) = 0 := by
  change chartCellSite 0 0 = 0
  simp [chartCellSite, chartCellDisplacement]

private theorem sampledRetainedAtZero_eq_fastField_mul_packet
    (D : InfraredShellData) (j : ℕ) {l n : ℕ} (q : Probe l n)
    (i : Fin n) (α : Fin 4) (F : PlaneField) (x : Fin 2 → ℤ) :
    preparedParentSampledRetainedComponentValue D j q i α F 0 0 x =
      preparedParentSampledFastField D j α F x *
        (preparedParentCellProbe D q).jetValue i (α, JetMultiIndex.zero) (x 0, x 1) := by
  classical
  unfold preparedParentSampledRetainedComponentValue preparedParentSampledFastField
  simp only [preparedParentCellAnchor_zero, preparedParentAnchorCharge, ite_true,
    Equiv.Perm.one_apply, add_zero, JetLowFamily.jetValue, JetLowFunction.jet_zero]
  have hphase (γ : Fin 4) : fermiPhase γ 0 = 1 := by simp [fermiPhase, positionCharacter]
  simp only [hphase, one_mul, preparedParentCellProbe]
  by_cases hq : α = q.color i
  · subst α
    simp only [ite_true, one_mul, Finsupp.sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v _
    ring
  · simp [hq, Ne.symm hq, Finsupp.sum, preparedParentCellPacket,
      JetLowFunction.ofSmoothDensity, preparedParentCellDensity, JetLowFunction.value,
      VectorFourier.fourierIntegral]

private def splitOccurrencePositions (m n : ℕ) (X : Type*) :
    (Fin (m + m + n) → X) ≃ ((Fin m → X) × (Fin m → X)) × (Fin n → X) :=
  ((Equiv.arrowCongr' finSumFinEquiv.symm (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    ((((Equiv.arrowCongr' finSumFinEquiv.symm (Equiv.refl X)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _))).prodCongr (Equiv.refl _))

/-- The fully sampled signed row on chart positions of a tuple of
prepared words. The test uses the normalized cell packet and the row
displays exactly one sampling factor for each original field. -/
@[expose] noncomputable def printedPreparedBranchOccurrenceRow {r j d l : ℕ}
    (D : InfraredShellData) (h : Hist j)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (α : PlaneSlot degree → Fin 4)
    (F : PlaneSlot degree → PlaneField) (q : Probe l (2 * (d + 1))) :
    (Fin (S.val.pairs + S.val.pairs + S.val.external) → Fin 2 → ℤ) → ℂ :=
  let A := S.val
  let T := Equiv.sigmaCongrRight σ
  let e := printedPreparedBranchSlots S
  let g := ((chartTwoStartUnitCandidate D).pair h).value
  let φ := preparedParentCellProbe D q
  let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
    finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
  let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
    A.family.wickSign * (Equiv.Perm.sign π : ℂ)
  let U := Fin (A.pairs + A.pairs + A.external)
  let slot (k : U) := T (e.symm k)
  let label (k : U) : JetLeg := (α (slot k), JetMultiIndex.zero)
  fun v : U → Fin 2 → ℤ =>
    let site (k : U) : Position := (v k 0, v k 1)
    sign * (∏ k, preparedParentSampledFastField D j (α (slot k)) (F (slot k)) (v k)) *
      gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
        (jetKernelOneStepCovariance g
          (fun k => (label (Fin.castAdd A.external k), site (Fin.castAdd A.external k)))) *
      ∏ k, φ.jetValue (c (π k)) (label (Fin.natAdd (A.pairs + A.pairs) k))
        (site (Fin.natAdd (A.pairs + A.pairs) k))

/-- Each original prepared occurrence supplies exactly one sampled field
in the chart row. The retained entries supply the same fields as the
fast entries together with the chart packet, and its permutation acts
only on the packet order. The row is in the coordinates of the complete
canonical tuple used by `printedPreparedBranchPacketRow`. -/
theorem printedPreparedBranch_selected_hasSum_completeOccurrenceRow_of_radius_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external))
    (α : PlaneSlot degree → Fin 4) (F : PlaneSlot degree → PlaneField)
    (hmask : S.originalBlack = fun v => (α (Equiv.sigmaCongrRight σ v)).val % 2 == 0)
    (hR : chartCellSamplingRadius D l ≤ chartCellSamplingRadius D j)
    (q : Probe l (2 * (d + 1))) :
    let A := S.val
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum (r + 2) d := ⟨degree, R, fun _ => (0, 0)⟩
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let φ := preparedParentCellProbe D q
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let U := Fin (A.pairs + A.pairs + A.external)
    let slot (k : U) := T (e.symm k)
    let label (k : U) : JetLeg := (α (slot k), JetMultiIndex.zero)
    HasSum (printedPreparedBranchOccurrenceRow D h S σ π α F q)
      (preparedParentChargeFastWeight P j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentChargeComponent (α (R i)) (F (R i)))) := by
  classical
  intro A T e R P g φ c sign U slot label
  unfold printedPreparedBranchOccurrenceRow
  by_cases hp : 0 < A.pairs
  swap
  · have he : A.pairs = 0 := Nat.eq_zero_of_not_pos hp
    obtain ⟨hf, _, _⟩ := printedPreparedBranch_fastOrdering S σ π
    change (planeInternalSlots P).length = A.pairs + A.pairs at hf
    have hlen : (planeInternalSlots P).length = 0 := by simpa only [he, add_zero] using hf
    have hEmpty : (planeInternalSlots P).isEmpty = true :=
      List.isEmpty_iff_length_eq_zero.mpr hlen
    have hFast : preparedParentChargeFastWeight P j (KernelChart.z h) α F = 0 := by
      unfold preparedParentChargeFastWeight
      dsimp only
      exact ite_eq_left hEmpty
    let nontrivialVertices : Nontrivial (Fin (r + 2)) :=
      Fin.nontrivial_iff_two_le.mpr (by omega)
    have hMoment (M : Matrix (Fin S.val.pairs) (Fin S.val.pairs) ℂ) :
        gaussianReplicaConnectedMoment S.val.family.blackVertex S.val.family.whiteVertex M = 0 := by
      have hImpossible (i : Fin S.val.pairs) : False :=
        (Nat.not_lt_zero i.val) ((show S.val.pairs = 0 from he) ▸ i.isLt)
      exact gaussianReplicaConnectedMoment_eq_zero_of_empty_vertex _ _ _ 0
        (fun i => (hImpossible i).elim) (fun i => (hImpossible i).elim)
    rw [hFast, zero_mul]
    refine (hasSum_zero : HasSum (fun _ : U → Fin 2 → ℤ => (0 : ℂ)) 0).congr_fun fun v => ?_
    let M := jetKernelOneStepCovariance g
      (fun k => (label (Fin.castAdd A.external k),
        (v (Fin.castAdd A.external k) 0, v (Fin.castAdd A.external k) 1)))
    change _ * gaussianReplicaConnectedMoment S.val.family.blackVertex S.val.family.whiteVertex M *
      _ = 0
    rw [hMoment M, mul_zero, zero_mul]
  let split := splitOccurrencePositions A.pairs A.external (Fin 2 → ℤ)
  have hs := printedPreparedBranch_selected_hasSum_in_chartOrder_of_radius_le D hj h hz S σ π hp α F hmask hR q 0 0
  simp only [preparedParentCellAnchor_zero] at hs
  refine ((split.hasSum_iff).mpr hs).congr_fun fun v => ?_
  have hret (k : Fin A.external) : R (c (π k)) = slot (Fin.natAdd (A.pairs + A.pairs) k) := by
    change T (e.symm (Fin.natAdd (A.pairs + A.pairs) (π.symm (c.symm (c (π k)))))) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hsplitBlack (k : Fin A.pairs) :
      (split v).1.1 k = v (Fin.castAdd A.external (Fin.castAdd A.pairs k)) := by
    simp [split, splitOccurrencePositions, Equiv.arrowCongr', Equiv.arrowCongr]
  have hsplitWhite (k : Fin A.pairs) :
      (split v).1.2 k = v (Fin.castAdd A.external (Fin.natAdd A.pairs k)) := by
    simp [split, splitOccurrencePositions, Equiv.arrowCongr', Equiv.arrowCongr]
  have hsplitRetained (k : Fin A.external) :
      (split v).2 k = v (Fin.natAdd (A.pairs + A.pairs) k) := by
    simp [split, splitOccurrencePositions, Equiv.arrowCongr', Equiv.arrowCongr]
  have hg : (chartCellCandidate D).pair h = (chartTwoStartUnitCandidate D).pair h := rfl
  let M := jetKernelOneStepCovariance g
    (fun k => (label (Fin.castAdd A.external k),
      (v (Fin.castAdd A.external k) 0, v (Fin.castAdd A.external k) 1)))
  let M' := Matrix.of fun (i l : Fin A.pairs) => ((chartTwoStartUnitCandidate D).pair h).value
    (label (Fin.castAdd A.external (Fin.castAdd A.pairs i)),
      ((split v).1.1 i 0, (split v).1.1 i 1))
    (label (Fin.castAdd A.external (Fin.natAdd A.pairs l)),
      ((split v).1.2 l 0, (split v).1.2 l 1))
  have hM : M' = M := by
    ext i l
    simp only [M', Matrix.of_apply, hsplitBlack, hsplitWhite, M, jetKernelOneStepCovariance, g]
  dsimp only [R, T, c] at hret
  simp only [Function.comp_apply, hsplitBlack, hsplitWhite, hsplitRetained, hg, hret,
    sampledRetainedAtZero_eq_fastField_mul_packet, Finset.prod_mul_distrib]
  rw [Fin.prod_univ_add (a := A.pairs + A.pairs) (b := A.external),
    Fin.prod_univ_add (a := A.pairs) (b := A.pairs)]
  let sample (k : U) := preparedParentSampledFastField D j (α (slot k)) (F (slot k)) (v k)
  let left := ∏ i : Fin A.pairs, sample (Fin.castAdd A.external (Fin.castAdd A.pairs i))
  let right := ∏ i : Fin A.pairs, sample (Fin.castAdd A.external (Fin.natAdd A.pairs i))
  let retained := ∏ i : Fin A.external, sample (Fin.natAdd (A.pairs + A.pairs) i)
  let packet := ∏ i : Fin A.external,
    φ.jetValue (c (π i)) (label (Fin.natAdd (A.pairs + A.pairs) i))
      (v (Fin.natAdd (A.pairs + A.pairs) i) 0, v (Fin.natAdd (A.pairs + A.pairs) i) 1)
  let moment := gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
  change sign * ((left * right) * retained) * moment M * packet =
    (sign * ((left * right) * moment M')) * (retained * packet)
  rw [hM]
  ring

/-- Each original prepared occurrence supplies exactly one sampled field
in the chart row. The retained entries supply the same fields as the
fast entries together with the chart packet, and its permutation acts
only on the packet order. The row is in the coordinates of the complete
canonical tuple used by `printedPreparedBranchPacketRow`. -/
theorem printedPreparedBranch_selected_hasSum_completeOccurrenceRow {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external))
    (α : PlaneSlot degree → Fin 4) (F : PlaneSlot degree → PlaneField)
    (hmask : S.originalBlack = fun v => (α (Equiv.sigmaCongrRight σ v)).val % 2 == 0)
    (q : Probe (j + 1) (2 * (d + 1))) :
    let A := S.val
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum (r + 2) d := ⟨degree, R, fun _ => (0, 0)⟩
    let g := ((chartTwoStartUnitCandidate D).pair h).value
    let φ := preparedParentCellProbe D q
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let U := Fin (A.pairs + A.pairs + A.external)
    let slot (k : U) := T (e.symm k)
    let label (k : U) : JetLeg := (α (slot k), JetMultiIndex.zero)
    HasSum (printedPreparedBranchOccurrenceRow D h S σ π α F q)
      (preparedParentChargeFastWeight P j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i
          (preparedParentChargeComponent (α (R i)) (F (R i)))) :=
  printedPreparedBranch_selected_hasSum_completeOccurrenceRow_of_radius_le D hj h hz S σ π α F hmask
    (preparedParent_samplingRadius_succ_le D j) q

end TiltedIsing.Impl.Reference.GMT17Printed
