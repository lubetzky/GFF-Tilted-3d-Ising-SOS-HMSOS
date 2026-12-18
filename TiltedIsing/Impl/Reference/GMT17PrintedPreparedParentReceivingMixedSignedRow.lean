-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedDatumOrder
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledSlots
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedSampledSlots
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import Mathlib.Tactic

/-! # Signed sampling in the canonical occurrence order -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.Grassmann

/-- The sampled row for one prepared word at each child, in the chart's
two fast blocks and ordered retained block. The relative sign includes
the exterior alternation of the input words and of the retained packet.
The fast matrix uses the original owners in each connected replica. -/
theorem printedPreparedBranch_selected_hasSum_in_chartOrder_of_radius_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (hp : 0 < S.val.pairs)
    (α : PlaneSlot degree → Fin 4) (F : PlaneSlot degree → PlaneField)
    (hmask : S.originalBlack = fun v => (α (Equiv.sigmaCongrRight σ v)).val % 2 == 0)
    (hR : chartCellSamplingRadius D l ≤ chartCellSamplingRadius D j)
    (q : Probe l (2 * (d + 1))) (b₀ : Fin 2) (u₀ : Position) :
    let A := S.val
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum (r + 2) d := ⟨degree, R, fun _ => (0, 0)⟩
    let b (i : Fin A.pairs) := T (e.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i)))
    let w (i : Fin A.pairs) := T (e.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i)))
    let X := Fin 2 → ℤ
    let g := ((chartCellCandidate D).pair h).value
    let B (i : Fin A.pairs) := preparedParentSampledFastField D j (α (b i)) (F (b i))
    let W (i : Fin A.pairs) := preparedParentSampledFastField D j (α (w i)) (F (w i))
    let L (i l : Fin A.pairs) (x y : X) :=
      g ((α (b i), JetMultiIndex.zero), (x 0, x 1))
        ((α (w l), JetMultiIndex.zero), (y 0, y 1))
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let t := preparedParentCellAnchorEquiv (b₀, u₀)
    HasSum (fun v : ((Fin A.pairs → X) × (Fin A.pairs → X)) × (Fin A.external → X) =>
      sign * (((∏ i, B i (v.1.1 i)) * ∏ l, W l (v.1.2 l)) *
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (Matrix.of fun i l => L i l (v.1.1 i) (v.1.2 l))) *
        ∏ k, preparedParentSampledRetainedComponentValue D j q (c (π k))
          (α (R (c (π k)))) (F (R (c (π k)))) b₀ u₀ (v.2 k))
      (preparedParentChargeFastWeight P j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q t i
          (preparedParentChargeComponent (α (R i)) (F (R i)))) := by
  classical
  intro A T e R P b w X g B W L c sign t
  let fast := planeInternalSlots P
  let z := KernelChart.z h
  let C := chartNativeFourierLine j z
  let G (u : PlaneSlot degree) := preparedParentChargeComponent (α u) (F u)
  have hParity := S.originalBlack_fast
  have hb (i : Fin A.pairs) : (α (b i)).val % 2 = 0 :=
    beq_iff_eq.mp ((congrFun hmask _).symm.trans (hParity.1 i))
  have hw (i : Fin A.pairs) : (α (w i)).val % 2 = 1 := by
    have he : ((α (w i)).val % 2 == 0) = false :=
      (congrFun hmask _).symm.trans (hParity.2 i)
    have hn : (α (w i)).val % 2 ≠ 0 := by
      intro hn
      simp [hn] at he
    omega
  obtain ⟨hf, τ, hτ⟩ := printedPreparedBranch_fastOrdering S σ π
  have hOrder : List.ofFn (fast.get ∘ τ) = List.ofFn b ++ List.ofFn w := by
    rw [List.ofFn_congr hf (fast.get ∘ τ)]
    have he : (fun k : Fin (A.pairs + A.pairs) => (fast.get ∘ τ) (Fin.cast hf.symm k)) =
        (fun k => T (e.symm (Fin.castAdd A.external k))) := funext fun k => (hτ k).symm
    rw [he, List.ofFn_add]
    rfl
  change 0 < A.pairs at hp
  have hn : (planeInternalSlots P).isEmpty = false := by
    have hlen : 0 < (planeInternalSlots P).length := hf.symm ▸ (by omega : 0 < A.pairs + A.pairs)
    revert hlen
    cases planeInternalSlots P <;> simp
  have hFastSign := printedPreparedBranch_wickSign_transport S σ π R hf τ (fun _ => rfl) hτ
  have hFast : preparedParentChargeFastWeight P j z α F =
      sign * gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w)
        (Matrix.of fun i l => preparedParentSampledFastEntry D h (α (b i)) (α (w l))
          (F (b i)) (F (w l))) := by
    have hpf := preparedParentChargeFastWeight_eq_pfaffian P j z hz α F
    simp only [hn, Bool.false_eq_true, ite_false] at hpf
    rw [hpf]
    change planeExternalSign P * planeGroupedConnectedPfaffian C Sigma.fst fast G = _
    have hskew (u v : PlaneSlot degree) :
        planeFieldCovariance C (G u) (G v) = -planeFieldCovariance C (G v) (G u) :=
      preparedParentFoldedFieldCovariance_skew j z hz _ _
    have hBB (i l : Fin A.pairs) : planeFieldCovariance C (G (b i)) (G (b l)) = 0 :=
      preparedParentChargeComponent_pairing_eq_zero_of_same_parity j z hz _ _
        ((hb i).trans (hb l).symm) _ _
    rw [preparedParent_groupedPfaffian_eq_replica_of_reorder C Sigma.fst fast G b w τ
      hOrder hskew hBB]
    have hMatrix :
        (Matrix.of fun i l => planeFieldCovariance C (G (b i)) (G (w l))) =
        (Matrix.of fun i l => preparedParentSampledFastEntry D h (α (b i)) (α (w l))
          (F (b i)) (F (w l))) := by
      ext i l
      exact (preparedParentChargeFastEntry_hasSum D hj h hz
        (α (b i)) (α (w l)) (hb i) (hw l) (F (b i)) (F (w l))).tsum_eq.symm
    rw [hMatrix, ← mul_assoc (planeExternalSign P)]
    exact congrArg (· * _) ((mul_assoc (planeExternalSign P) _ _).symm.trans hFastSign.symm)
  have hOwner (k : Fin (A.pairs + A.pairs + A.external)) :
      A.family.owner k = (T (e.symm k)).1 := by
    have hh := S.owner_slot (e.symm k).1 (e.symm k).2
    change A.family.owner (e (e.symm k)) = (e.symm k).1 at hh
    rwa [Equiv.apply_symm_apply] at hh
  have hB : A.family.blackVertex = Sigma.fst ∘ b := funext fun i => hOwner _
  have hW : A.family.whiteVertex = Sigma.fst ∘ w := funext fun i => hOwner _
  let fastRow (v : (Fin A.pairs → X) × (Fin A.pairs → X)) :=
    sign * (((∏ i, B i (v.1 i)) * ∏ l, W l (v.2 l)) *
      gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
        (Matrix.of fun i l => L i l (v.1 i) (v.2 l)))
  have hfSum : HasSum fastRow (preparedParentChargeFastWeight P j z α F) := by
    rw [hFast]
    refine ((preparedParentSampledReplica_hasSum D hj h hz (Sigma.fst ∘ b) (Sigma.fst ∘ w)
      (α ∘ b) (α ∘ w) (F ∘ b) (F ∘ w) hb hw).mul_left sign).congr_fun fun v => ?_
    change sign * (((∏ i, B i (v.1 i)) * ∏ l, W l (v.2 l)) *
      gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex _) =
      sign * (((∏ i, B i (v.1 i)) * ∏ l, W l (v.2 l)) *
      gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ w) _)
    rw [hB, hW]
    rfl
  let slow (i : Fin (2 * (d + 1))) := preparedParentRestoredCellFieldTest D q t i
    (preparedParentChargeComponent (α (R i)) (F (R i)))
  let value (k : Fin A.external) := slow ((π.trans c) k)
  let sample (k : Fin A.external) := preparedParentSampledRetainedComponentValue D j
    q (c (π k)) (α (R (c (π k)))) (F (R (c (π k)))) b₀ u₀
  have hValue : (∏ k, value k) = ∏ i, slow i := (π.trans c).prod_comp slow
  rw [← hValue]
  exact hasSum_fast_mul_retained fastRow sample _ value hfSum (fun k =>
    preparedParentRetainedComponent_hasSum_of_radius_le D j hR q (c (π k)) (α (R (c (π k))))
      (F (R (c (π k)))) b₀ u₀)

/-- The sampled row for one prepared word at each child, in the chart's
two fast blocks and ordered retained block. The relative sign includes
the exterior alternation of the input words and of the retained packet.
The fast matrix uses the original owners in each connected replica. -/
theorem printedPreparedBranch_selected_hasSum_in_chartOrder {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    {degree : Fin (r + 2) → ℕ} (S : PrintedPreparedBranchSector degree d)
    (σ : (i : Fin (r + 2)) → Equiv.Perm (Fin (2 * (degree i + 1))))
    (π : Equiv.Perm (Fin S.val.external)) (hp : 0 < S.val.pairs)
    (α : PlaneSlot degree → Fin 4) (F : PlaneSlot degree → PlaneField)
    (hmask : S.originalBlack = fun v => (α (Equiv.sigmaCongrRight σ v)).val % 2 == 0)
    (q : Probe (j + 1) (2 * (d + 1))) (b₀ : Fin 2) (u₀ : Position) :
    let A := S.val
    let T := Equiv.sigmaCongrRight σ
    let e := printedPreparedBranchSlots S
    let R := (S.retainedEmbedding π).trans T.toEmbedding
    let P : PlaneWickDatum (r + 2) d := ⟨degree, R, fun _ => (0, 0)⟩
    let b (i : Fin A.pairs) := T (e.symm (Fin.castAdd A.external (Fin.castAdd A.pairs i)))
    let w (i : Fin A.pairs) := T (e.symm (Fin.castAdd A.external (Fin.natAdd A.pairs i)))
    let X := Fin 2 → ℤ
    let g := ((chartCellCandidate D).pair h).value
    let B (i : Fin A.pairs) := preparedParentSampledFastField D j (α (b i)) (F (b i))
    let W (i : Fin A.pairs) := preparedParentSampledFastField D j (α (w i)) (F (w i))
    let L (i l : Fin A.pairs) (x y : X) :=
      g ((α (b i), JetMultiIndex.zero), (x 0, x 1))
        ((α (w l), JetMultiIndex.zero), (y 0, y 1))
    let c : Fin A.external ≃ Fin (2 * (d + 1)) :=
      finCongr (S.property.2.trans (by rw [Nat.mul_add, Nat.mul_one]))
    let sign := (∏ i, (Equiv.Perm.sign (σ i) : ℂ)) *
      A.family.wickSign * (Equiv.Perm.sign π : ℂ)
    let t := preparedParentCellAnchorEquiv (b₀, u₀)
    HasSum (fun v : ((Fin A.pairs → X) × (Fin A.pairs → X)) × (Fin A.external → X) =>
      sign * (((∏ i, B i (v.1.1 i)) * ∏ l, W l (v.1.2 l)) *
        gaussianReplicaConnectedMoment A.family.blackVertex A.family.whiteVertex
          (Matrix.of fun i l => L i l (v.1.1 i) (v.1.2 l))) *
        ∏ k, preparedParentSampledRetainedComponentValue D j q (c (π k))
          (α (R (c (π k)))) (F (R (c (π k)))) b₀ u₀ (v.2 k))
      (preparedParentChargeFastWeight P j (KernelChart.z h) α F *
        ∏ i, preparedParentRestoredCellFieldTest D q t i
          (preparedParentChargeComponent (α (R i)) (F (R i)))) :=
  printedPreparedBranch_selected_hasSum_in_chartOrder_of_radius_le D hj h hz S σ π hp α F hmask
    (preparedParent_samplingRadius_succ_le D j) q b₀ u₀

end TiltedIsing.Impl.Reference.GMT17Printed
