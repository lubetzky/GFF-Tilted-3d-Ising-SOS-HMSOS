-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedTopPlacementSum
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOutputOrder
import Mathlib.Tactic

/-! # Physical anchors of the printed unary fast term -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem bareUnary_groupedPfaffian_eq {ι : Type*} (fast : List ι)
    (x : ι → Position) (owner : ι → Fin 1) :
    planeGroupedConnectedPfaffian (dressedLine 0 0) owner fast (bareFieldAt ∘ x) =
      planePfaffian (fun i j => planeTopPhysicalLine (x i - x j)) fast.length fast := by
  classical
  let P : Finpartition (Finset.univ : Finset (Fin 1)) := Finpartition.indiscrete (by simp)
  have h : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 1)))) = {P} := by
    ext Q
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact finOne_partition_eq Q
  have hp (i : Fin 1) : P.part i = Finset.univ := indiscrete_part Finset.univ_nonempty.ne_empty i
  have hc : P.parts.card = 1 := by simp [P, Finpartition.indiscrete]
  unfold planeGroupedConnectedPfaffian
  rw [h, Finset.sum_singleton, hc]
  simp only [hp, ite_true, Function.comp_apply, covariance_bareFieldAt,
    Nat.reduceSub, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]

/-- The coefficient of one ordered retained embedding of a bare unary
contour. The fast list is in the printed order, before any colour
permutation. A purely slow word is excluded from the fast symbol. -/
@[expose] noncomputable def printedPreparedBareUnaryFastWeight (e : BareEndpoint) (d : ℕ)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) : ℂ :=
  let D : PlaneWickDatum 1 d := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D *
      planePfaffian (fun i j => planeTopPhysicalLine (e.sites i.2 - e.sites j.2))
        fast.length fast

private theorem printedBareUnaryTopSymbol (a : ℝ) (e : BareEndpoint) (d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ k =
      (e.activity a * printedPreparedFibreFactor (2 * (d + 1))) *
        ∑ R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree),
          printedPreparedBareUnaryFastWeight e d R *
            wordSymbol (fun i => bareFieldAt (e.sites (R i).2)) γ k := by
  classical
  unfold topPlacementFastSymbol
  rw [show Nat.factorial (0 + 1) = 1 from rfl]
  rw [show (∏ _ : Fin (0 + 1), e.activity a) = e.activity a from Fin.prod_univ_one _]
  simp only [Nat.cast_one, inv_one, one_mul, printedPreparedFibreFactor, mul_comm (e.activity a)]
  refine congrArg ((((2 * (d + 1)).factorial : ℂ)⁻¹ * e.activity a) * ·) ?_
  refine Finset.sum_congr rfl fun R _ => ?_
  let degree : Fin 1 → ℕ := fun _ => e.degree
  let site (i : PlaneSlot degree) := e.sites i.2
  let V : PlaneWickDatum 1 d := ⟨degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots V
  have h (i : Fin 1) :
      Fin.cases (motive := fun _ : Fin 1 => Position) (0 : Position)
        (fun i : Fin 0 => Fin.elim0 i) i = 0 := by
    rw [Fin.eq_zero i]
    rfl
  have hf : (fun i : PlaneSlot degree =>
      bareFieldAt (Fin.cases (motive := fun _ : Fin 1 => Position) 0
        (fun j : Fin 0 => Fin.elim0 j) i.1 + e.sites i.2)) = bareFieldAt ∘ site := by
    funext i
    rw [h, zero_add]
    rfl
  rw [hf]
  let W := wordSymbol (bareFieldAt ∘ site ∘ R) γ k
  let P := planePfaffian (fun i j => planeTopPhysicalLine (site i - site j)) fast.length fast
  change (if fast.isEmpty then 0 else planeExternalSign V *
      planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (bareFieldAt ∘ site) * W) =
    (if fast.isEmpty then 0 else planeExternalSign V * P) * W
  rw [bareUnary_groupedPfaffian_eq fast site (Sigma.fst : PlaneSlot degree → Fin 1)]
  split_ifs <;> first | rfl | rw [zero_mul]

/-- The printed unary fast symbol has an absolutely summable signed
physical-anchor evaluation. The retained determinant and the physical
Pfaffian use the same sites as the original bare contour. -/
theorem printedPreparedBare_unaryTopFast_hasSum_anchors (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      (Matrix.of fun i k : Fin N =>
        let x := e.sites (R i).2 + t
        chartConstantSiteVector x (q.color k) *
          packetAt (q.packet k) (x - chartCellSite (q.color k) 0)).det
    HasSum (fun t : Position => (e.activity a * printedPreparedFibreFactor N) *
      ∑ R, printedPreparedBareUnaryFastWeight e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ)) := by
  classical
  intro N H
  let I := Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
  let F (R : I) (i : Fin N) := bareFieldAt (e.sites (R i).2)
  let c := e.activity a * printedPreparedFibreFactor N
  let A (R : I) := printedPreparedBareUnaryFastWeight e d R
  have hp (γ : Fin N → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ) =
      c * ∑ R : I, A R * torusPairing (preparedParentChargeProbe q γ) (wordSymbol (F R) γ) := by
    have hSymbol : topPlacementFastSymbol a (fun _ : Fin 1 => e)
        (fun i : Fin 0 => Fin.elim0 i) d γ =
        fun k => c * ∑ R : I, A R * wordSymbol (F R) γ k :=
      funext (printedBareUnaryTopSymbol a e d γ)
    rw [hSymbol]
    change torusPairing (preparedParentChargeProbe q γ)
      (fun k => c * ∑ R : I, A R * wordSymbol (F R) γ k) = _
    rw [torusPairing_const_mul, torusPairing_finset_sum _ _ _
      (fun R _ => (continuous_wordSymbol (F R) γ).const_mul (A R))]
    refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
    exact torusPairing_const_mul (n := 2 * d + 1)
      (preparedParentChargeProbe q γ) (A R) (wordSymbol (F R) γ)
  have hs (R : I) (γ : Fin N → Fin 4) := preparedParent_wordTest_hasSum_anchors
    (preparedParentChargeProbe q γ) (F R)
  have hc (γ : Fin N → Fin 4) := (hasSum_sum (s := Finset.univ)
    (fun R _ => (hs R γ).mul_left (A R))).mul_left c
  simp_rw [hp]
  refine (hasSum_sum (s := Finset.univ) (fun γ _ => hc γ)).congr_fun fun t => ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
  rw [← Finset.mul_sum]
  change A R * H R t = A R * _
  apply congrArg (A R * ·)
  have h := preparedParent_wordTest_chargeSum D le_rfl q (F R) t
  exact (congrArg Matrix.det (by
    ext i k
    exact (printedPreparedBareField_chargePacket D le_rfl q k (e.sites (R i).2) t).symm)).trans h.symm

private theorem bareUnaryFastWeight_permute (e : BareEndpoint) (d : ℕ)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree))
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    printedPreparedBareUnaryFastWeight e d (σ.toEmbedding.trans R) =
      (Equiv.Perm.sign σ : ℂ) * printedPreparedBareUnaryFastWeight e d R := by
  let A : PlaneWickDatum 1 d := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let B := planeWickDatumPermuteOutput A σ
  let W (l : List (PlaneSlot (fun _ : Fin 1 => e.degree))) :=
    planePfaffian (fun i j => planeTopPhysicalLine (e.sites i.2 - e.sites j.2)) l.length l
  change (if (planeInternalSlots B).isEmpty then 0 else planeExternalSign B * W (planeInternalSlots B)) =
    (Equiv.Perm.sign σ : ℂ) *
      (if (planeInternalSlots A).isEmpty then 0 else planeExternalSign A * W (planeInternalSlots A))
  have hList : planeInternalSlots B = planeInternalSlots A := planeInternalSlots_permute_output A σ
  have hSign : planeExternalSign B = (Equiv.Perm.sign σ : ℂ) * planeExternalSign A :=
    planeExternalSign_permute_output A σ
  rw [hList, hSign]
  split_ifs <;> simp only [mul_zero, mul_assoc]

/-- The retained factorial in the printed top symbol pays for the retained
permutations in the determinant. Each surviving ordered embedding then
carries one external packet product and its original signed Pfaffian. -/
theorem printedPreparedBare_unaryTopFast_hasSum_ordered (D : InfraredShellData)
    (a : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 1 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      ∏ i : Fin N, chartConstantSiteVector (e.sites (R i).2 + t) (q.color i) *
        packetAt (q.packet i) (e.sites (R i).2 + t - chartCellSite (q.color i) 0)
    HasSum (fun t : Position => e.activity a * ∑ R, printedPreparedBareUnaryFastWeight e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        (topPlacementFastSymbol a (fun _ : Fin 1 => e) (fun i : Fin 0 => Fin.elim0 i) d γ)) := by
  classical
  intro N H
  let I := Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
  let A (R : I) := printedPreparedBareUnaryFastWeight e d R
  refine (printedPreparedBare_unaryTopFast_hasSum_anchors D a e d q).congr_fun fun t => ?_
  let M (R : I) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
    let x := e.sites (R i).2 + t
    chartConstantSiteVector x (q.color k) * packetAt (q.packet k) (x - chartCellSite (q.color k) 0)
  symm
  change (e.activity a * printedPreparedFibreFactor N) * (∑ R : I, A R * (M R).det) =
    e.activity a * ∑ R : I, A R * H R t
  have hSum : (∑ R : I, A R * (M R).det) =
      (N.factorial : ℂ) * ∑ R : I, A R * H R t := by
    simp_rw [Matrix.det_apply', Finset.mul_sum]
    rw [Finset.sum_comm]
    have hp (σ : Equiv.Perm (Fin N)) :
        (∑ R : I, A R * ((Equiv.Perm.sign σ : ℂ) * ∏ i, M R (σ i) i)) =
          ∑ R : I, A R * H R t := by
      let E : I ≃ I := σ.symm.embeddingCongr (Equiv.refl _)
      apply Fintype.sum_equiv E
      intro R
      have hcomp : E R = σ.toEmbedding.trans R := rfl
      rw [hcomp]
      change A R * ((Equiv.Perm.sign σ : ℂ) * H (σ.toEmbedding.trans R) t) =
        A (σ.toEmbedding.trans R) * H (σ.toEmbedding.trans R) t
      rw [show A (σ.toEmbedding.trans R) = (Equiv.Perm.sign σ : ℂ) * A R
        from bareUnaryFastWeight_permute e d R σ]
      ring
    simp_rw [hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [hSum, printedPreparedFibreFactor]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp

end TiltedIsing.Impl.Reference.GMT17Printed
