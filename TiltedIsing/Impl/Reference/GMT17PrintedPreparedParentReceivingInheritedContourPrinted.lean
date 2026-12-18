-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourWords
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPhysical
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedFastLine
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParent
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import all TiltedIsing.Impl.Reference.GMT17NativePlaneGroupedFields
import Mathlib.Tactic

/-! # The original printed contour with one fast pair -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

/-- The printed dressed line tested on two original phased bare fields. -/
@[expose] noncomputable def printedPreparedContourLine (j : ℕ) (z : ℝ) (x y : Position) : ℂ :=
  planeFieldCovariance (dressedLine j z) (bareFieldAt x) (bareFieldAt y)

private theorem contourLine_translate (j : ℕ) (z : ℝ) (t x y : Position) :
    printedPreparedContourLine j z (x + t) (y + t) = printedPreparedContourLine j z x y := by
  simp only [printedPreparedContourLine, bareFieldAt, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, planeFieldCovariance_at, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro δ _
  apply Finset.sum_congr rfl
  intro γ _
  have hd := dressedLine_preparedParentTranslation j z t (x, γ) (y, δ)
  dsimp only [Prod.fst, Prod.snd] at hd
  calc
    _ = (fermiPrefactor γ * fermiPrefactor δ) *
        ((fermiPhase γ (x + t) * fermiPhase δ (y + t)) *
          dressedLine j z (x + t, γ) (y + t, δ)) := by ring
    _ = _ := by rw [hd]; ring

private theorem contourLine_skew (j : ℕ) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (x y : Position) :
    printedPreparedContourLine j z x y = -printedPreparedContourLine j z y x := by
  have h := preparedParentFoldedFieldCovariance_skew j (z : ℂ) hz (bareFieldAt x) (bareFieldAt y)
  rwa [chartNativeFourierLine_eq_of_norm_lt_one j hz] at h

private theorem contourLine_sameParity (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (z : ℝ) (hr : KernelChart.z h = (z : ℂ)) (hz : ‖(z : ℂ)‖ < 1)
    (x y : Position) (hp : chartSiteParity x = chartSiteParity y) :
    printedPreparedContourLine j z x y = 0 := by
  unfold printedPreparedContourLine
  rw [← printedPreparedBare_skewFastLine_eq D h z hr hz x y]
  apply Finset.sum_eq_zero
  intro α _
  apply Finset.sum_eq_zero
  intro β _
  by_cases ha : chartSiteParity x = ((α.val % 2 : ℕ) : ℤ)
  · by_cases hb : chartSiteParity y = ((β.val % 2 : ℕ) : ℤ)
    · have hpar : α.val % 2 = β.val % 2 := by exact_mod_cast (ha.symm.trans (hp.trans hb))
      have hf := chartPoint_pairing_zero_of_not_black_white D h
        (α, chartSiteCell x) (β, chartSiteCell y) (fun hc => by
          change α.val % 2 = 0 ∧ β.val % 2 = 1 at hc
          omega)
      have hg := chartPoint_pairing_zero_of_not_black_white D h
        (β, chartSiteCell y) (α, chartSiteCell x) (fun hc => by
          change β.val % 2 = 0 ∧ α.val % 2 = 1 at hc
          omega)
      let g := ((chartTwoStartUnitCandidate D).pair h).value
      change g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) = 0 at hf
      change g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x)) = 0 at hg
      change chartConstantSiteVector x α * chartConstantSiteVector y β *
        (g (chartZeroJetSite α (chartSiteCell x)) (chartZeroJetSite β (chartSiteCell y)) -
          g (chartZeroJetSite β (chartSiteCell y)) (chartZeroJetSite α (chartSiteCell x))) = 0
      rw [hf, hg, sub_self, mul_zero]
    · rw [show chartConstantSiteVector y β = 0 from ite_eq_right hb, mul_zero, zero_mul]
  · rw [show chartConstantSiteVector x α = 0 from ite_eq_right ha, zero_mul, zero_mul]

private theorem contourUnary_groupedPfaffian_eq {ι : Type*} (j : ℕ) (z : ℝ) (fast : List ι)
    (x : ι → Position) (owner : ι → Fin 1) :
    planeGroupedConnectedPfaffian (dressedLine j z) owner fast (bareFieldAt ∘ x) =
      planePfaffian (fun i l => printedPreparedContourLine j z (x i) (x l)) fast.length fast := by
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
  simp only [hp, ite_true, Function.comp_apply, printedPreparedContourLine,
    Nat.reduceSub, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_mul]

/-- The coefficient of one ordered retained embedding of a bare unary
contour. The fast list is in the printed order, before any colour
permutation. A purely slow word is excluded from the fast symbol. -/
@[expose] noncomputable def printedPreparedContourFastWeight (j : ℕ) (z : ℝ) (e : BareEndpoint) (d : ℕ)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) : ℂ :=
  let D : PlaneWickDatum 1 d := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  if fast.isEmpty then 0 else
    planeExternalSign D *
      planePfaffian (fun i l => printedPreparedContourLine j z (e.sites i.2) (e.sites l.2))
        fast.length fast

private theorem contourFastWeight_permute (z : ℝ) (e : BareEndpoint) (d : ℕ)
    (R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree))
    (σ : Equiv.Perm (Fin (2 * (d + 1)))) :
    printedPreparedContourFastWeight 1 z e d (σ.toEmbedding.trans R) =
      (Equiv.Perm.sign σ : ℂ) * printedPreparedContourFastWeight 1 z e d R := by
  let A : PlaneWickDatum 1 d := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let B := planeWickDatumPermuteOutput A σ
  let W (l : List (PlaneSlot (fun _ : Fin 1 => e.degree))) :=
    planePfaffian (fun i j => printedPreparedContourLine 1 z (e.sites i.2) (e.sites j.2)) l.length l
  change (if (planeInternalSlots B).isEmpty then 0 else planeExternalSign B * W (planeInternalSlots B)) =
    (Equiv.Perm.sign σ : ℂ) *
      (if (planeInternalSlots A).isEmpty then 0 else planeExternalSign A * W (planeInternalSlots A))
  have hList : planeInternalSlots B = planeInternalSlots A := planeInternalSlots_permute_output A σ
  have hSign : planeExternalSign B = (Equiv.Perm.sign σ : ℂ) * planeExternalSign A :=
    planeExternalSign_permute_output A σ
  rw [hList, hSign]
  split_ifs <;> simp only [mul_zero, mul_assoc]

private theorem bareContourFastSymbol (a z : ℝ) (e : BareEndpoint) (d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    (contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ k =
      (rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor (2 * (d + 1))) *
        ∑ R : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree),
          printedPreparedContourFastWeight 1 z e d R *
            wordSymbol (fun i => bareFieldAt (e.sites (R i).2)) γ k := by
  intro M
  rw [contractFastWords_symbol_parent]
  simp only [Fin.prod_univ_one, Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  have hc : ((2 * (d + 1)).factorial : ℂ)⁻¹ * M.2.weight =
      rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor (2 * (d + 1)) := by
    unfold M printedPreparedFibreFactor
    ring
  rw [hc]
  apply congrArg ((rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor (2 * (d + 1))) * ·)
  refine Finset.sum_congr rfl fun R _ => ?_
  let A : PlaneWickDatum 1 d := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let l := planeInternalSlots A
  let site (i : PlaneSlot (fun _ : Fin 1 => e.degree)) := e.sites i.2
  change (if l.isEmpty then 0 else planeExternalSign A *
    planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst l (bareFieldAt ∘ site) *
      wordSymbol (bareFieldAt ∘ site ∘ R) γ k) =
    (if l.isEmpty then 0 else planeExternalSign A *
      planePfaffian (fun i j => printedPreparedContourLine 1 z (site i) (site j)) l.length l) *
      wordSymbol (bareFieldAt ∘ site ∘ R) γ k
  rw [contourUnary_groupedPfaffian_eq]
  split_ifs <;> first | rfl | exact (zero_mul _).symm

private theorem printedPreparedContour_rawFast_hasSum_anchors (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))) :
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      (Matrix.of fun i k : Fin N =>
        let x := e.sites (R i).2 + t
        chartConstantSiteVector x (q.color k) *
          packetAt (q.packet k) (x - chartCellSite (q.color k) 0)).det
    HasSum (fun t : Position => (rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor N) *
      ∑ R, printedPreparedContourFastWeight 1 z e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ)) := by
  classical
  intro M N H
  let I := Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
  let F (R : I) (i : Fin N) := bareFieldAt (e.sites (R i).2)
  let c := rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor N
  let A (R : I) := printedPreparedContourFastWeight 1 z e d R
  have hp (γ : Fin N → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ)
        ((contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ) =
      c * ∑ R : I, A R * torusPairing (preparedParentChargeProbe q γ) (wordSymbol (F R) γ) := by
    have hSymbol :
        (contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ =
        fun k => c * ∑ R : I, A R * wordSymbol (F R) γ k := by
      funext k
      exact bareContourFastSymbol a z e d γ k
    rw [hSymbol]
    change torusPairing (preparedParentChargeProbe q γ)
      (fun k => c * ∑ R : I, A R * wordSymbol (F R) γ k) = _
    rw [torusPairing_const_mul, torusPairing_finset_sum _ _ _
      (fun R _ => (continuous_wordSymbol (F R) γ).const_mul (A R))]
    refine congrArg (c * ·) (Finset.sum_congr rfl fun R _ => ?_)
    exact torusPairing_const_mul (d := d)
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
  have h := preparedParent_wordTest_chargeSum D (by decide) q (F R) t
  exact (congrArg Matrix.det (by
    ext i k
    exact (printedPreparedBareField_chargePacket D (by decide) q k (e.sites (R i).2) t).symm)).trans h.symm
/-- The retained factorial in the printed top symbol pays for the retained
permutations in the determinant. Each surviving ordered embedding then
carries one external packet product and its original signed Pfaffian. -/
theorem printedPreparedContour_rawFast_hasSum_ordered (D : InfraredShellData)
    (a z : ℝ) (e : BareEndpoint) (d : ℕ) (q : Probe 2 (2 * (d + 1))) :
    let M : WeightedWord :=
      ⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      ∏ i : Fin N, chartConstantSiteVector (e.sites (R i).2 + t) (q.color i) *
        packetAt (q.packet i) (e.sites (R i).2 + t - chartCellSite (q.color i) 0)
    HasSum (fun t : Position => (rescaleEven z e.degree * e.activity a) * ∑ R, printedPreparedContourFastWeight 1 z e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((contractFastWords 1 z (fun _ : Fin 1 => M)).symbol d γ)) := by
  classical
  intro M N H
  let I := Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
  let A (R : I) := printedPreparedContourFastWeight 1 z e d R
  refine (printedPreparedContour_rawFast_hasSum_anchors D a z e d q).congr_fun fun t => ?_
  let M (R : I) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
    let x := e.sites (R i).2 + t
    chartConstantSiteVector x (q.color k) * packetAt (q.packet k) (x - chartCellSite (q.color k) 0)
  symm
  change (rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor N) * (∑ R : I, A R * (M R).det) =
    (rescaleEven z e.degree * e.activity a) * ∑ R : I, A R * H R t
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
        from contourFastWeight_permute z e d R σ]
      ring
    simp_rw [hp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  rw [hSum, printedPreparedFibreFactor]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp
/-- The one-pair inherited fast symbol is the raw contour symbol on the same physical starts. -/
theorem printedPreparedContour_unaryFast_hasSum_anchors (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (he : 2 ≤ e.degree) (d : ℕ) (hd : d + 1 = e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      (Matrix.of fun i k : Fin N =>
        let x := e.sites (R i).2 + t
        chartConstantSiteVector x (q.color k) *
          packetAt (q.packet k) (x - chartCellSite (q.color k) 0)).det
    HasSum (fun t : Position => (rescaleEven z e.degree * e.activity a * printedPreparedFibreFactor N) *
      ∑ R, printedPreparedContourFastWeight 1 z e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((preparedInheritedUnaryFastWords a ![(bareCoordinate a, 0), (w, z)] (⟨0, fun _ => e⟩ : ShellTree 0) p).symbol d γ)) := by
  intro N H
  have h (γ : Fin N → Fin 4) :
      (preparedInheritedUnaryFastWords a ![(bareCoordinate a, 0), (w, z)]
        (⟨0, fun _ => e⟩ : ShellTree 0) p).symbol d γ =
      (contractFastWords 1 z (fun _ : Fin 1 =>
        (⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩ :
          WeightedWord))).symbol d γ :=
    funext (preparedInheritedContour_fastSymbol_onePair a w z e he d hd p γ)
  simp_rw [h]
  exact printedPreparedContour_rawFast_hasSum_anchors D a z e d q

/-- The one-pair inherited fast symbol is the raw contour symbol on the same physical starts. -/
theorem printedPreparedContour_unaryFast_hasSum_ordered (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (he : 2 ≤ e.degree) (d : ℕ) (hd : d + 1 = e.degree)
    (p : ShellTree.Positions 0 ⟨0, fun _ => e⟩) (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let H (R : Fin N ↪ PlaneSlot (fun _ : Fin 1 => e.degree)) (t : Position) :=
      ∏ i : Fin N, chartConstantSiteVector (e.sites (R i).2 + t) (q.color i) *
        packetAt (q.packet i) (e.sites (R i).2 + t - chartCellSite (q.color i) 0)
    HasSum (fun t : Position => (rescaleEven z e.degree * e.activity a) * ∑ R, printedPreparedContourFastWeight 1 z e d R * H R t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ)
        ((preparedInheritedUnaryFastWords a ![(bareCoordinate a, 0), (w, z)] (⟨0, fun _ => e⟩ : ShellTree 0) p).symbol d γ)) := by
  intro N H
  have h (γ : Fin N → Fin 4) :
      (preparedInheritedUnaryFastWords a ![(bareCoordinate a, 0), (w, z)]
        (⟨0, fun _ => e⟩ : ShellTree 0) p).symbol d γ =
      (contractFastWords 1 z (fun _ : Fin 1 =>
        (⟨e.degree, ⟨rescaleEven z e.degree * e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩ :
          WeightedWord))).symbol d γ :=
    funext (preparedInheritedContour_fastSymbol_onePair a w z e he d hd p γ)
  simp_rw [h]
  exact printedPreparedContour_rawFast_hasSum_ordered D a z e d q

end TiltedIsing.Impl.Reference.GMT17Printed
