-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchors
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairMatch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairAnchors
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairMatch
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import TiltedIsing.Impl.Reference.GMT17PrintedTopWordSum
import Mathlib.Tactic

/-! # Physical anchor of a printed mixed contour at fixed intermediate degree -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- A fixed intermediate degree of the printed mixed contour is the
signed top selection with the next fast response on the retained sites. The top retained factorial and shell-one incoming divisor
refer to the intermediate degree. The quartic subtraction vanishes in
the subsequent fast test, as in `secondUnaryFast_symbol_eq_unprojected`. -/
theorem preparedInheritedContour_nestedFast_symbol
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (m d : ℕ)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    (contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))).symbol d γ k =
      (rescaleEven z m * e.activity a * printedPreparedFibreFactor (2 * (m + 1))) *
        ∑ R : Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree),
          printedPreparedBareUnaryFastWeight e m R *
            secondUnaryFastResponse z m γ k (fun i => bareFieldAt (e.sites (R i).2)) := by
  intro P
  rw [contour_filter_symbol_eq_rescale_mul_response z hz]
  let M : WeightedWord := ⟨e.degree, ⟨e.activity a, fun i => bareFieldAt (e.sites i)⟩⟩
  let F := secondUnaryFastResponse z m γ k
  have hP : P = contractFastWords 0 0 (fun _ : Fin 1 => M) := by
    change contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0) = _
    simpa only [BareEndpoint.words, M, zero_add] using
      (contractFastChildren_singletons 0 0 (fun _ : Fin 1 => M))
  have h := contractFastWords_sum_response (fun _ : Fin 1 => M) m F
    (secondUnaryFastResponse_alternates z hz m d γ k)
  rw [hP, h]
  have hProd : (∏ _ : Fin 1, M.2.weight) = M.2.weight := Fin.prod_univ_one _
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, one_mul, hProd,
    printedPreparedFibreFactor]
  rw [show rescaleEven z m * (((2 * (m + 1)).factorial : ℂ)⁻¹ * M.2.weight *
      ∑ R, topResponseSelection (fun b : PlaneSlot (fun _ : Fin 1 => e.degree) =>
        bareFieldAt (e.sites b.2)) R F) =
    (rescaleEven z m * e.activity a * ((2 * (m + 1)).factorial : ℂ)⁻¹) *
      ∑ R, topResponseSelection (fun b : PlaneSlot (fun _ : Fin 1 => e.degree) =>
        bareFieldAt (e.sites b.2)) R F by dsimp only [M]; ring]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun R _ => ?_)
  let D : PlaneWickDatum 1 m := ⟨fun _ => e.degree, R, fun _ => (0, 0)⟩
  let fast := planeInternalSlots D
  let site (i : PlaneSlot (fun _ : Fin 1 => e.degree)) := e.sites i.2
  change (if fast.isEmpty then 0 else planeExternalSign D *
      planeGroupedConnectedPfaffian (dressedLine 0 0) Sigma.fst fast (bareFieldAt ∘ site) *
        F (bareFieldAt ∘ site ∘ R)) =
    (if fast.isEmpty then 0 else planeExternalSign D *
      planePfaffian (fun i j => planeTopPhysicalLine (site i - site j)) fast.length fast) *
        F (bareFieldAt ∘ site ∘ R)
  rw [bareUnary_groupedPfaffian_eq]
  split_ifs <;> first | rfl | exact (zero_mul _).symm

/-- Both fast complements in the printed mixed sector can be evaluated on
one physical anchor with the signed top and inner weights and the
determinant of the final retained packets. Absolute summability follows
from the anchored word test at each of the finitely many selections. -/
theorem preparedInheritedContour_nestedFast_hasSum_anchors (D : InfraredShellData)
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (m d : ℕ)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let L := 2 * (m + 1)
    let I := Fin L ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
    let J := Fin N ↪ PlaneSlot (fun _ : Fin 1 => m)
    let X (R : I) (i : Fin L) := e.sites (R i).2
    let Y (R : I) (S : J) (i : Fin N) := X R (S i).2
    let H (R : I) (S : J) (t : Position) :=
      (Matrix.of fun i k : Fin N =>
        let x := Y R S i + t
        chartConstantSiteVector x (q.color k) *
          packetAt (q.packet k) (x - chartCellSite (q.color k) 0)).det
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
    HasSum (fun t : Position =>
      (rescaleEven z m * e.activity a * printedPreparedFibreFactor L * printedPreparedFibreFactor N) *
        ∑ R : I, ∑ S : J, (printedPreparedBareUnaryFastWeight e m R *
          printedPreparedContourMixedInnerWeight z (X R) S) * H R S t)
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ)) := by
  classical
  intro N L I J X Y H P M
  let c₀ := rescaleEven z m * e.activity a * printedPreparedFibreFactor L
  let c := c₀ * printedPreparedFibreFactor N
  let A (R : I) (S : J) :=
    printedPreparedBareUnaryFastWeight e m R * printedPreparedContourMixedInnerWeight z (X R) S
  let W (R : I) (S : J) (i : Fin N) := bareFieldAt (Y R S i)
  have hu (γ : Fin N → Fin 4) :
      M.symbol d γ = fun k => c * ∑ R : I, ∑ S : J, A R S * wordSymbol (W R S) γ k := by
    funext k
    have hh := preparedInheritedContour_nestedFast_symbol a z hz e m d γ k
    change M.symbol d γ k = c₀ * ∑ R : I, printedPreparedBareUnaryFastWeight e m R *
      secondUnaryFastResponse z m γ k (fun i => bareFieldAt (X R i)) at hh
    rw [hh]
    rw [show c = c₀ * printedPreparedFibreFactor N from rfl, mul_assoc c₀]
    refine congrArg (c₀ * ·) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun R _ => ?_
    rw [secondUnaryFastResponse_eq_mixedInnerWeight]
    calc
      _ = printedPreparedFibreFactor N * (printedPreparedBareUnaryFastWeight e m R *
          ∑ S : J, printedPreparedContourMixedInnerWeight z (X R) S * wordSymbol (W R S) γ k) := by
        change _ = _
        dsimp only [W, Y]
        ring
      _ = _ := by rw [Finset.mul_sum]; simp only [A, mul_assoc]
  have hp (γ : Fin N → Fin 4) :
      torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ) =
        c * ∑ R : I, ∑ S : J, A R S *
          torusPairing (preparedParentChargeProbe q γ) (wordSymbol (W R S) γ) := by
    let Q := preparedParentChargeProbe q γ
    rw [hu]
    change torusPairing Q (fun k => c * ∑ R : I, ∑ S : J, A R S * wordSymbol (W R S) γ k) = _
    rw [torusPairing_const_mul (d := d) Q c (fun k => ∑ R : I, ∑ S : J, A R S * wordSymbol (W R S) γ k)]
    apply congrArg (c * ·)
    refine (torusPairing_finset_sum Q (Finset.univ : Finset I)
      (fun R k => ∑ S : J, A R S * wordSymbol (W R S) γ k)
      (fun R _ => continuous_finsetSum _ (fun S _ => (continuous_wordSymbol (W R S) γ).const_mul _))).trans ?_
    refine Finset.sum_congr rfl fun R _ => ?_
    refine (torusPairing_finset_sum Q (Finset.univ : Finset J)
      (fun S k => A R S * wordSymbol (W R S) γ k)
      (fun S _ => (continuous_wordSymbol (W R S) γ).const_mul _)).trans ?_
    exact Finset.sum_congr rfl fun S _ => torusPairing_const_mul
      (d := d) Q (A R S) (wordSymbol (W R S) γ)
  have hs (R : I) (S : J) (γ : Fin N → Fin 4) :=
    preparedParent_wordTest_hasSum_anchors (preparedParentChargeProbe q γ) (W R S)
  have hc (γ : Fin N → Fin 4) :=
    (hasSum_sum (s := Finset.univ) (fun R _ =>
      hasSum_sum (s := Finset.univ) (fun S _ => (hs R S γ).mul_left (A R S)))).mul_left c
  simp_rw [hp]
  refine (hasSum_sum (s := Finset.univ) (fun γ _ => hc γ)).congr_fun fun t => ?_
  let T (γ : Fin N → Fin 4) (R : I) (S : J) :=
    wordTest (preparedParentChargeProbe q γ) (fun i => printedFieldTranslate t (W R S i))
  symm
  change (∑ γ : Fin N → Fin 4, c * ∑ R : I, ∑ S : J, A R S * T γ R S) =
    c * ∑ R : I, ∑ S : J, A R S * H R S t
  rw [← Finset.mul_sum]
  refine congrArg (c * ·) ?_
  calc
    _ = ∑ R : I, ∑ γ : Fin N → Fin 4, ∑ S : J, A R S * T γ R S := Finset.sum_comm
    _ = ∑ R : I, ∑ S : J, A R S * H R S t := by
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [← Finset.mul_sum]
      apply congrArg (A R S * ·)
      have h := preparedParent_wordTest_chargeSum D (by decide) q (W R S) t
      exact h.trans (congrArg Matrix.det (by
        ext i k
        exact printedPreparedBareField_chargePacket D (by decide) q k (Y R S i) t))

/-- The ordered printed mixed contour on the common anchor. The outgoing
factorial in the printed expression pays for the final retained
permutations, while the top retained factorial remains explicit. -/
theorem preparedInheritedContour_nestedFast_hasSum_ordered (D : InfraredShellData)
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (m d : ℕ)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let I := Fin (2 * (m + 1)) ↪ PlaneSlot (fun _ : Fin 1 => e.degree)
    let J := Fin N ↪ PlaneSlot (fun _ : Fin 1 => m)
    let X (R : I) (i : Fin (2 * (m + 1))) := e.sites (R i).2
    let P := contractFastChildren 0 0 (fun _ : Fin 1 => e.words a 0)
    let M := contractFastChildren 1 z
      (fun _ : Fin 1 => (P.filter (fun N => N.1 == m)).flatMap (prepareWord z))
    HasSum (fun t : Position =>
      (rescaleEven z m * e.activity a * printedPreparedFibreFactor (2 * (m + 1))) *
        (∑ R : I, ∑ S : J, (printedPreparedBareUnaryFastWeight e m R *
          printedPreparedContourMixedInnerWeight z (X R) S) *
            printedPreparedMixedPacket q (fun i => X R (S i).2 + t)))
      (∑ γ : Fin N → Fin 4, torusPairing (preparedParentChargeProbe q γ) (M.symbol d γ)) := by
  classical
  intro N I J X P M
  refine (preparedInheritedContour_nestedFast_hasSum_anchors D a z hz e m d q).congr_fun fun t => ?_
  let A (R : I) := printedPreparedBareUnaryFastWeight e m R
  let B (R : I) (S : J) := printedPreparedContourMixedInnerWeight z (X R) S
  let H (R : I) (S : J) : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i k =>
    let y := X R (S i).2 + t
    chartConstantSiteVector y (q.color k) * packetAt (q.packet k) (y - chartCellSite (q.color k) 0)
  let Q (R : I) (S : J) := printedPreparedMixedPacket q (fun i => X R (S i).2 + t)
  let c := rescaleEven z m * e.activity a * printedPreparedFibreFactor (2 * (m + 1))
  have h (R : I) :
      (∑ S : J, (A R * B R S) * (H R S).det) = (N.factorial : ℂ) * ∑ S : J, (A R * B R S) * Q R S := by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [show (∑ S : J, B R S * (H R S).det) = (N.factorial : ℂ) * ∑ S : J, B R S * Q R S
      from mixedContour_sum_det_eq_factorial z (X R) q t]
    ring
  symm
  change (c * printedPreparedFibreFactor N) * (∑ R : I, ∑ S : J, (A R * B R S) * (H R S).det) =
    c * ∑ R : I, ∑ S : J, (A R * B R S) * Q R S
  simp_rw [h]
  rw [← Finset.mul_sum, printedPreparedFibreFactor]
  have hN : (N.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  field_simp

end TiltedIsing.Impl.Reference.GMT17Printed
