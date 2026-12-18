-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPrinted
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourPrinted
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBarePrintedAnchor
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchorTransport
import Mathlib.Tactic

/-! # The common physical anchors of the printed mixed contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed inner-shell weight of the second retained embedding of a
top one-pair word. The input sites in both fast pairings are the original
physical sites. -/
@[expose] noncomputable def printedPreparedContourMixedInnerWeight (z : ℝ) {m d : ℕ}
    (x : Fin (2 * (m + 1)) → Position)
    (S : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m)) : ℂ :=
  let A : PlaneWickDatum 1 d := ⟨fun _ => m, S, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  if fast.isEmpty then 0 else planeExternalSign A *
    planePfaffian (fun i j => printedPreparedContourLine 1 z (x i.2) (x j.2)) fast.length fast

private theorem secondUnaryFastResponse_eq_mixedInnerWeight (z : ℝ) {m d : ℕ}
    (x : Fin (2 * (m + 1)) → Position)
    (γ : Fin (2 * (d + 1)) → Fin 4) (k : Fin (2 * (d + 1)) → Momentum) :
    secondUnaryFastResponse z m γ k (fun i => bareFieldAt (x i)) =
      printedPreparedFibreFactor (2 * (d + 1)) * ∑ S : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 1 => m),
        printedPreparedContourMixedInnerWeight z x S *
          wordSymbol (fun i => bareFieldAt (x (S i).2)) γ k := by
  let M : WeightedWord := ⟨m, ⟨1, fun i => bareFieldAt (x i)⟩⟩
  have h₁ := contractFastWords_symbol_ordered 1 z (fun _ : Fin 1 => M) d γ k
  have h₂ := contractFastWords_symbol_parent 1 z (fun _ : Fin 1 => M) d γ k
  have hp : (∏ _ : Fin 1, M.2.weight) = 1 := Fin.prod_univ_one _
  simp only [Nat.zero_add, Nat.factorial_one, Nat.cast_one, inv_one, hp, mul_one, one_mul] at h₁ h₂
  rw [secondUnaryFastResponse_apply]
  change (∑ S, parentOrderedSymbol (dressedLine 1 z)
    (fun b : PlaneSlot (fun _ : Fin 1 => m) => bareFieldAt (x b.2)) S γ k) = _
  refine h₁.symm.trans (h₂.trans ?_)
  apply congrArg (printedPreparedFibreFactor (2 * (d + 1)) * ·)
  refine Finset.sum_congr rfl fun S _ => ?_
  let A : PlaneWickDatum 1 d := ⟨fun _ => m, S, fun _ => (0, 0)⟩
  let fast := planeInternalSlots A
  let site (i : PlaneSlot (fun _ : Fin 1 => m)) := x i.2
  let test := wordSymbol (bareFieldAt ∘ site ∘ S) γ k
  change (if fast.isEmpty then 0 else planeExternalSign A *
      planeGroupedConnectedPfaffian (dressedLine 1 z) Sigma.fst fast (bareFieldAt ∘ site) * test) =
    (if fast.isEmpty then 0 else planeExternalSign A *
      planePfaffian (fun i j => printedPreparedContourLine 1 z (site i) (site j)) fast.length fast) *
      test
  rw [contourUnary_groupedPfaffian_eq]
  split_ifs <;> first | rfl | exact (zero_mul _).symm

/-- Both fast pairings in the printed mixed sector can be evaluated on
one physical anchor with the signed top and inner weights and the
determinant of the final retained packets. Absolute summability follows
from the anchored word test at each of the finitely many selections. -/
theorem preparedInheritedContour_mixedTwoPair_hasSum_anchors (D : InfraredShellData)
    (a z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (e : BareEndpoint) (d : ℕ)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let m := d + 1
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
  intro N m L I J X Y H P M
  let c₀ := rescaleEven z m * e.activity a * printedPreparedFibreFactor L
  let c := c₀ * printedPreparedFibreFactor N
  let A (R : I) (S : J) :=
    printedPreparedBareUnaryFastWeight e m R * printedPreparedContourMixedInnerWeight z (X R) S
  let W (R : I) (S : J) (i : Fin N) := bareFieldAt (Y R S i)
  have hu (γ : Fin N → Fin 4) :
      M.symbol d γ = fun k => c * ∑ R : I, ∑ S : J, A R S * wordSymbol (W R S) γ k := by
    funext k
    have hh := preparedInheritedContour_mixedTwoPair_symbol a z hz e d γ k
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

end TiltedIsing.Impl.Reference.GMT17Printed
