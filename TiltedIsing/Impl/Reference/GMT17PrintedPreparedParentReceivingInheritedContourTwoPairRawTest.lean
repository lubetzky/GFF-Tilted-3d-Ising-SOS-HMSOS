-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRaw
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairRaw
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingInheritedContourTwoPairPackets
import Mathlib.Tactic

/-! # The actual mixed contour tested on the final slow packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem pairIndex_pinnedAt_of_input {N : ℕ}
    (g : JetKernelOneStepPairingData chartCellFermi) (i : PairIndex N)
    (K : JetKernel chartCellFermi)
    (hK : ∀ (j : Fin (1 + 1 + N)) (x : Position), {v : Fin (1 + 1 + N) → JetLeg × Position |
      (v j).2 = x ∧ K.value _ (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite) :
    let W := JetKernel.oneStepCanonicalSelf g i.val K
    ∀ (j : Fin N) (x : Position), {v : Fin N → JetLeg × Position |
      (v j).2 = x ∧ W.value N (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite := by
  intro W
  let t := i.val
  let P (n : ℕ) (V : JetKernel chartCellFermi) :=
    ∀ (j : Fin n) (x : Position), {v : Fin n → JetLeg × Position |
      (v j).2 = x ∧ V.value n (fun l => (v l).1) (fun l => (v l).2) ≠ 0}.Finite
  have hIn : P (t.datum.pairs + t.datum.pairs + t.datum.external) K :=
    Eq.mp (congrArg (fun n => P n K) (pairIndex_total N i).symm) hK
  have hOut : P t.datum.external W := fun j x =>
    printedPreparedUnary_finite_fixedSlot g t K hIn j x
  exact Eq.mp (congrArg (fun n => P n W) (pairIndex_external N i)) hOut

private theorem lowForm_eq_joint_of_pinned {R : ℝ} {n : ℕ}
    (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) (K : JetKernel chartCellFermi)
    (hK : {v : Fin (n + 2) → JetLeg × Position |
      (v 0).2 = 0 ∧ K.value (n + 2) (fun j => (v j).1) (fun j => (v j).2) ≠ 0}.Finite) :
    let F (v : Fin (n + 2) → JetLeg × Position) :=
      K.value (n + 2) (fun j => (v j).1) (fun j => (v j).2) *
        ∏ i, φ.jetValue i (v i).1 (v i).2
    Summable F ∧ K.lowForm n φ = printedPreparedFibreFactor (n + 2) * ∑' v, F v := by
  intro F
  have hS : Summable F := by
    have hs := printedPrepared_jointPacket_summable_of_fixedSlot K id hK φ hφ
      (fun _ => 1) 1 zero_le_one (fun _ => by rw [norm_one])
    have he : Summable (fun v => ‖F v‖) := by
      simpa only [id_eq, mul_one, F] using hs
    exact he.of_norm
  refine ⟨hS, ?_⟩
  let E := Equiv.arrowProdEquivProdArrow (Fin (n + 2)) (fun _ => JetLeg) (fun _ => Position)
  have hE := hS.comp_injective E.symm.injective
  unfold JetKernel.lowForm printedPreparedFibreFactor
  refine congrArg ((↑(n + 2).factorial : ℂ)⁻¹ * ·) ?_
  rw [← E.symm.tsum_eq F]
  change _ = ∑' p, (F ∘ E.symm) p
  rw [hE.tsum_prod' hE.prod_factor, tsum_fintype]
  rfl

private theorem sum_lowForms_eq_joint_of_pinned {J I : Type*} [Fintype J] [Fintype I]
    {R : ℝ} {n : ℕ} (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (V : J → I → JetKernel chartCellFermi)
    (hV : ∀ j i, {u : Fin (n + 2) → JetLeg × Position |
      (u 0).2 = 0 ∧ (V j i).value (n + 2) (fun k => (u k).1) (fun k => (u k).2) ≠ 0}.Finite) :
    let P (v : Fin (n + 2) → JetLeg × Position) := ∏ i, φ.jetValue i (v i).1 (v i).2
    (∑ j, ∑ i, (V j i).lowForm n φ) = printedPreparedFibreFactor (n + 2) * ∑' v,
      (∑ j, ∑ i, (V j i).value (n + 2) (fun k => (v k).1) (fun k => (v k).2)) * P v := by
  intro P
  let F (j : J) (i : I) (v : Fin (n + 2) → JetLeg × Position) :=
    (V j i).value (n + 2) (fun k => (v k).1) (fun k => (v k).2) * P v
  have hs (j : J) (i : I) :
      Summable (F j i) ∧ (V j i).lowForm n φ =
        printedPreparedFibreFactor (n + 2) * ∑' v, F j i v :=
    lowForm_eq_joint_of_pinned φ hφ (V j i) (hV j i)
  have hIn (j : J) : (∑ i, ∑' v, F j i v) = ∑' v, ∑ i, F j i v :=
    (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => (hs j i).1)).symm
  simp_rw [fun j i => (hs j i).2, ← Finset.mul_sum, hIn]
  refine congrArg (printedPreparedFibreFactor (n + 2) * ·) ?_
  rw [← Summable.tsum_finsetSum (fun j _ => summable_sum fun i _ => (hs j i).1)]
  refine tsum_congr fun v => ?_
  simp only [F, ← Finset.sum_mul]

/-- Testing the actual mixed chart coefficient adds just the outgoing
packet factorial. The original fast sites remain inside the two-shell
row, with the two sums joined at each finally retained tuple. -/
theorem printedPreparedContour_mixedTwoPair_lowForm_joint (D : InfraredShellData)
    (a w z : ℝ) (e : BareEndpoint) (d : ℕ) (hd : d + 2 = e.degree)
    (q : Probe 2 (2 * (d + 1))) :
    let N := 2 * (d + 1)
    let O := printedPreparedTopOutput D a
    let g₀ := (chartTwoStartUnitCandidate D).pair (fun _ : Fin 1 => (0, 0))
    let s : ShellHistory 1 := ![(bareCoordinate a, 0), (w, z)]
    let g₁ := (chartTwoStartUnitCandidate D).pair (preparedParentCellFiniteHistory s)
    let φ := preparedParentCellProbe D q
    (∑ j : PrintedPreparedBareUnarySector e (d + 1), ∑ i : PrintedPreparedContourReceivingOnePair d,
      (JetKernel.oneStepCanonicalSelf g₁ i.val (O.term (.inr (.inl (j.val, e))))).lowForm (2 * d) φ) =
      printedPreparedFibreFactor N * ∑' v : Fin N → JetLeg × Position,
        (∑' u : (Fin 2 → JetLeg × Position) × (Fin 2 → JetLeg × Position),
          printedPreparedUnaryDirectedRow (m := 1) g₀ (printedPreparedBareTerm a e)
            (Fin.append u.2 v) u.1 *
          (if PrintedPreparedBareOrdered (m := 1) (Fin.append u.2 v)
            then (jetKernelOneStepCovariance (q := 1) g₁.value u.2).det else 0)) *
        ∏ i, φ.jetValue i (v i).1 (v i).2 := by
  classical
  intro N O g₀ s g₁ φ
  let J := PrintedPreparedBareUnarySector e (d + 1)
  let I := PrintedPreparedContourReceivingOnePair d
  let M := 1 + 1 + N
  let B := printedPreparedBareTerm a e
  let K (j : J) := O.term (.inr (.inl (j.val, e)))
  let V (j : J) (i : I) := JetKernel.oneStepCanonicalSelf g₁ i.val (K j)
  let P (v : Fin N → JetLeg × Position) := ∏ i, φ.jetValue i (v i).1 (v i).2
  have hVal : 1 + 1 + M = 2 * (e.degree + 1) := by dsimp [M, N]; omega
  have hφ : φ.SummableFirst := preparedParentCellProbe_summableFirst D (by decide) q
  have hK (j : J) : ∀ (k : Fin M) (x : Position), {u : Fin M → JetLeg × Position |
      (u k).2 = x ∧ (K j).value M (fun l => (u l).1) (fun l => (u l).2) ≠ 0}.Finite := by
    have ht : K j = JetKernel.oneStepCanonicalSelf g₀ j.val B :=
      printedPreparedTopOutput_unaryTerm D a j.val e
    rw [ht]
    let j' : PairIndex M := ⟨j.val, j.property.1.trans (by dsimp [M, N]; omega),
      j.property.2.trans (by omega)⟩
    exact pairIndex_pinnedAt g₀ j' a e hVal
  have hV (j : J) (i : I) : {u : Fin N → JetLeg × Position |
      (u 0).2 = 0 ∧ (V j i).value N (fun k => (u k).1) (fun k => (u k).2) ≠ 0}.Finite :=
    pairIndex_pinnedAt_of_input g₁ (show PairIndex N from i) (K j) (hK j) 0 0
  change (∑ j : J, ∑ i : I, (V j i).lowForm (2 * d) φ) = _
  have hsum := sum_lowForms_eq_joint_of_pinned φ hφ V hV
  refine hsum.trans (congrArg (printedPreparedFibreFactor N * ·) ?_)
  refine tsum_congr fun v => ?_
  have hrow := printedPreparedContour_mixedTwoPair_value_joint D a w z e d hd v
  exact congrArg (· * P v) hrow

end TiltedIsing.Impl.Reference.GMT17Printed
