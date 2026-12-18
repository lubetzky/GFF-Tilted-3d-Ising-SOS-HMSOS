-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryPrintedUnits
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredForest
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredWords
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedTest
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondParentSelection
import Mathlib.Tactic

/-! # Restoring the physical anchor on the printed fresh binary fibre -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The ordered charge evaluation at a specified physical anchor of
two original onsite placements. The fast Pfaffian stays inside the
same selected occurrence row as the retained test. -/
@[expose] noncomputable def printedPreparedFreshBinaryAnchor
    (j : ℕ) (z : ℝ) (w : Fin 2 → ℝ) (x : Fin 2 → Position)
    {l d : ℕ} (q : Probe l (2 * (d + 1))) (t : Position) : ℂ :=
  let F (b : PlaneSlot (fun _ : Fin 2 => 1)) := preparedParentPhysicalCharge b.2 (x b.1)
  ((w 0 : ℂ) / 4 * ((w 1 : ℂ) / 4)) / 2 *
    ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 2 => 1),
      let A : PlaneWickDatum 2 d := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
      let fast := planeInternalSlots A
      if fast.isEmpty then 0 else
        (planeExternalSign A *
          planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst fast F) *
          preparedParentOrderedAnchorTest q (fun i => F (e i)) t

/-- The normalized ordered charge evaluation summed over its physical
anchors gives the actual sampled forest at the original placement. Each
retained occurrence is evaluated once by the same ordered probe. -/
theorem printedPreparedFreshBinaryAnchor_hasSum
    (D : InfraredShellData) (j : ℕ) (hj : 1 ≤ j) (h : Hist j) (z : ℝ)
    (hz : ‖(z : ℂ)‖ < 1) (hr : KernelChart.z h = (z : ℂ))
    (w : Fin 2 → ℝ) (x : Fin 2 → Position) {l d : ℕ} (q : Probe l (2 * (d + 1))) :
    HasSum (printedPreparedFreshBinaryAnchor j z w x q)
      (torusPairing q (preparedParentSampledForestSymbol D h
        (fun i => localWord (w i) (x i)) q.color)) := by
  let I := Fin (2 * (d + 1)) ↪ PlaneSlot (fun _ : Fin 2 => 1)
  let F (b : PlaneSlot (fun _ : Fin 2 => 1)) := preparedParentPhysicalCharge b.2 (x b.1)
  let C := chartNativeFourierLine j z
  let c := ((w 0 : ℂ) / 4 * ((w 1 : ℂ) / 4)) / 2
  let symbol (e : I) := parentOrderedSymbol C F e q.color
  have hsymbol : (preparedParentSampledForestSymbol D h (fun i => localWord (w i) (x i)) q.color) =
      fun k => c * ∑ e : I, symbol e k :=
    funext fun k => printedPreparedFreshBinary_sampledForest_eq_orderedCharge D j hj h z hz hr
      w x d q.color k
  have hlin : torusPairing q (fun k => c * ∑ e : I, symbol e k) =
      c * ∑ e : I, torusPairing q (symbol e) :=
    (torusPairing_const_mul (n := 2 * d + 1) q c (fun k => ∑ e : I, symbol e k)).trans
      (congrArg (c * ·) (torusPairing_finset_sum (n := 2 * d + 1) q Finset.univ symbol
        (fun e _ => continuous_parentOrderedSymbol C F e q.color)))
  have hvalue := (congrArg (torusPairing q) hsymbol).trans hlin
  let row (e : I) (t : Position) :=
    let A : PlaneWickDatum 2 d := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
    let fast := planeInternalSlots A
    if fast.isEmpty then 0 else
      (planeExternalSign A * planeGroupedConnectedPfaffian C Sigma.fst fast F) *
        preparedParentOrderedAnchorTest q (fun i => F (e i)) t
  have hrow (e : I) : HasSum (row e) (torusPairing q (symbol e)) := by
    let A : PlaneWickDatum 2 d := ⟨fun _ => 1, e, fun _ => (0, 0)⟩
    let p := planeExternalSign A * planeGroupedConnectedPfaffian C Sigma.fst (planeInternalSlots A) F
    by_cases he : (planeInternalSlots A).isEmpty = true
    · have hrow' : row e = fun _ => (0 : ℂ) := by
        funext t
        change (if (planeInternalSlots A).isEmpty then 0 else _) = 0
        rw [ite_eq_left he]
      have hsym' : symbol e = fun _ => (0 : ℂ) := by
        funext k
        change (if (planeInternalSlots A).isEmpty then 0 else _) = 0
        rw [ite_eq_left he]
      rw [hrow', hsym']
      simpa only [torusPairing, zero_mul, MeasureTheory.integral_zero, mul_zero] using
        (hasSum_zero : HasSum (fun _ : Position => (0 : ℂ)) 0)
    · let S (k : Fin (2 * (d + 1)) → Momentum) :=
        ∏ i, fieldSymbol (q.color i) (k i) (F (e i))
      have heq : symbol e = fun k => p * S k := by
        funext k
        change (if (planeInternalSlots A).isEmpty then 0 else p * S k) = _
        exact ite_eq_right he
      have hr : row e = fun t => p * preparedParentOrderedAnchorTest q (fun i => F (e i)) t := by
        funext t
        change (if (planeInternalSlots A).isEmpty then 0 else
          p * preparedParentOrderedAnchorTest q (fun i => F (e i)) t) = _
        exact ite_eq_right he
      have hv := (congrArg (torusPairing q) heq).trans
        (torusPairing_const_mul (n := 2 * d + 1) q p S)
      rw [hr, hv]
      exact (preparedParent_orderedAnchorTest_hasSum (n := 2 * d + 1) q
        (fun i => F (e i))).mul_left p
  exact hvalue.symm ▸ (hasSum_sum (s := Finset.univ) fun e _ => hrow e).mul_left c

/-- The actual fresh binary printed fibre written as its original
relative placements followed by the independent sum over physical
anchors of each placement. -/
theorem printedPreparedFreshBinaryFibre_eq_anchorSums
    (D : InfraredShellData) (a : ℝ) (j : ℕ) (s : ShellHistory (j + 1))
    (hz : ‖((s (Fin.last (j + 1))).2 : ℂ)‖ < 1)
    (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))) :
    let τ : ShellTree (j + 1) := .inr ⟨0, fun _ => .inl ()⟩
    let here := s (Fin.last (j + 1))
    preparedParentSampledForestFibre D a j s d q (.inr τ) =
      ∑ γ : Fin (2 * (d + 1)) → Fin 4, ∑' p : τ.Positions (j + 1), ∑' t : Position,
        printedPreparedFreshBinaryAnchor (j + 1) here.2 (fun _ => here.1)
          (Fin.cases 0 (fun i => (p.2 i).1)) (preparedParentChargeProbe q γ) t := by
  intro τ here
  unfold preparedParentSampledForestFibre
  apply Finset.sum_congr rfl
  intro γ _
  apply tsum_congr
  intro p
  let x : Fin 2 → Position := Fin.cases 0 (fun i => (p.2 i).1)
  have hword : Fin.cases (localWord here.1 0) (fun i => localWord here.1 (0 + (p.2 i).1)) =
      fun i => localWord here.1 (x i) := by
    funext i
    exact Fin.cases rfl (fun i => by simp [x]) i
  change torusPairing (preparedParentChargeProbe q γ)
    (preparedParentSampledForestSymbol D (preparedParentCellFiniteHistory s)
      (Fin.cases (localWord here.1 0) (fun i => localWord here.1 (0 + (p.2 i).1))) γ) = _
  rw [hword]
  exact (printedPreparedFreshBinaryAnchor_hasSum D (j + 1) (by omega)
    (preparedParentCellFiniteHistory s) here.2 hz rfl (fun _ => here.1) x
    (preparedParentChargeProbe q γ)).tsum_eq.symm

end TiltedIsing.Impl.Reference.GMT17Printed
