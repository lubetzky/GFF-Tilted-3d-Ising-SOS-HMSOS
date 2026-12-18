-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedChargeRow
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Tactic

/-! # Mixed anchor reindexing on the printed parent's ordered selection -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private noncomputable def mixedPrintedSelectionSlots {r d : ℕ}
    (A : PlaneWickDatum (r + 2) d) (b : PlaneSlot A.degree → Bool)
    (hb : ((planeInternalSlots A).filter (fun u => b u == false)).length =
      ((planeInternalSlots A).filter (fun u => b u == true)).length) :
    let m := ((planeInternalSlots A).filter (fun u => b u == true)).length
    ((Fin m ⊕ Fin m) ⊕ Fin (2 * (d + 1))) ↪ PlaneSlot A.degree := by
  classical
  intro m
  let l := (planeInternalSlots A).filter (fun u => b u == true)
  let w := (planeInternalSlots A).filter (fun u => b u == false)
  let B (i : Fin m) := l.get i
  let W (i : Fin m) := w.get (Fin.cast hb.symm i)
  have hB (i : Fin m) := List.mem_filter.mp (List.get_mem l i)
  have hW (i : Fin m) := List.mem_filter.mp (List.get_mem w (Fin.cast hb.symm i))
  have hBl : Function.Injective B := by
    intro i j h
    exact (List.Nodup.getEquiv l ((planeInternalSlots_nodup A).filter _)).injective (Subtype.ext h)
  have hWh : Function.Injective W := by
    intro i j h
    exact (finCongr hb.symm).injective
      ((List.Nodup.getEquiv w ((planeInternalSlots_nodup A).filter _)).injective (Subtype.ext h))
  have hBW (i j : Fin m) : B i ≠ W j := by
    intro h
    have hb' : b (B i) = true := beq_iff_eq.mp (hB i).2
    have hw' : b (W j) = false := beq_iff_eq.mp (hW j).2
    rw [h, hw'] at hb'
    cases hb'
  have hBE (i : Fin m) (j : Fin (2 * (d + 1))) : B i ≠ A.external j := by
    intro h
    exact ((planeInternalSlots_mem A _).mp (hB i).1) ⟨j, h.symm⟩
  have hWE (i : Fin m) (j : Fin (2 * (d + 1))) : W i ≠ A.external j := by
    intro h
    exact ((planeInternalSlots_mem A _).mp (hW i).1) ⟨j, h.symm⟩
  refine ⟨Sum.elim (Sum.elim B W) A.external, ?_⟩
  rintro ((i | i) | i) ((j | j) | j) h
  · exact congrArg (fun v => Sum.inl (Sum.inl v)) (hBl h)
  · exact (hBW i j h).elim
  · exact (hBE i j h).elim
  · exact (hBW j i h.symm).elim
  · exact congrArg (fun v => Sum.inl (Sum.inr v)) (hWh h)
  · exact (hWE i j h).elim
  · exact (hBE j i h.symm).elim
  · exact (hWE j i h.symm).elim
  · exact congrArg Sum.inr (A.external.injective h)

/-- The balanced charge row of the actual printed selection has the
fresh-start factor on the original child anchors. The fast rows use the two
ordered sublists of the original complement. The outgoing packet order is
exactly `A.external`. This equality is at fixed words and offsets, prior
to the sum over inherited child placements. -/
theorem printedPreparedFreshStarts_tsum_of_printedSelection_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let isBlack (u : PlaneSlot A.degree) := (charge u).val % 2 == 0
    let l := (planeInternalSlots A).filter (fun u => isBlack u == true)
    let w := (planeInternalSlots A).filter (fun u => isBlack u == false)
    let b (i : Fin l.length) := l.get i
    let v (i : Fin l.length) := w.get (Fin.cast hbal.symm i)
    let M (x : Fin (r + 2) → Position) := Matrix.of fun i k =>
      chartChargeFourierLine j z (charge (b i)) (charge (v k))
        (offset (b i) + x (b i).1) (offset (v k) + x (v k).1)
    let C (x : Fin (r + 2) → Position) := c x *
      gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ v) (M x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentPhysicalCharge (charge (A.external i))
          (offset (A.external i) + x (A.external i).1))
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) := by
  intro isBlack l w b v M C
  let slot := mixedPrintedSelectionSlots A isBlack hbal
  have hB' (i : Fin l.length) : (charge (b i)).val % 2 = 0 := by
    have hb : isBlack (b i) = true := beq_iff_eq.mp (List.mem_filter.mp (List.get_mem l i)).2
    exact beq_iff_eq.mp hb
  have hW (i : Fin l.length) : (charge (v i)).val % 2 = 1 := by
    have hw : isBlack (v i) = false :=
      beq_iff_eq.mp (List.mem_filter.mp (List.get_mem w (Fin.cast hbal.symm i))).2
    have hn : (charge (v i)).val % 2 ≠ 0 := by
      intro he
      simp only [isBlack, he, beq_self_eq_true, Bool.true_eq_false] at hw
    omega
  exact printedPreparedFreshStarts_tsum_of_foldedChargeRow_of_packet_le (d := 2 * d + 1)
    D hj z hz fresh hdegree slot charge offset hB' hW hjl q c hB hc

/-- The balanced charge row of the actual printed selection has the
fresh-start factor on the original child anchors. The fast rows use the two
ordered sublists of the original complement. The outgoing packet order is
exactly `A.external`. This equality is at fixed words and offsets, prior
to the sum over inherited child placements. -/
theorem printedPreparedFreshStarts_tsum_of_printedSelection {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (A : PlaneWickDatum (r + 2) d)
    (fresh : Finset (Fin (r + 2))) (hdegree : ∀ i ∈ fresh, A.degree i = 1)
    (charge : PlaneSlot A.degree → Fin 4) (offset : PlaneSlot A.degree → Position)
    (hbal : ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == false)).length =
      ((planeInternalSlots A).filter (fun u => ((charge u).val % 2 == 0) == true)).length)
    (q : Probe (j + 1) (2 * (d + 1))) (c : (Fin (r + 2) → Position) → ℂ) {B : ℝ}
    (hB : ∀ x, ‖c x‖ ≤ B)
    (hc : ∀ i ∈ fresh, ∀ x t, c (Function.update x i t) = c x) :
    let isBlack (u : PlaneSlot A.degree) := (charge u).val % 2 == 0
    let l := (planeInternalSlots A).filter (fun u => isBlack u == true)
    let w := (planeInternalSlots A).filter (fun u => isBlack u == false)
    let b (i : Fin l.length) := l.get i
    let v (i : Fin l.length) := w.get (Fin.cast hbal.symm i)
    let M (x : Fin (r + 2) → Position) := Matrix.of fun i k =>
      chartChargeFourierLine j z (charge (b i)) (charge (v k))
        (offset (b i) + x (b i).1) (offset (v k) + x (v k).1)
    let C (x : Fin (r + 2) → Position) := c x *
      gaussianReplicaConnectedMoment (Sigma.fst ∘ b) (Sigma.fst ∘ v) (M x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentPhysicalCharge (charge (A.external i))
          (offset (A.external i) + x (A.external i).1))
    Summable (fun x => ‖C x‖) ∧
      (∑' x, C x) = (2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        C (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i) :=
  printedPreparedFreshStarts_tsum_of_printedSelection_of_packet_le D hj z hz A fresh hdegree
    charge offset hbal (Nat.le_succ _) q c hB hc

end TiltedIsing.Impl.Reference.GMT17Printed
