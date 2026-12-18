-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedFinitePoints
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointIndex
import Mathlib.Tactic

/-! # Restore the point-stencil expansion of a whole placed signed branch -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private def branchWordPointEquiv {n : ℕ} (P : Fin n → TreeWords) :
    (Σ u : ∀ i, Fin (P i).length,
      ∀ b : PlaneSlot (fun i => ((P i).get (u i)).1),
        {v : Leg // v ∈ (((P b.1).get (u b.1)).2.field b.2).support}) ≃
      (∀ i, TreeWordPointIndex (P i)) where
  toFun u i := ⟨u.1 i, fun k => u.2 ⟨i, k⟩⟩
  invFun v := ⟨fun i => (v i).1, fun b => (v b.1).2 b.2⟩
  left_inv u := by
    rcases u with ⟨u, v⟩
    congr
  right_inv v := by
    funext i
    change (⟨(v i).1, (v i).2⟩ : TreeWordPointIndex (P i)) = v i
    exact Sigma.eta _

/-- At fixed original child placements, the signed printed branch on
the translated prepared words is exactly the finite sum over their
original stencil points. The insertion factorial stays at the parent. -/
theorem printedPreparedBranchAnchor_eq_pointRows_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : Fin (r + 2) → TreeWords) (hl : 1 ≤ l) (q : Probe l (2 * (d + 1)))
    (x : Fin (r + 2) → Position) (t : Position) :
    let O (i : Fin (r + 2)) := (P i).map (translatePrintedWord (x i))
    let degree (v : ∀ i, TreeWordPointIndex (P i)) (i : Fin (r + 2)) :=
      ((P i).get (v i).1).1
    let point (v : ∀ i, TreeWordPointIndex (P i)) (b : PlaneSlot (degree v)) :=
      ((v b.1).2 b.2).val
    (∑ γ : Fin (2 * (d + 1)) → Fin 4,
      preparedParentSignedForestAnchor j z O (preparedParentChargeProbe q γ) t) =
      ∑ v : ∀ i, TreeWordPointIndex (P i),
        printedPreparedPointForestRowOn (j := j) D (z : ℂ) (degree v)
          (fun b => (point v b).2) (fun b => (point v b).1) q
          ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (v i).coefficient) (fun i => x i + t) := by
  classical
  intro O degree point
  let W := ∀ i, Fin (P i).length
  let W' := ∀ i, Fin (O i).length
  let E : W ≃ W' := Equiv.piCongrRight fun i => finCongr
    (List.length_map (f := translatePrintedWord (x i)) (as := P i)).symm
  let M (u : W) (i : Fin (r + 2)) := (P i).get (u i)
  have hM (u : W) (i : Fin (r + 2)) :
      (O i).get (E u i) = translatePrintedWord (x i) (M u i) := by
    simp only [O, List.get_eq_getElem, List.getElem_map, M]
    rfl
  let w₀ : ℂ := (((r + 2).factorial : ℂ)⁻¹)
  let deg (u : W) (i : Fin (r + 2)) := (M u i).1
  let F (u : W) (b : PlaneSlot (deg u)) := (M u b.1).2.field b.2
  let Z (v : ∀ i, TreeWordPointIndex (P i)) := printedPreparedPointForestRowOn (j := j) D (z : ℂ)
    (degree v) (fun b => (point v b).2) (fun b => (point v b).1) q
      (w₀ * ∏ i, (v i).coefficient) (fun i => x i + t)
  let row {g : Fin (r + 2) → ℕ} (H : PlaneSlot g → PlaneField) :=
    ∑ α : PlaneSlot g → Fin 4, ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot g,
      preparedParentChargeFastWeight ⟨g, e, fun _ => (0, 0)⟩ j z α H *
        ∏ i, preparedParentRestoredCellFieldTest D q t i
          (preparedParentChargeComponent (α (e i)) (H (e i)))
  let row' (u : W') :=
    (∏ i, ((O i).get (u i)).2.weight) *
      row (fun b : PlaneSlot (fun i => ((O i).get (u i)).1) => ((O b.1).get (u b.1)).2.field b.2)
  let C (u : W) := w₀ * ∏ i, (M u i).2.weight
  let H (u : W) := row (fun b : PlaneSlot (deg u) => printedFieldTranslate (x b.1) (F u b))
  have hr (u : W) : w₀ * row' (E u) = C u * H u := by
    have ht : (fun i => (O i).get (E u i)) = fun i => translatePrintedWord (x i) (M u i) :=
      funext (hM u)
    have hc := congrArg
      (fun N : Fin (r + 2) → WeightedWord => w₀ * ((∏ i, (N i).2.weight) *
        row (fun b : PlaneSlot (fun i => (N i).1) => (N b.1).2.field b.2))) ht
    exact hc.trans (mul_assoc _ _ _).symm
  have hpoint (u : W) : C u * H u =
      ∑ v : ∀ b, {v // v ∈ (F u b).support}, Z (branchWordPointEquiv P ⟨u, v⟩) := by
    have hp := printedPreparedPointForestRowOn_sum_support (j := j) D (z : ℂ) hz (deg u) (F u) hl q (C u) x t
    have he : C u * H u = _ := hp
    rw [he]
    apply Finset.sum_congr rfl
    intro v _
    have hw : C u * (∏ b : PlaneSlot (deg u), F u b (v b).val) =
        w₀ * ∏ i, ((branchWordPointEquiv P ⟨u, v⟩) i).coefficient := by
      simp only [C, Fintype.prod_sigma, TreeWordPointIndex.coefficient]
      change (w₀ * ∏ i, (M u i).2.weight) * (∏ i, ∏ b, F u ⟨i,b⟩ (v ⟨i,b⟩).val) =
        w₀ * ∏ i, ((M u i).2.weight * ∏ b, F u ⟨i,b⟩ (v ⟨i,b⟩).val)
      rw [Finset.prod_mul_distrib, mul_assoc]
    rw [hw]
    rfl
  rw [preparedParent_chargeSignedForestAnchor_eq_cell D hl j z O q t]
  change (if r + 1 = 0 then _ else (0 : ℂ)) + w₀ * (∑ u : W', row' u) = ∑ v, Z v
  rw [ite_eq_right (Nat.succ_ne_zero r), zero_add, Finset.mul_sum]
  calc
    _ = ∑ u : W, (C u * H u) := (Fintype.sum_equiv E _ _ (fun u => (hr u).symm)).symm
    _ = ∑ u : W, ∑ v : ∀ b, {v // v ∈ (F u b).support}, Z (branchWordPointEquiv P ⟨u, v⟩) :=
      Finset.sum_congr rfl (fun u _ => hpoint u)
    _ = _ := (Fintype.sum_sigma (fun p => Z (branchWordPointEquiv P p))).symm.trans
      (Fintype.sum_equiv (branchWordPointEquiv P) _ _ (fun _ => rfl))

/-- At fixed original child placements, the signed printed branch on
the translated prepared words is exactly the finite sum over their
original stencil points. The insertion factorial stays at the parent. -/
theorem printedPreparedBranchAnchor_eq_pointRows {r j d : ℕ}
    (D : InfraredShellData) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (P : Fin (r + 2) → TreeWords) (q : Probe (j + 1) (2 * (d + 1)))
    (x : Fin (r + 2) → Position) (t : Position) :
    let O (i : Fin (r + 2)) := (P i).map (translatePrintedWord (x i))
    let degree (v : ∀ i, TreeWordPointIndex (P i)) (i : Fin (r + 2)) :=
      ((P i).get (v i).1).1
    let point (v : ∀ i, TreeWordPointIndex (P i)) (b : PlaneSlot (degree v)) :=
      ((v b.1).2 b.2).val
    (∑ γ : Fin (2 * (d + 1)) → Fin 4,
      preparedParentSignedForestAnchor j z O (preparedParentChargeProbe q γ) t) =
      ∑ v : ∀ i, TreeWordPointIndex (P i),
        printedPreparedPointForestRow D (z : ℂ) (degree v)
          (fun b => (point v b).2) (fun b => (point v b).1) q
          ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (v i).coefficient) (fun i => x i + t) :=
  printedPreparedBranchAnchor_eq_pointRows_of_packet_le D z hz P (Nat.succ_pos j) q x t

end TiltedIsing.Impl.Reference.GMT17Printed
