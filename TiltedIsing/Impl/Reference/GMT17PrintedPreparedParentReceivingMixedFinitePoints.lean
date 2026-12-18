-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorRepin
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedAnchorRepin
import Mathlib.Tactic

/-! # Finite stencil expansion of a mixed printed forest before taking norms -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

private theorem pointField_sum_support (F : PlaneField) :
    (∑ u : {u // u ∈ F.support}, F u.val • planeFieldAt u.val) = F := by
  classical
  rw [← Finset.sum_subtype F.support (fun _ => Iff.rfl)
    (fun u => F u • planeFieldAt u)]
  simp only [planeFieldAt, Finsupp.smul_single_one]
  exact Finsupp.sum_single F

/-- Evaluating all ordered selections of the translated finite fields is
the sum of the same signed forest on the original point occurrences.
The physical anchor is restored only after all retained fields have been
selected. This identity includes every point of a prepared stencil. -/
theorem printedPreparedPointForestRowOn_sum_support {r j d l : ℕ}
    (D : InfraredShellData) (z : ℂ) (hz : ‖z‖ < 1) (degree : Fin (r + 2) → ℕ)
    (F : PlaneSlot degree → PlaneField) (hl : 1 ≤ l) (q : Probe l (2 * (d + 1)))
    (c : ℂ) (x : Fin (r + 2) → Position) (t : Position) :
    let G (b : PlaneSlot degree) := printedFieldTranslate (x b.1) (F b)
    c * (∑ α : PlaneSlot degree → Fin 4,
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
        preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α G *
          ∏ i, preparedParentRestoredCellFieldTest D q t i
            (preparedParentChargeComponent (α (e i)) (G (e i)))) =
      ∑ u : ∀ b, {u // u ∈ (F b).support},
        printedPreparedPointForestRowOn (j := j) D z degree (fun b => (u b).val.2) (fun b => (u b).val.1) q
          (c * ∏ b, F b (u b).val) (fun i => x i + t) := by
  classical
  intro G
  let E := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let A (e : E) : PlaneWickDatum (r + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let L := preparedParentRestoredCellFieldTest D q t
  let M : MultilinearMap ℂ (fun _ : PlaneSlot degree => PlaneField) ℂ :=
    ∑ e : E, anchoredSelection (A e) (chartNativeFourierLine j z) L
  have hM (H : PlaneSlot degree → PlaneField) : M H =
      ∑ α : PlaneSlot degree → Fin 4, ∑ e : E, preparedParentChargeFastWeight (A e) j z α H *
        ∏ i, L i (preparedParentChargeComponent (α (e i)) (H (e i))) := by
    have hs (e : E) := anchoredSelection_chargeSum (j := j) (A e) z hz L H
    simp only [M, _root_.sum_apply, hs]
    rw [Finset.sum_comm]
  let U (b : PlaneSlot degree) := {u // u ∈ (F b).support}
  let g (b : PlaneSlot degree) (u : U b) :=
    F b u.val • printedFieldTranslate (x b.1) (planeFieldAt u.val)
  have hg (b : PlaneSlot degree) : (∑ u, g b u) = G b := by
    simp only [G, g, ← map_smul, ← map_sum]
    rw [pointField_sum_support (F b)]
  have hmap := M.map_sum g
  simp only [hg, g, M.map_smul_univ, smul_eq_mul] at hmap
  rw [← hM G, hmap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [printedPreparedPointForestRowOn_eq_relativeAnchor (j := j) D z hz _ _ _ hl]
  rw [hM]
  simp only [L, mul_assoc]
  rfl

/-- Evaluating all ordered selections of the translated finite fields is
the sum of the same signed forest on the original point occurrences.
The physical anchor is restored only after all retained fields have been
selected. This identity includes every point of a prepared stencil. -/
theorem printedPreparedPointForestRow_sum_support {r j d : ℕ}
    (D : InfraredShellData) (z : ℂ) (hz : ‖z‖ < 1) (degree : Fin (r + 2) → ℕ)
    (F : PlaneSlot degree → PlaneField) (q : Probe (j + 1) (2 * (d + 1)))
    (c : ℂ) (x : Fin (r + 2) → Position) (t : Position) :
    let G (b : PlaneSlot degree) := printedFieldTranslate (x b.1) (F b)
    c * (∑ α : PlaneSlot degree → Fin 4,
      ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
        preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α G *
          ∏ i, preparedParentRestoredCellFieldTest D q t i
            (preparedParentChargeComponent (α (e i)) (G (e i)))) =
      ∑ u : ∀ b, {u // u ∈ (F b).support},
        printedPreparedPointForestRow D z degree (fun b => (u b).val.2) (fun b => (u b).val.1) q
          (c * ∏ b, F b (u b).val) (fun i => x i + t) :=
  printedPreparedPointForestRowOn_sum_support (j := j) D z hz degree F (Nat.succ_pos j) q c x t

end TiltedIsing.Impl.Reference.GMT17Printed
