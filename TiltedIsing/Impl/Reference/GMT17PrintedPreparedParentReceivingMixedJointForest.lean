-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointAnchorMass
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPointAnchorMass
import Mathlib.Tactic

/-! # The joint spatial interchange for the signed mixed parent -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- The signed forest is absolutely summable jointly in the physical anchors
and the inherited point weights, at fixed incoming valences. -/
theorem printedPreparedPointForest_summable_of_fixedDegree_of_packet_le {P : Type} {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : Fin (r + 2) → ℕ)
    (majorana : P → PlaneSlot degree → Fin 4) (offset : P → PlaneSlot degree → Position)
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    let field (p : P) (x : Fin (r + 2) → Position) (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset p u, majorana p u))
    let row (p : P) (x : Fin (r + 2) → Position) := c p *
      ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α (field p x) *
            ∏ i, preparedParentRestoredCellFieldTest D q 0 i
              (preparedParentChargeComponent (α (e i)) (field p x (e i)))
    Summable (fun u : P × (Fin (r + 2) → Position) => ‖row u.1 u.2‖) := by
  classical
  intro field row
  let V := Fin (r + 2) → Position
  let L := PlaneSlot degree → Fin 4
  let E := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let A (e : E) : PlaneWickDatum (r + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let F (α : L) (e : E) (u : P × V) :=
    mixedPointSelectionRow (j := j) D z (A e) (majorana u.1) α (offset u.1) q (c u.1) u.2
  have hF (α : L) (e : E) : Summable (fun u => ‖F α e u‖) := by
    choose K hK₀ hK using fun γ : L =>
      mixedPointSelectionRow_mass_le D hj z hz (A e) γ α hjl q
    apply (summable_prod_of_nonneg (fun _ => norm_nonneg _)).2
    refine ⟨fun p => (hK (majorana p) (offset p) (c p)).1, ?_⟩
    refine (hc.mul_right (∑ γ : L, K γ)).of_nonneg_of_le
      (fun _ => tsum_nonneg fun _ => norm_nonneg _) fun p => ?_
    exact ((hK (majorana p) (offset p) (c p)).2).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (s := Finset.univ) (fun i _ => hK₀ i) (Finset.mem_univ (majorana p)))
      (norm_nonneg _))
  have hrow (u : P × V) : row u.1 u.2 = ∑ α : L, ∑ e : E, F α e u := by
    simp only [row, Finset.mul_sum, F, mixedPointSelectionRow]
    rfl
  have hsum : Summable (fun u : P × V => ‖row u.1 u.2‖) :=
    ((summable_sum fun α _ => summable_sum fun e _ => (hF α e).of_norm).congr
      (fun u => (hrow u).symm)).norm
  exact hsum

/-- The signed forest is absolutely summable jointly in the physical anchors
and the inherited point weights, at fixed incoming valences. -/
theorem printedPreparedPointForest_summable_of_fixedDegree {P : Type} {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : Fin (r + 2) → ℕ)
    (majorana : P → PlaneSlot degree → Fin 4) (offset : P → PlaneSlot degree → Position)
    (q : Probe (j + 1) (2 * (d + 1))) (c : P → ℂ) (hc : Summable fun p => ‖c p‖) :
    let field (p : P) (x : Fin (r + 2) → Position) (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset p u, majorana p u))
    let row (p : P) (x : Fin (r + 2) → Position) := c p *
      ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α (field p x) *
            ∏ i, preparedParentRestoredCellFieldTest D q 0 i
              (preparedParentChargeComponent (α (e i)) (field p x (e i)))
    Summable (fun u : P × (Fin (r + 2) → Position) => ‖row u.1 u.2‖) :=
  printedPreparedPointForest_summable_of_fixedDegree_of_packet_le D hj z hz degree majorana offset
    (Nat.le_succ _) q c hc

end TiltedIsing.Impl.Reference.GMT17Printed
