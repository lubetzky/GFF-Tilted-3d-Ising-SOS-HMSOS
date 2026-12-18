-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedRelativeAnchor
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSignedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshStarts
import Mathlib.Tactic

/-! # The signed forest of one resolved mixed parent word -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- For a fixed original point word in each child, sum all of the
printed parent's retained selections and charge resolutions. The
signed forest uses the original fast complement. Its absolute
anchor sum equals the joint relative and common-anchor sum, and
restricting the fresh starts gives two per fresh child. -/
theorem printedPreparedFreshStarts_hasSum_of_pointForest_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : Fin (r + 2) → ℕ) (fresh : Finset (Fin (r + 2)))
    (hdegree : ∀ i ∈ fresh, degree i = 1)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (hjl : j ≤ l) (q : Probe l (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    let row (x : Fin (r + 2) → Position) := c *
      ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α (field x) *
            ∏ i, preparedParentRestoredCellFieldTest D q 0 i
              (preparedParentChargeComponent (α (e i)) (field x (e i)))
    HasSum (fun p : (Fin (r + 1) → Position) × Position =>
      row (Fin.cases p.2 (fun i => p.1 i + p.2)))
      ((2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i)) := by
  classical
  intro field row
  let V := Fin (r + 2) → Position
  let I := PlaneSlot degree → Fin 4
  let J := Fin (2 * (d + 1)) ↪ PlaneSlot degree
  let A (e : J) : PlaneWickDatum (r + 2) d := ⟨degree, e, fun _ => (0, 0)⟩
  let F (α : I) (e : J) (x : V) := c *
    (preparedParentChargeFastWeight (A e) j z α (field x) *
      ∏ i, preparedParentRestoredCellFieldTest D q 0 i
        (preparedParentChargeComponent (α (e i)) (field x (e i))))
  let ev (x : V) (i : Fin (r + 2)) := if i ∈ fresh then chartCellDisplacement (x i) else x i
  let abs (p : (Fin (r + 1) → Position) × Position) : V := Fin.cases p.2 (fun i => p.1 i + p.2)
  have hev : Function.Injective ev := by
    intro x y he
    funext i
    by_cases hi : i ∈ fresh
    · exact chartCellDisplacement_injective (by simpa only [ev, ite_eq_left hi] using congrFun he i)
    · simpa only [ev, ite_eq_right hi] using congrFun he i
  have hF (α : I) (e : J) : Summable (fun x => F α e (ev x)) ∧
      HasSum (fun p => F α e (abs p)) ((2 : ℂ) ^ fresh.card * ∑' x, F α e (ev x)) := by
    let fast := planeInternalSlots (A e)
    let b (u : PlaneSlot degree) := (α u).val % 2 == 0
    by_cases hEmpty : (planeInternalSlots (A e)).isEmpty
    · have hzero : F α e = fun _ => 0 := by
        funext x
        simp only [F, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz, hEmpty,
          ite_true, zero_mul, mul_zero]
      rw [hzero]
      simp
    by_cases hbal : (fast.filter (fun u => b u == false)).length =
        (fast.filter (fun u => b u == true)).length
    · let W (x : V) (u : PlaneSlot degree) :=
        preparedParentChargeComponent (α u) (field x u)
      let P (x : V) := c * planeExternalSign (A e) *
        planeGroupedConnectedPfaffian (chartNativeFourierLine j z) Sigma.fst fast (W x) *
        ∏ i, preparedParentRestoredCellFieldTest D q 0 i (W x (e i))
      have hFP : F α e = P := by
        funext x
        simp only [F, P, W, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz]
        rw [ite_eq_right hEmpty]
        ring
      rw [hFP]
      exact ⟨(printedPreparedFreshStarts_tsum_of_translatedPointRow_of_packet_le D hj z hz (A e) fresh hdegree
        majorana α offset hlocal hbal hjl q c).1.of_norm.comp_injective hev,
        printedPreparedFreshStarts_hasSum_of_relativePointRow_of_packet_le D hj z hz (A e) fresh hdegree
          majorana α offset hlocal hbal hjl q c⟩
    · have hbad : (fast.filter b).length ≠ (fast.filter (fun u => !b u)).length :=
        fun h => hbal h.symm
      have hzero : F α e = fun _ => 0 := by
        funext x
        simp only [F, preparedParentChargeFastWeight_eq_pfaffian _ _ _ hz,
          preparedParentChargePfaffian_eq_zero_of_fastImbalance (A e) j z hz α (field x) hbad,
          ite_self, mul_zero, zero_mul]
      rw [hzero]
      simp
  have hrow (x : V) : row x = ∑ α : I, ∑ e : J, F α e x := by
    simp only [row, F, Finset.mul_sum]
    rfl
  have hEven := hasSum_sum (s := Finset.univ) fun α : I => fun _ =>
    hasSum_sum (s := Finset.univ) fun e : J => fun _ => (hF α e).1.hasSum
  have hRelative := hasSum_sum (s := Finset.univ) fun α : I => fun _ =>
    hasSum_sum (s := Finset.univ) fun e : J => fun _ => (hF α e).2
  simp_rw [← Finset.mul_sum] at hRelative
  simp only [hrow]
  rw [hEven.tsum_eq]
  exact hRelative

/-- For a fixed original point word in each child, sum all of the
printed parent's retained selections and charge resolutions. The
signed forest uses the original fast complement. Its absolute
anchor sum equals the joint relative and common-anchor sum, and
restricting the fresh starts gives two per fresh child. -/
theorem printedPreparedFreshStarts_hasSum_of_pointForest {r j d : ℕ}
    (D : InfraredShellData) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1)
    (degree : Fin (r + 2) → ℕ) (fresh : Finset (Fin (r + 2)))
    (hdegree : ∀ i ∈ fresh, degree i = 1)
    (majorana : PlaneSlot degree → Fin 4) (offset : PlaneSlot degree → Position)
    (hlocal : ∀ i ∈ fresh, Function.Bijective (fun k => majorana ⟨i, k⟩))
    (q : Probe (j + 1) (2 * (d + 1))) (c : ℂ) :
    let field (x : Fin (r + 2) → Position) (u : PlaneSlot degree) :=
      printedFieldTranslate (x u.1) (planeFieldAt (offset u, majorana u))
    let row (x : Fin (r + 2) → Position) := c *
      ∑ α : PlaneSlot degree → Fin 4,
        ∑ e : Fin (2 * (d + 1)) ↪ PlaneSlot degree,
          preparedParentChargeFastWeight ⟨degree, e, fun _ => (0, 0)⟩ j z α (field x) *
            ∏ i, preparedParentRestoredCellFieldTest D q 0 i
              (preparedParentChargeComponent (α (e i)) (field x (e i)))
    HasSum (fun p : (Fin (r + 1) → Position) × Position =>
      row (Fin.cases p.2 (fun i => p.1 i + p.2)))
      ((2 : ℂ) ^ fresh.card * ∑' x : Fin (r + 2) → Position,
        row (fun i => if i ∈ fresh then chartCellDisplacement (x i) else x i)) :=
  printedPreparedFreshStarts_hasSum_of_pointForest_of_packet_le D hj z hz degree fresh hdegree
    majorana offset hlocal (Nat.le_succ _) q c

end TiltedIsing.Impl.Reference.GMT17Printed
