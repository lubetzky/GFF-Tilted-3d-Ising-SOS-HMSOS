-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedActualBranch
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingMixedPlacement
import Mathlib.Tactic

/-! # The joint signed sum over recentered prepared branch placements -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG

/-- Reassembling the original point weights gives the recentered printed
branch on the complete finite polynomials. The resulting joint series
still has the even-start value, with a factor two per fresh child. -/
theorem printedPreparedBranch_recenteredAnchor_hasSum_of_packet_le {r j d l : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (hjl : j + 1 ≤ l) (q : Probe l (2 * (d + 1))) :
    let P := ∀ i, PrintedPreparedBranchPoint a j s w z (children i)
    let B := ∀ i, PrintedPreparedBranchChildPositions j (children i)
    let fresh := Finset.univ.filter (fun i => (children i).isLeft)
    let pointRow (p : P) :=
      printedPreparedPointForestRowOn (j := j + 1) D (z : ℂ) (fun i => branchPointDegree (p i))
        (fun u => (branchPointLeg (p u.1) u.2).2)
        (fun u => (branchPointLeg (p u.1) u.2).1) q
        ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient)
    let anchorRow (u : B × ((Fin (r + 1) → Position) × Position)) :=
      let x : Fin (r + 2) → Position := Fin.cases 0 u.2.1
      let words (i : Fin (r + 2)) :=
        (printedPreparedBranchChildWords a j s w z (children i) (u.1 i)).map (translatePrintedWord (x i))
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        preparedParentSignedForestAnchor (j + 1) z words (preparedParentChargeProbe q γ) u.2.2
    HasSum anchorRow
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        pointRow u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) := by
  classical
  intro P B fresh pointRow anchorRow
  let X := (Fin (r + 1) → Position) × Position
  let K (b : B) := ∀ i, TreeWordPointIndex (printedPreparedBranchChildWords a j s w z (children i) (b i))
  let e : (Σ u : B × X, K u.1) ≃ P × X :=
    ⟨fun v => (fun i => ⟨v.1.1 i, v.2 i⟩, v.1.2),
      fun v => ⟨(fun i => (v.1 i).1, v.2), fun i => (v.1 i).2⟩,
      by rintro ⟨⟨b, x⟩, k⟩; rfl, by rintro ⟨v, x⟩; rfl⟩
  let f (u : P × X) := pointRow u.1 (Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2))
  let val := (2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
    pointRow u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)
  have hf : HasSum f val :=
    printedPreparedBranch_hasSum_of_originalPoints_of_packet_le D a s hZ hD w z hz children hjl q
  apply ((e.hasSum_iff).mpr hf).sigma
  intro u
  have he (i : Fin (r + 2)) :
      (Fin.cases 0 u.2.1 : Fin (r + 2) → Position) i + u.2.2 =
        Fin.cases u.2.2 (fun i => u.2.1 i + u.2.2) i :=
    Fin.cases (zero_add _) (fun _ => rfl) i
  have hrow := printedPreparedBranchAnchor_eq_pointRows_of_packet_le (j := j + 1) D z hz
    (fun i => printedPreparedBranchChildWords a j s w z (children i) (u.1 i))
      (by omega) q (Fin.cases 0 u.2.1) u.2.2
  have hvalue : anchorRow u = ∑ v : K u.1, f (e ⟨u, v⟩) := by
    calc
      anchorRow u = _ := hrow
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        rw [funext he]
        rfl
  rw [hvalue]
  exact hasSum_fintype _

/-- Reassembling the original point weights gives the recentered printed
branch on the complete finite polynomials. The resulting joint series
still has the even-start value, with a factor two per fresh child. -/
theorem printedPreparedBranch_recenteredAnchor_hasSum {r j d : ℕ}
    (D : InfraredShellData) (a : ℝ) (s : ShellHistory j)
    (hZ : ∀ i : Fin (j + 1), 1 + (s i).2 ≠ 0)
    (hD : ∀ i : Fin (j + 1), dressingDefined i.val (s i).2)
    (w z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (children : Fin (r + 2) → Unit ⊕ ShellTree j)
    (q : Probe (j + 2) (2 * (d + 1))) :
    let P := ∀ i, PrintedPreparedBranchPoint a j s w z (children i)
    let B := ∀ i, PrintedPreparedBranchChildPositions j (children i)
    let fresh := Finset.univ.filter (fun i => (children i).isLeft)
    let pointRow (p : P) :=
      printedPreparedPointForestRow D (z : ℂ) (fun i => branchPointDegree (p i))
        (fun u => (branchPointLeg (p u.1) u.2).2)
        (fun u => (branchPointLeg (p u.1) u.2).1) q
        ((((r + 2).factorial : ℂ)⁻¹) * ∏ i, (p i).2.coefficient)
    let anchorRow (u : B × ((Fin (r + 1) → Position) × Position)) :=
      let x : Fin (r + 2) → Position := Fin.cases 0 u.2.1
      let words (i : Fin (r + 2)) :=
        (printedPreparedBranchChildWords a j s w z (children i) (u.1 i)).map (translatePrintedWord (x i))
      ∑ γ : Fin (2 * (d + 1)) → Fin 4,
        preparedParentSignedForestAnchor (j + 1) z words (preparedParentChargeProbe q γ) u.2.2
    HasSum anchorRow
      ((2 : ℂ) ^ fresh.card * ∑' u : P × (Fin (r + 2) → Position),
        pointRow u.1 (fun i => if i ∈ fresh then chartCellDisplacement (u.2 i) else u.2 i)) :=
  printedPreparedBranch_recenteredAnchor_hasSum_of_packet_le D a s hZ hD w z hz children (Nat.le_succ _) q

end TiltedIsing.Impl.Reference.GMT17Printed
