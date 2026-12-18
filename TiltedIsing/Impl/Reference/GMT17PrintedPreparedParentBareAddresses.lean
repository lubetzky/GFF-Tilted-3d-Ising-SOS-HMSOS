-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedBare
public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedEndpoint
import Mathlib.Tactic

/-! # Bare endpoints on the common occurrence addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The first-coordinate span distinguishes the two proper contour
orientations at each length at least three. The degree distinguishes
the plaquette and the lengths of the proper contours. -/
@[expose] noncomputable def printedBareAddress {n : ℕ} (x : Fin n → Position) : BareEndpoint := by
  classical
  exact if n < 6 then .plaquette else
    .contour (if ∃ i j, 1 < (x i).1 - (x j).1 then false else true) (n / 2 - 3)

private theorem printedBareAddress_perm {n : ℕ} (x : Fin n → Position)
    (π : Equiv.Perm (Fin n)) : printedBareAddress (x ∘ π) = printedBareAddress x := by
  have h : (∃ i j : Fin n, 1 < ((x ∘ π) i).1 - ((x ∘ π) j).1) ↔
      ∃ i j : Fin n, 1 < (x i).1 - (x j).1 := by
    constructor
    · rintro ⟨i, j, h⟩
      exact ⟨π i, π j, h⟩
    · rintro ⟨i, j, h⟩
      exact ⟨π.symm i, π.symm j, by simpa using h⟩
  simp only [printedBareAddress, h]

private theorem printedBareAddress_translate {n : ℕ} (x : Fin n → Position)
    (t : Position) : printedBareAddress (fun i => x i + t) = printedBareAddress x := by
  have h (i j : Fin n) : ((x i + t).1 - (x j + t).1) = (x i).1 - (x j).1 := by
    change (x i).1 + t.1 - ((x j).1 + t.1) = _
    abel
  simp only [printedBareAddress, h]

private theorem printedBareAddress_contour (dir : Bool) (m : ℕ) :
    printedBareAddress (contourOffset dir (m + 3)) = .contour dir m := by
  classical
  have hn : ¬ 2 * (m + 3) < 6 := by omega
  have hm : 2 * (m + 3) / 2 - 3 = m := by omega
  simp only [printedBareAddress, ite_eq_right hn, hm]
  cases dir
  · have h : ∃ i j : Fin (2 * (m + 3)),
        1 < (contourOffset false (m + 3) i).1 - (contourOffset false (m + 3) j).1 := by
      refine ⟨⟨4, by omega⟩, 0, ?_⟩
      norm_num [contourOffset, transverseDirection, bondDirection, e₁, e₂, Fin.val_zero]
    rw [ite_eq_left h]
  · have h (i : Fin (2 * (m + 3))) :
        (contourOffset true (m + 3) i).1 = (i.val % 2 : ℕ) := by
      simp [contourOffset, transverseDirection, bondDirection, e₁, e₂]
    have hh : ¬ ∃ i j : Fin (2 * (m + 3)),
        1 < (contourOffset true (m + 3) i).1 - (contourOffset true (m + 3) j).1 := by
      rintro ⟨i, j, hij⟩
      rw [h, h] at hij
      omega
    rw [ite_eq_right hh]

/-- One actual oriented bare endpoint, obtained by restricting the full
cell kernel to its own degree and geometry. On the support of the
bare interaction the addresses are disjoint. -/
@[expose] noncomputable def printedPreparedBareTerm
    (a : ℝ) (e : BareEndpoint) : JetKernel chartCellFermi := by
  classical
  exact
    { value := fun n α x =>
        if printedBareAddress (fun i => chartCellSite (α i).1 (x i)) = e then
          (chartCellBare a).value n α x else 0
      antisymmetric := by
        intro n α x π
        change (if printedBareAddress ((fun i => chartCellSite (α i).1 (x i)) ∘ π) = e then
          (chartCellBare a).value n (α ∘ π) (x ∘ π) else 0) = _
        rw [printedBareAddress_perm, (chartCellBare a).antisymmetric]
        split_ifs <;> simp
      translate := by
        intro n α x t
        simp only [chartCellSite_add, printedBareAddress_translate, (chartCellBare a).translate]
        split_ifs <;> simp
      support := by
        intro n α h x
        simp only [(chartCellBare a).support _ _ h, ite_self] }

/-- The bare address of any ordered translated contour is the printed
one, including both start parities and either proper orientation. -/
theorem BareEndpoint.printedBareAddress_sites (e : BareEndpoint)
    (t : Position) (π : Equiv.Perm (Fin (2 * (e.degree + 1)))) :
    printedBareAddress (fun i => t + e.sites (π i)) = e := by
  simp only [add_comm t, printedBareAddress_translate]
  change printedBareAddress (e.sites ∘ π) = e
  rw [printedBareAddress_perm]
  cases e with
  | plaquette => simp [printedBareAddress, BareEndpoint.degree]
  | contour dir m => exact printedBareAddress_contour dir m

/-- The oriented bare endpoints partition the incoming joined norm
coefficientwise, with the same anchored weight and field factorial. -/
theorem printedPreparedBareTerm_joinedMass (a κ b s : ℝ) :
    (∑' e : BareEndpoint, wickJoinedNormAt (printedPreparedBareTerm a e) κ b s) =
      wickJoinedNormAt (chartCellBare a) κ b s := by
  classical
  unfold wickJoinedNormAt
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro n
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  congr 1
  apply tsum_congr
  intro α
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro x
  let e := printedBareAddress (fun i => chartCellSite (α i).1 (x.val i))
  rw [tsum_eq_single e]
  · simp [printedPreparedBareTerm, e]
  · intro f hf
    have he : printedBareAddress (fun i => chartCellSite (α i).1 (x.val i)) ≠ f := Ne.symm hf
    simp [printedPreparedBareTerm, he]

end TiltedIsing.Impl.Reference.GMT17Printed
