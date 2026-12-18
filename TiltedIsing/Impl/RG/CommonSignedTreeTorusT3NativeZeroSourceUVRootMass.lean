-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
public import TiltedIsing.Impl.Transfer.WitnessFirstStepVacuumRoots
import Mathlib.Tactic

/-! # Summing source-free ultraviolet histories rooted at a cell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Lozenge Transfer
open scoped ENNReal

/-- Sum a source-free tuple bound over all orders and labelled
histories attached to a finite set of root vertices. A tuple that
contains a root is paid for by the sum over its incident vertices,
with the original connected factorial. The rooted tree estimate
then charges only the number of possible root vertices. -/
theorem vacuumRootedHistory_mass_le_of_tupleBounds
    {P X : Type*} (support : P → Finset X) (root : Finset X)
    (activity : P → ℝ≥0∞) (line : X → X → ℝ≥0∞)
    (hsymm : ∀ x y, line x y = line y x)
    (D rate : ℝ≥0∞) (hrooted : ∀ x, firstTreePatternSeries support activity line x ≤ D)
    (I : (k : ℕ) → (Fin (k+1) → P) → Type*)
    (row : (k : ℕ) → (p : Fin (k+1) → P) → I k p → ℂ)
    (hrow : ∀ k p, (∑' h, ENNReal.ofReal ‖row k p h‖) ≤
      if ∃ v, ∃ x ∈ root, x ∈ support (p v) then
        rate * (firstTreePatternTupleWeight support activity line p / ((k+1).factorial : ℝ≥0∞))
      else 0) :
    (∑' i : Σ k, Σ p, I k p, ENNReal.ofReal ‖row i.1 i.2.1 i.2.2‖) ≤
      rate * (D * (root.card : ℝ≥0∞)) := by
  let leg (x : X) : ℝ≥0∞ := if x ∈ root then 1 else 0
  have hLeg : (∑' x, leg x) = (root.card : ℝ≥0∞) := by
    rw [tsum_eq_sum (s := root) (fun x hx => ite_eq_right hx)]
    exact (Finset.sum_congr rfl (fun x hx => ite_eq_left hx)).trans (by simp)
  have hmajorant (k : ℕ) (p : Fin (k+1) → P) :
      (∑' h, ENNReal.ofReal ‖row k p h‖) ≤
      rate * (firstTreePatternTupleWeight support activity line p *
        (∑ v, ∑ x ∈ support (p v), leg x) / ((k+1).factorial : ℝ≥0∞)) := by
    refine (hrow k p).trans ?_
    split_ifs with h
    · obtain ⟨v, x, hx, hs⟩ := h
      have hin : leg x ≤ ∑ y ∈ support (p v), leg y :=
        Finset.single_le_sum (f := leg) (fun _ _ => bot_le) hs
      have hout : (∑ y ∈ support (p v), leg y) ≤ ∑ w, ∑ y ∈ support (p w), leg y :=
        Finset.single_le_sum (f := fun w => ∑ y ∈ support (p w), leg y)
          (fun _ _ => bot_le) (Finset.mem_univ v)
      have hlo : 1 ≤ ∑ w, ∑ y ∈ support (p w), leg y :=
        (show 1 ≤ leg x by simp [leg, hx]).trans (hin.trans hout)
      exact mul_le_mul_of_nonneg_left (ENNReal.div_le_div_right
        (le_mul_of_one_le_right bot_le hlo) _) bot_le
    · exact bot_le
  let majorant (k : ℕ) (p : Fin (k+1) → P) :=
    firstTreePatternTupleWeight support activity line p * (∑ v, ∑ x ∈ support (p v), leg x)
  have horder (k : ℕ) :
      (∑' i : Σ p, I k p, ENNReal.ofReal ‖row k i.1 i.2‖) ≤
        rate * ((∑' p, majorant k p) / ((k+1).factorial : ℝ≥0∞)) := by
    rw [ENNReal.tsum_sigma']
    refine (ENNReal.tsum_le_tsum (hmajorant k)).trans_eq ?_
    change (∑' p, rate * (majorant k p / ((k+1).factorial : ℝ≥0∞))) = _
    rw [ENNReal.tsum_mul_left]
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_sigma']
  refine (ENNReal.tsum_le_tsum horder).trans ?_
  rw [ENNReal.tsum_mul_left, ← hLeg]
  exact mul_le_mul_of_nonneg_left
    (firstTreePatternMarkedSeries_bound support activity line hsymm leg D hrooted) bot_le

/-- Apportioning a native torus vacuum history at a cell uses precisely
the two vertices over that cell, even if different tuple inputs share
one of them. -/
theorem physicalT3_nativeUVRoot_mem_iff
    {T : RGTorusShape} (p : FirstTreeInputTupleIndex
      (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))))
    (x : HexCoord ⧸ rgPeriodLattice T.basis) :
    x ∈ witnessFirstStepVacuumCells p ↔
      ∃ v, ∃ a ∈ ({(x, false), (x, true)} : Finset (QuotientHexVertex (rgPeriodLattice T.basis))),
        a ∈ torusFirstTreesInputSupport (p.2 v) := by
  constructor
  · intro h
    obtain ⟨⟨a, color⟩, ha, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp ha
    exact ⟨v, (a, color), by cases color <;> simp, hv⟩
  · rintro ⟨v, a, ha, hv⟩
    have hax : a.1 = x := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> rfl
    exact Finset.mem_image.mpr
      ⟨a, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ _, hv⟩, hax⟩

end TiltedIsing.Impl.RG.Packet3
