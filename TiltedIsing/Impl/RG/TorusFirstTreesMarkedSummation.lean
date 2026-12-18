-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesCombinedRootMass
import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import TiltedIsing.Impl.RG.FirstTreesActualActivity
import Mathlib.Tactic

/-! # Summing torus cumulant bounds at an external leg

The positive tree comparison marks an input occurrence using the external
kernel at the specified output leg. The logarithmic factorial cancels the
choice of marked input, as required for the fixed-root bound in the proof of Theorem 5.15 [`thm:torus-first-step`].
-/

public section

namespace TiltedIsing.Impl.RG

open Lozenge
open scoped ENNReal Classical

/-- Charge the internal traversal from the selected-column comparison to
the reserved exponential in the rooted thin or fat rate. -/
theorem torusFirstTrees_rootedMass_chargeInternalTraversal
    {T : RGTorusShape} (activity : RGTorusPattern T → ℝ≥0∞)
    (a v v' : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hreserve : v + 6 * a ≤ v')
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) :
    (∑' P, if x ∈ rgTorusPatternSupport P then
      (activity P * ENNReal.ofReal (Real.exp (2 * a * (3 * (rgTorusPatternSupport P).card)))) *
        TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v)
          (rgTorusPatternSupport P) else 0) ≤
      ∑' P, if x ∈ rgTorusPatternSupport P then
        activity P * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v')
          (rgTorusPatternSupport P) else 0 := by
  have hv' : 0 ≤ v' := by linarith
  apply ENNReal.tsum_le_tsum
  intro P
  by_cases hx : x ∈ rgTorusPatternSupport P
  · simp only [hx, ite_true, ← mul_assoc]
    rw [mul_assoc, firstTreeExpWeight_ofReal v hv, firstTreeExpWeight_ofReal v' hv',
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    calc
      _ = (v + 6 * a) * ((rgTorusPatternSupport P).card : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hreserve (Nat.cast_nonneg _)
  · simp [hx]

/-- Pass from the tuplewise torus spatial or source-Taylor norm to the
absolute connected-series bound at one specified output leg. -/
theorem torusFirstTrees_absoluteMarkedMassSeries_le_of_tupleBound
    {T : RGTorusShape} {F : Finset (RGTorusEdgeOrbit T)}
    (activity : TorusFirstTreesInput T F → ℝ≥0∞)
    (k : QuotientHexVertex (rgPeriodLattice T.basis) →
      QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (hk : ∀ x y, k x y = k y x)
    (leg : QuotientHexVertex (rgPeriodLattice T.basis) → ℝ≥0∞)
    (δ L : ℝ≥0∞) (hδ : δ ≠ ⊤) (hL : L ≠ ⊤)
    (hrow : (∑' x, leg x) ≤ L)
    (hrooted : ∀ x, firstTreePatternSeries (torusFirstTreesInputSupport (F := F))
      activity k x ≤ δ)
    (mass : FirstTreeInputTupleIndex (TorusFirstTreesInput T F) → ℝ≥0∞)
    (htuple : ∀ (r : ℕ) (p : Fin (r+1) → TorusFirstTreesInput T F),
      mass ⟨r, p⟩ ≤ firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p *
        ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), leg x) :
    let series := ∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
      mass i / ((i.1+1).factorial : ℝ≥0∞)
    series ≤ δ * L ∧ series ≠ ⊤ := by
  intro series
  have hdom : series ≤ δ * L := by
    dsimp only [series]
    rw [ENNReal.tsum_sigma']
    calc
      _ ≤ ∑' r : ℕ, (∑' p : Fin (r+1) → TorusFirstTreesInput T F,
          firstTreePatternTupleWeight torusFirstTreesInputSupport activity k p *
            ∑ i, ∑ x ∈ torusFirstTreesInputSupport (p i), leg x) /
          ((r+1).factorial : ℝ≥0∞) := by
        apply ENNReal.tsum_le_tsum
        intro r
        simp only [div_eq_mul_inv, ENNReal.tsum_mul_right]
        exact mul_le_mul_of_nonneg_right (ENNReal.tsum_le_tsum (htuple r)) bot_le
      _ ≤ δ * ∑' x, leg x :=
        firstTreePatternMarkedSeries_bound torusFirstTreesInputSupport activity k hk leg δ hrooted
      _ ≤ δ * L := mul_le_mul_of_nonneg_left hrow bot_le
  exact ⟨hdom, ne_top_of_le_ne_top (ENNReal.mul_ne_top hδ hL) hdom⟩

end TiltedIsing.Impl.RG
