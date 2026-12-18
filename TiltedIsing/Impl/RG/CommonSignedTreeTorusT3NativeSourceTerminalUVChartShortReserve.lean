-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortEndpointCaps
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldSplitShortEndpointCaps
import TiltedIsing.Impl.RG.TorusFirstTreesSourceSaturation
import Mathlib.Tactic

/-! # Spend the projected short cap at the smooth chart weights -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped ENNReal Classical

/-- The slot reserve attached to the projected patch cap pays both the
weighted endpoint support and the degree price of the short smooth row.
This estimate includes the free-source branch. -/
theorem physicalT3_uvShortSmooth_rootedCap_of_slotReserve
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (A : TorusFirstTreesInput T J → ℝ≥0∞) (δ : ℝ≥0∞)
    {t K κ s η v : ℝ} (hreserve : t*K + 2*κ*Real.sqrt s ≤ η)
    (hA : ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      A p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ) :
    let n (p : TorusFirstTreesInput T J) := ((physicalTorusOuterWords (fun _ : Fin 1 => p) 0).length : ℝ)
    let activity p := ENNReal.ofReal (Real.exp (-η * n p)) * A p
    let base p := ENNReal.ofReal (Real.exp ((t*K) * n p + 2*κ*Real.sqrt s*(torusFirstTreesInputSupport p).card)) *
      activity p
    ∀ x, (∑' p, if x ∈ torusFirstTreesInputSupport p then
      base p * TiltedIsing.Impl.rootedTreeExpWeight (ENNReal.ofReal v) (torusFirstTreesInputSupport p)
      else 0) ≤ δ := by
  intro n activity base x
  have hn (p : TorusFirstTreesInput T J) : (torusFirstTreesInputSupport p).card = (n p : ℝ) := by
    have h := rgTorusPatternSupport_card (torusFirstTreesInputPattern p)
    rw [torusFirstTrees_inputPattern_support] at h
    rw [h]
    dsimp only [n, physicalTorusOuterWords]
    norm_cast
    simp [torusFirstTreesPatternWord, List.length_flatMap, torusFirstTreesPatternEdgeWord,
      rgTorusPatternSize, Nat.mul_comm]
  refine (ENNReal.tsum_le_tsum fun p => ?_).trans (hA x)
  split_ifs
  · apply mul_le_mul' _ le_rfl
    dsimp only [base, activity]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine (mul_le_mul' ?_ (le_refl (A p))).trans_eq (one_mul _)
    rw [← ENNReal.ofReal_one, ← Real.exp_zero]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hn p]
    have hn₀ : 0 ≤ n p := Nat.cast_nonneg _
    linarith only [mul_le_mul_of_nonneg_right hreserve hn₀]
  · exact le_rfl

/-- Remove the slot reserve already attached to the cap on a projected
patch. The source charge stays in both sums, including at a free edge. -/
theorem physicalT3_uvShortSmooth_patchCost_le_of_slotReserve
    {T : RGTorusShape} {J : Finset (RGTorusEdgeOrbit T)}
    (x : TorusFirstTreesInput T J) (P : TorusFirstTreesPlanarInput)
    (hi : Set.InjOn (quotientHex (rgPeriodLattice T.basis)) (P.support : Set HexVertex))
    (hproj : x.map id Subtype.val = P.project T hi)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (η : ℝ)
    (charge : Bool → ℝ) (A : ℝ≥0∞) :
    let size tag := ((vacuumPlanarInputPatch L M tag P).1 : ℝ)
    let n := ((physicalTorusOuterWords (fun _ : Fin 1 => x) 0).length : ℝ)
    (∑ tag, ENNReal.ofReal (charge tag * Real.exp (5*η*size tag))) ≤ A →
    (∑ tag, ENNReal.ofReal (charge tag * Real.exp (3*η*size tag))) ≤
      ENNReal.ofReal (Real.exp (-η*n)) * A := by
  intro size n hA
  refine (le_of_eq ?_).trans (mul_le_mul' le_rfl hA)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro tag _
  have hn : n = 2 * size tag := projectedShortWordLength x P hi hproj L M tag
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), hn]
  congr 1
  rw [show 3*η*size tag = -η*(2*size tag) + 5*η*size tag by ring, Real.exp_add]
  ring

end TiltedIsing.Impl.RG.Packet3
