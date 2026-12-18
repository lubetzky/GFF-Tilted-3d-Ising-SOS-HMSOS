-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilySourceBridge
import TiltedIsing.Impl.RG.FirstTreesConvolutionBudgets
import Mathlib.Tactic.Ring

/-! # Weighted sums of the original moving slow rows -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Lozenge

/-- The original, untransformed row has a weighted sum bounded uniformly
over its finite output window (the proof of Proposition 5.12 [`prop:conditional-first-step`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]).
Both colors use the same moving exterior kernel bound. -/
theorem firstStepFamilyPatchOriginalExternal_weighted_budget
    {ι V : Type*} [Fintype V] [LinearOrder V] {n t : V → ℕ} {d : ℕ}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (S : ∀ v, SelectedPatchSupport (n v) (t v)) (x : FirstTreePatchLabel n)
    (site : Fin d → HexCoord) (hinj : Function.Injective site)
    {b c : ℝ} (hb : 0 ≤ b) (hba : b ≤ C.externalExponent) (hc : 0 ≤ c) :
    let u := if x.2 then selectedPatchFourierCoord (-(S x.1.1).white x.1.2)
      else selectedPatchFourierCoord (-(S x.1.1).black x.1.2)
    let r := firstTreePatchLegScale C.scale c x
    (∑ j : Fin (2 * d), ‖firstStepFamilyPatchOriginalExternal S K q c site x j‖ *
      Real.exp (b * occurrenceEdgeCost (0, u) (0, firstTreeOutputCoordinate site j))) ≤
        r * (2 * Real.exp b * C.externalMass) := by
  intro u r
  have hr : 0 ≤ r := firstTreePatchLegScale_nonneg C.scale c hc x
  let f := K.externalKernel q
  obtain ⟨hbsum, hbmono⟩ := firstTreeExternalWeightedL1_mono f C.externalExponent b hba
    (K.external_summable q)
  have hfinite := firstTreeFiniteConvolution_weighted_sum_le f b hb hbsum
    (fun i : Fin d => ((0 : Fin 4), site i)) hinj ((0 : Fin 4), u)
  have hsum : (∑ i : Fin d, ‖f (u - site i)‖ *
      Real.exp (b * occurrenceEdgeCost (0, u) (0, site i))) ≤
      Real.exp b * C.externalMass :=
    hfinite.trans (mul_le_mul_of_nonneg_left (hbmono.trans (K.external_mass q)) (Real.exp_pos _).le)
  have hrow (j : Fin (2 * d)) :
      ‖firstStepFamilyPatchOriginalExternal S K q c site x j‖ ≤
        r * ‖f (u - firstTreeOutputCoordinate site j)‖ := by
    have h := firstTreeTwoColourVector_norm_le site u f r hr x.2 j
    cases hx : x.2 <;>
      simpa only [firstStepFamilyPatchOriginalExternal, f, u, r, firstTreePatchLegScale,
        hx, Bool.false_eq_true, ite_false, ite_true] using h
  calc
    _ ≤ ∑ j : Fin (2 * d), r * (‖f (u - firstTreeOutputCoordinate site j)‖ *
          Real.exp (b * occurrenceEdgeCost (0, u) (0, firstTreeOutputCoordinate site j))) := by
      apply Finset.sum_le_sum
      intro j _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hrow j) (Real.exp_pos _).le
    _ = r * (2 * ∑ i : Fin d, ‖f (u - site i)‖ *
          Real.exp (b * occurrenceEdgeCost (0, u) (0, site i))) := by
      rw [← Finset.mul_sum]
      congr 1
      exact firstTreeOutputCoordinate_sum site
        (fun z => ‖f (u - z)‖ * Real.exp (b * occurrenceEdgeCost (0, u) (0, z)))
    _ ≤ r * (2 * (Real.exp b * C.externalMass)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) hr
    _ = _ := by ring

end TiltedIsing.Impl.RG
