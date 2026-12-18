-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationFastFourierMoments
public import TiltedIsing.Impl.RG.FirstIntegrationFastContractions
import Mathlib.Tactic

/-! # Common summable majorant for the actual fast propagators

Source node `prop:conditional-first-step#fast-propagator-decay`,
the proof of Proposition 5.12 [`prop:conditional-first-step`]. The cutoff is fixed below a proved
positive boundary scale; constants may depend on that fixed cutoff.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The actual fast Fourier kernel has a finite weighted ℓ¹ norm for
some positive spatial exponent, with no analytic decay premise. -/
theorem firstIntegrationFastKernel_weightedSummable (D : FirstIntegrationCutoff)
    (hd : D.d.1 < firstIntegrationBoundaryScale D.weights) :
    ∃ a : ℝ, 0 < a ∧ Summable
      (fun x => firstIntegrationSpatialWeight a x*‖firstIntegrationFastKernel D x‖) := by
  obtain ⟨C,c,hC,hc,hdecay⟩ := firstIntegrationFastKernel_decay D hd
  obtain ⟨K,hK,hb⟩ := firstIntegrationExternalWeightedL1_le_of_decay c hc
  have hh := hb 1 C (c/2) 0 (by norm_num) (by norm_num) hC.le
    (by simp) (firstIntegrationFastKernel D) (by simpa using hdecay)
  exact ⟨c/2,by positivity,hh.1⟩

/-- Spatial edge weight for the traversal-tree metric in Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. -/
@[expose] noncomputable def firstIntegrationTreeSpatialWeight (a : ℝ) (x : ℤ × ℤ) : ℝ :=
  Real.exp (a*Real.sqrt (1+momentumNorm (x.1,x.2)))

/-- Passing from √|x| to √(1+|x|) costs only a fixed factor in the weighted norm. -/
theorem firstIntegrationTreeSpatialWeight_le (a : ℝ) (ha : 0 ≤ a) (x : ℤ × ℤ) :
    firstIntegrationTreeSpatialWeight a x ≤ Real.exp a*firstIntegrationSpatialWeight a x := by
  have hr := momentumNorm_nonneg ((x.1 : ℝ),(x.2 : ℝ))
  have h₁ := Real.sq_sqrt (show 0 ≤ 1+momentumNorm ((x.1 : ℝ),(x.2 : ℝ)) by linarith)
  have h₂ := Real.sq_sqrt hr
  have h₃ := Real.sqrt_nonneg (1+momentumNorm ((x.1 : ℝ),(x.2 : ℝ)))
  have h₄ := Real.sqrt_nonneg (momentumNorm ((x.1 : ℝ),(x.2 : ℝ)))
  have hs : Real.sqrt (1+momentumNorm ((x.1 : ℝ),(x.2 : ℝ))) ≤
      1+Real.sqrt (momentumNorm ((x.1 : ℝ),(x.2 : ℝ))) := by nlinarith
  unfold firstIntegrationTreeSpatialWeight firstIntegrationSpatialWeight
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hs ha]

/-- `prop:conditional-first-step#fast-propagator-decay`: a fixed
sufficiently small cutoff has one nonnegative translation-invariant
majorant for ordinary and all actual transformed patch contractions.
Its weighted ℓ¹ norm is finite and is not required to be small. -/
theorem firstIntegrationFastPropagatorDecayNode (w : LiquidHoneycombWeights) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ D : FirstIntegrationCutoff, D.weights = w → D.d.1 < d₀ →
    ∃ (a G : ℝ) (k : ℤ × ℤ → ℝ), 0 < a ∧ 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight a x*k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight a x*k x) ≤ G ∧
      (∀ x, ‖firstIntegrationFastKernel D x‖ ≤ k x) ∧
      (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
        ∀ x, ‖∑ r ∈ J, c r*firstIntegrationFastKernel D (fatPatternSymbolNeighbor x r)‖ ≤ k x) ∧
      (∀ (n t : ℕ) (S : SelectedPatchSupport n t) (i : Fin n), S.patch i ≠ none →
        ∀ y, ‖∑ j, selectedPatchMatrix S D.weights j i*
          firstIntegrationFastKernel D (selectedPatchFourierCoord (-S.black j)-y)‖ ≤
            k (selectedPatchFourierCoord (-S.white i)-y)) := by
  refine ⟨firstIntegrationBoundaryScale w,firstIntegrationBoundaryScale_pos w,?_⟩
  intro D hw hd
  have hsmall : D.d.1 < firstIntegrationBoundaryScale D.weights := by simpa only [hw] using hd
  obtain ⟨a,ha,hs⟩ := firstIntegrationFastKernel_weightedSummable D hsmall
  have hk₀ := firstIntegrationFastMajorant_summable_of_fastKernel D a ha.le hs
  have hk : Summable (fun x => firstIntegrationTreeSpatialWeight a x*firstIntegrationFastMajorant D x) := by
    apply (hk₀.mul_left (Real.exp a)).of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (firstIntegrationFastMajorant_nonneg D x))
    intro x
    have hh := mul_le_mul_of_nonneg_right (firstIntegrationTreeSpatialWeight_le a ha.le x)
      (firstIntegrationFastMajorant_nonneg D x)
    exact hh.trans_eq (mul_assoc _ _ _)
  let G := (∑' x, firstIntegrationTreeSpatialWeight a x*firstIntegrationFastMajorant D x)+1
  have hnonneg (x : ℤ × ℤ) :
      0 ≤ firstIntegrationTreeSpatialWeight a x*firstIntegrationFastMajorant D x :=
    mul_nonneg (Real.exp_pos _).le (firstIntegrationFastMajorant_nonneg D x)
  have hG : 0 < G := by
    have hh : 0 ≤ ∑' x, firstIntegrationTreeSpatialWeight a x*firstIntegrationFastMajorant D x := tsum_nonneg hnonneg
    dsimp [G]
    linarith
  refine ⟨a,G,firstIntegrationFastMajorant D,ha,hG,firstIntegrationFastMajorant_nonneg D,
    hk,by dsimp [G]; linarith,firstIntegrationFastMajorant_ordinary_le D,?_,?_⟩
  · exact firstIntegrationFastMajorant_dominates D
  · intro n t S i hi y
    exact firstIntegrationFastMajorant_patch_contraction S D i hi y

end TiltedIsing.Impl.RG
