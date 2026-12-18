-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstStepFamilyMarkedLeg
public import TiltedIsing.Impl.RG.FirstTreesAdmissiblePatternSeries
public import TiltedIsing.Impl.RG.FirstTreesPatternConvolution
import Mathlib.Tactic

/-! # All-order output-rooted comparison with a common external profile

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. The full labelled series, its exact logarithmic
factorial, and every input marking are retained. The normalized common
profile costs only one finite row norm, independently of input volume.
-/

@[expose] public section
open Classical Filter
open scoped BigOperators ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge

/-- The common marked convolution at a physical output root. The two
honeycomb colors have the same spatial profile. -/
noncomputable def firstStepFamilyCommonRootLeg (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a b : ℝ) (root : FieldOccurrence) (x : HexVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (firstStepFamilyCommonMarkedLeg w f a b (x.1-root.2))

theorem firstStepFamilyCommonRootLeg_tsum_le (w : LiquidHoneycombWeights)
    (f : ℤ × ℤ → ℂ) (a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) (root : FieldOccurrence) :
    (∑' x : HexVertex, firstStepFamilyCommonRootLeg w f a b root x) ≤
      18*ENNReal.ofReal (Real.exp b) := by
  obtain ⟨hp,_,_⟩ := firstStepFamilyCommonMarkedLeg_bounds w f a b ha hs
  obtain ⟨hsum,hbound⟩ := firstStepFamilyCommonMarkedLeg_translations w f a b ha hs root.2
  have hr : (∑' x : ℤ × ℤ, ENNReal.ofReal
      (firstStepFamilyCommonMarkedLeg w f a b (x-root.2))) ≤
        9*ENNReal.ofReal (Real.exp b) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => hp _) hsum]
    apply (ENNReal.ofReal_le_ofReal hbound).trans_eq
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  change (∑' x : (ℤ × ℤ) × Bool, _) ≤ _
  rw [ENNReal.tsum_prod']
  have heq (x : ℤ × ℤ) :
      (∑' c : Bool, firstStepFamilyCommonRootLeg w f a b root (x,c)) =
      2*ENNReal.ofReal (firstStepFamilyCommonMarkedLeg w f a b (x-root.2)) := by
    simp [firstStepFamilyCommonRootLeg,tsum_fintype,two_mul]
  simp_rw [heq,ENNReal.tsum_mul_left]
  calc
    _ ≤ 2*(9*ENNReal.ofReal (Real.exp b)) := mul_le_mul_of_nonneg_left hr bot_le
    _ = _ := by ring

/-- No input-volume factor remains in the all-order marked comparison.
The profile is common to every actual transformed external column. -/
theorem firstStepFamilyCommonOutputRootSeries_bound {P : Type*}
    (support : P → Finset HexVertex) (activity : P → ℝ≥0∞)
    (k : HexVertex → HexVertex → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (w : LiquidHoneycombWeights) (f : ℤ × ℤ → ℂ) (a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖f x‖)) (root : FieldOccurrence)
    (δ : ℝ≥0∞) (hrooted : ∀ x, firstTreePatternSeries support activity k x ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), ∑ x ∈ support (p i), firstStepFamilyCommonRootLeg w f a b root x) /
        ((r+1).factorial : ℝ≥0∞)) ≤ δ*(18*ENNReal.ofReal (Real.exp b)) := by
  exact (firstTreePatternMarkedSeries_bound support activity k hk
    (firstStepFamilyCommonRootLeg w f a b root) δ hrooted).trans
      (mul_le_mul_of_nonneg_left (firstStepFamilyCommonRootLeg_tsum_le w f a b ha hs root) bot_le)

end TiltedIsing.Impl.RG
