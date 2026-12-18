-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCommonMarkedLeg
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
noncomputable def firstTreeCommonRootLeg (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (root : FieldOccurrence) (x : HexVertex) : ℝ≥0∞ :=
  ENNReal.ofReal (firstTreeCommonMarkedLeg w ζ d a b (x.1-root.2))

theorem firstTreeCommonRootLeg_tsum_le (w : LiquidHoneycombWeights)
    (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) (root : FieldOccurrence) :
    (∑' x : HexVertex, firstTreeCommonRootLeg w ζ d a b root x) ≤
      18*ENNReal.ofReal (Real.exp b) := by
  obtain ⟨hp,_,_⟩ := firstTreeCommonMarkedLeg_bounds w ζ d a b ha hs
  obtain ⟨hsum,hbound⟩ := firstTreeCommonMarkedLeg_translations w ζ d a b ha hs root.2
  have hr : (∑' x : ℤ × ℤ, ENNReal.ofReal
      (firstTreeCommonMarkedLeg w ζ d a b (x-root.2))) ≤
        9*ENNReal.ofReal (Real.exp b) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => hp _) hsum]
    apply (ENNReal.ofReal_le_ofReal hbound).trans_eq
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 9)]
    norm_num
  change (∑' x : (ℤ × ℤ) × Bool, _) ≤ _
  rw [ENNReal.tsum_prod']
  have heq (x : ℤ × ℤ) :
      (∑' c : Bool, firstTreeCommonRootLeg w ζ d a b root (x,c)) =
      2*ENNReal.ofReal (firstTreeCommonMarkedLeg w ζ d a b (x-root.2)) := by
    simp [firstTreeCommonRootLeg,tsum_fintype,two_mul]
  simp_rw [heq,ENNReal.tsum_mul_left]
  calc
    _ ≤ 2*(9*ENNReal.ofReal (Real.exp b)) := mul_le_mul_of_nonneg_left hr bot_le
    _ = _ := by ring

/-- No input-volume factor remains in the all-order marked comparison.
The profile is common to every actual transformed external column. -/
theorem firstTreeCommonOutputRootSeries_bound {P : Type*}
    (support : P → Finset HexVertex) (activity : P → ℝ≥0∞)
    (k : HexVertex → HexVertex → ℝ≥0∞) (hk : ∀ x y, k x y = k y x)
    (w : LiquidHoneycombWeights) (ζ : ℝ × ℝ → ℂ) (d a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel w ζ d 0 x‖)) (root : FieldOccurrence)
    (δ : ℝ≥0∞) (hrooted : ∀ x, firstTreePatternSeries support activity k x ≤ δ) :
    (∑' r : ℕ, (∑' p : Fin (r+1) → P, firstTreePatternTupleWeight support activity k p *
      ∑ i : Fin (r+1), ∑ x ∈ support (p i), firstTreeCommonRootLeg w ζ d a b root x) /
        ((r+1).factorial : ℝ≥0∞)) ≤ δ*(18*ENNReal.ofReal (Real.exp b)) := by
  exact (firstTreePatternMarkedSeries_bound support activity k hk
    (firstTreeCommonRootLeg w ζ d a b root) δ hrooted).trans
      (mul_le_mul_of_nonneg_left (firstTreeCommonRootLeg_tsum_le w ζ d a b ha hs root) bot_le)

/-- For the entire admissible thin/fat family the original output-rooted
labelled series is uniformly finite and arbitrarily small. This is a
positive comparison theorem, not an assertion about the effective
kernel extracted from the actual cumulants. -/
theorem firstTreeAdmissibleCommonRootSeries_small {Ξ : Type} [TopologicalSpace Ξ]
    (F : RGAdmissible Ξ) (K pressure : ℝ) (hP : 0 < pressure)
    (D : FirstIntegrationCutoff) (hd : D.d.val < firstIntegrationBoundaryScale D.weights)
    (ζ : ℝ × ℝ → ℂ) (radius a b : ℝ) (ha : 0 ≤ a)
    (hs : Summable (fun x => firstIntegrationSpatialWeight a x*
      ‖firstIntegrationExternalKernel D.weights ζ radius 0 x‖)) :
    ∃ edgeExponent : ℝ, 0 < edgeExponent ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ F.betaRange,
      ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ root : FieldOccurrence,
      (∑' r : ℕ, (∑' p : Fin (r+1) → RGPlanarPattern,
        firstTreePatternTupleWeight
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure)
          (firstTreeFastEndpointEdges D edgeExponent) p *
        ∑ i : Fin (r+1), ∑ x ∈
          (rgPlanarPatternSupportFinset (p i)).image firstTreePatchVertexEquiv,
            firstTreeCommonRootLeg D.weights ζ radius a b root x) /
          ((r+1).factorial : ℝ≥0∞)) ≤ ENNReal.ofReal ε := by
  obtain ⟨edgeExponent,G,he,hG,hrow,hsmall⟩ :=
    firstTreeAdmissiblePatternSeries_small F K pressure hP D hd
  refine ⟨edgeExponent,he,?_⟩
  intro ε hε
  have hε' : 0 < ε/(18*Real.exp b) := div_pos hε (by positivity)
  filter_upwards [hsmall (ε/(18*Real.exp b)) hε'] with β hβsmall
  intro hβ ξ hξ root
  apply (firstTreeCommonOutputRootSeries_bound _ _ _
    (firstTreeFastEndpointEdges_symm D edgeExponent) D.weights ζ radius a b ha hs root
    (ENNReal.ofReal (ε/(18*Real.exp b))) (fun x => hβsmall hβ ξ hξ x)).trans
  have h18 : ENNReal.ofReal (18 : ℝ) = (18 : ℝ≥0∞) := by norm_num
  rw [← h18]
  rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 18),
    ← ENNReal.ofReal_mul hε'.le]
  apply ENNReal.ofReal_le_ofReal
  exact (div_mul_cancel₀ ε (by positivity : 18*Real.exp b ≠ 0)).le

end TiltedIsing.Impl.RG
