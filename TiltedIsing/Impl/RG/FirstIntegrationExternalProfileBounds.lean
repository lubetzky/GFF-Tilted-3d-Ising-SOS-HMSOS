-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstIntegrationExternalProfiles
import Mathlib.Tactic

/-! # Uniform external-profile decay and weighted norm

Step 1 of the proof of Proposition 5.12 [`st:first-external`]. This completes the Fourier-and-summation argument for
uniform normalized profiles. The two physical profiles ζ_d and μζ_d
must still be connected to this interface before claiming the source node.
-/

public section
open Classical MeasureTheory
open scoped ContDiff FourierTransform
namespace TiltedIsing.Impl.RG

/-- Whole-plane and torus Fourier integrals coincide when the symbol
vanishes outside the fundamental momentum square. -/
theorem firstIntegration_normalizedInverse_eq (f : ℝ × ℝ → ℂ)
    (hf : ∀ k, k ∉ momentumSquare → f k = 0) (x : ℤ × ℤ) :
    normalizedFourierInverse f x = shellInverseFourierInterpolation f (x.1,x.2) := by
  unfold normalizedFourierInverse shellInverseFourierInterpolation
  apply congrArg (fun z : ℂ => (((2*Real.pi)^2 : ℝ)⁻¹) • z)
  apply integral_congr_ae
  filter_upwards [] with k
  by_cases hk : k ∈ momentumSquare
  · simp only [hk,↓reduceIte,momentumPairing]
  · simp [hk,hf k hk]

/-- Uniform Gevrey profiles give both source estimates, with constants
before the scale, Fourier center, amplitude order and weight exponent.
The weighted series is proved absolutely summable. -/
theorem firstIntegrationExternalProfile_bounds {ι : Type*}
    (f : ι → ℝ × ℝ → ℂ) (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hs : ∀ i, Function.support (f i) ⊆ Metric.closedBall (0 : ℝ × ℝ) 2)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hj : ∀ i q a b, ‖shellMultiPartial (f i) (a,b) q‖ ≤
      A*B^(a+b)*(Nat.factorial (a+b) : ℝ)^2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (i : ι) (d : ℝ), 0 < d → d ≤ 1 →
      ∀ (j : ℕ) (p : ℝ × ℝ) (a : ℝ), a ≤ c*Real.sqrt d/2 →
      let k := fun x : ℤ × ℤ =>
        shellInverseFourierInterpolation (firstIntegrationRescaledSymbol (f i) d j p) (x.1,x.2)
      (∀ x, ‖k x‖ ≤ C*d^(j+2)*Real.exp (-c*Real.sqrt (d*momentumNorm (x.1,x.2)))) ∧
      Summable (fun x => firstIntegrationSpatialWeight a x*‖k x‖) ∧
      firstIntegrationExternalWeightedL1 a k ≤ C*d^j := by
  obtain ⟨C,c,hC,hc,hdecay⟩ := firstIntegrationRescaledSymbol_decay f hf hs hA hB hj
  obtain ⟨K,hK,hsum⟩ := firstIntegrationExternalWeightedL1_le_of_decay c hc
  refine ⟨max C (K*C),c,lt_of_lt_of_le hC (le_max_left _ _),hc,?_⟩
  intro i d hd hd₁ j p a ha
  obtain ⟨ht,hbound⟩ := hsum d C a j hd hd₁ hC.le ha _
    (fun x => hdecay i d hd j p (x.1,x.2))
  refine ⟨?_,ht,hbound.trans ?_⟩
  · intro x
    exact (hdecay i d hd j p (x.1,x.2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (by positivity)) (by positivity))
  · exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end TiltedIsing.Impl.RG
