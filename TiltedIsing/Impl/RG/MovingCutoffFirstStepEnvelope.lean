-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MovingFirstIntegrationGaussianReorganization
public import TiltedIsing.Impl.RG.FirstIntegrationFastDecayNode
import Mathlib.Tactic

/-! # A common weighted envelope for moving fast contractions

See the proof of Lemma 5.27 [`lem:moving-first-integration`]. This is the fast-contraction ingredient of
`lem:moving-first-integration#moving-cutoff-first-step`, not the full node.
The constants and positive spatial exponent precede the moving parameter.
The adapted external-leg estimates and their insertion into the canonical
first-step expansion are separate obligations.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The actual moving fast family has one positive weighted summable
majorant for ordinary and every restricted three-neighbor contraction.
The weight includes the traversal-tree reserve `sqrt (1 + |x|)`.
Source: the proof of Lemma 5.27 [`lem:moving-first-integration`]. -/
theorem movingCutoffFirstStep_commonEnvelope
    (source : DressedDispersionSourceFastFamily) :
    ∃ (a G : ℝ) (k : ℤ × ℤ → ℝ), 0 < a ∧ 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight a x * k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight a x * k x) ≤ G ∧
      ∀ y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar,
        (∀ x, ‖dressedSourceFastSpatialMatrixElement source y x‖ ≤ k x) ∧
        (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
          ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement source y
            (fatPatternSymbolNeighbor x r)‖ ≤ k x) := by
  obtain ⟨C,b,hC,hb,hdecay⟩ := source.movingFastCovariance_uniformSpatialDecay
  let f : ℤ × ℤ → ℂ := fun x =>
    (C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) : ℝ)
  have hf (x : ℤ × ℤ) : ‖f x‖ =
      C * Real.exp (-b * Real.sqrt (momentumNorm (x.1,x.2))) := by
    dsimp only [f]
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  obtain ⟨K,hK,hbound⟩ := firstIntegrationExternalWeightedL1_le_of_decay b hb
  have hs : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * ‖f x‖) := by
    apply (hbound 1 C (b/2) 0 (by norm_num) (by norm_num) hC.le
      (by simp) f ?_).1
    intro x
    simp [hf]
  let o : Fin 3 → ℤ × ℤ := ![(0,0),(1,0),(0,1)]
  have ho (r : Fin 3) (x : ℤ × ℤ) : fatPatternSymbolNeighbor x r = x + o r := by
    fin_cases r <;> simp [o, fatPatternSymbolNeighbor]
  let k : ℤ × ℤ → ℝ := fun x => ∑ r : Fin 3, ‖f (fatPatternSymbolNeighbor x r)‖
  have hk (x) : 0 ≤ k x := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hshift (r : Fin 3) : Summable (fun x =>
      firstIntegrationSpatialWeight (b/2) x * ‖f (fatPatternSymbolNeighbor x r)‖) := by
    simp_rw [ho]
    exact firstIntegration_weightedSummable_shift (by positivity) hs (o r)
  have hsum : Summable (fun x => firstIntegrationSpatialWeight (b/2) x * k x) := by
    simpa only [k, Fin.sum_univ_three, mul_add] using
      ((hshift 0).add (hshift 1)).add (hshift 2)
  have htree : Summable (fun x => firstIntegrationTreeSpatialWeight (b/2) x * k x) := by
    apply (hsum.mul_left (Real.exp (b/2))).of_nonneg_of_le
      (fun x => mul_nonneg (Real.exp_pos _).le (hk x))
    intro x
    exact (mul_le_mul_of_nonneg_right
      (firstIntegrationTreeSpatialWeight_le (b/2) (by positivity) x) (hk x)).trans_eq
        (mul_assoc _ _ _)
  let G := (∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x) + 1
  have hmass : 0 ≤ ∑' x, firstIntegrationTreeSpatialWeight (b/2) x * k x :=
    tsum_nonneg fun x => mul_nonneg (Real.exp_pos _).le (hk x)
  refine ⟨b/2,G,k,by positivity,by dsimp [G]; linarith,hk,htree,
    by dsimp [G]; linarith,?_⟩
  intro y
  have hdom (x) : ‖dressedSourceFastSpatialMatrixElement source y x‖ ≤ ‖f x‖ := by
    rw [hf]
    exact hdecay y x
  refine ⟨?_,?_⟩
  · intro x
    apply (hdom x).trans
    have hh := Finset.single_le_sum (fun (r : Fin 3) _ =>
      norm_nonneg (f (fatPatternSymbolNeighbor x r))) (Finset.mem_univ (0 : Fin 3))
    simpa [k,fatPatternSymbolNeighbor] using hh
  · intro J c hc x
    calc
      _ ≤ ∑ r ∈ J, ‖c r * dressedSourceFastSpatialMatrixElement source y
          (fatPatternSymbolNeighbor x r)‖ := norm_sum_le _ _
      _ ≤ ∑ r ∈ J, ‖f (fatPatternSymbolNeighbor x r)‖ := by
        apply Finset.sum_le_sum
        intro r hr
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hc r hr)).trans (hdom _)
      _ ≤ k x := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
        (fun _ _ _ => norm_nonneg _)

end TiltedIsing.Impl.RG

/-!
## HELPER Statement — common moving fast envelope

Verbatim Lean statement:

```lean
theorem movingCutoffFirstStep_commonEnvelope
    (source : DressedDispersionSourceFastFamily) :
    ∃ (a G : ℝ) (k : ℤ × ℤ → ℝ), 0 < a ∧ 0 < G ∧
      (∀ x, 0 ≤ k x) ∧
      Summable (fun x => firstIntegrationTreeSpatialWeight a x * k x) ∧
      (∑' x, firstIntegrationTreeSpatialWeight a x * k x) ≤ G ∧
      ∀ y : DressedSourceParameter source.toSmall.s₀.1 source.toSmall.bStar,
        (∀ x, ‖dressedSourceFastSpatialMatrixElement source y x‖ ≤ k x) ∧
        (∀ (J : Finset (Fin 3)) (c : Fin 3 → ℂ), (∀ r ∈ J, ‖c r‖ ≤ 1) →
          ∀ x, ‖∑ r ∈ J, c r * dressedSourceFastSpatialMatrixElement source y
            (fatPatternSymbolNeighbor x r)‖ ≤ k x)
```

* Source location: the proof of Lemma 5.27 [`lem:moving-first-integration`], the common weighted summable envelope
  for all remaining fast contractions. This helper does not claim the full node.
* Fixed data and smallness: `source : DressedDispersionSourceFastFamily`
  contains the bare dispersion, fixed positive initial scale, and parameter
  ball with the source-derived small-scale bounds.
* Quantifier order: `∃ a G k` precedes `∀ y`; the spatial exponent, mass bound,
  and pointwise majorant are common to the whole closed parameter ball.
* Positivity: `0 < a`, `0 < G`, and `∀ x, 0 ≤ k x`.
* Spatial reserve: the summability and mass clauses use the actual
  `firstIntegrationTreeSpatialWeight a x = exp(a*sqrt(1+|x|))`.
* Ordinary contractions: the first clause after `∀ y` bounds the actual
  source Fourier coefficient `dressedSourceFastSpatialMatrixElement`.
* Transformed contractions: all subsets `J` of the three neighbor directions
  and all coefficients of norm at most one share the same majorant `k`.
  The zero shift includes unchanged complement columns.
* Constants may depend on the fixed source scales; none depends on `y`,
  displacement, subset, or its coefficients. No envelope premise is added.
* External inputs: none for this helper.
* Not asserted: adapted external-cutoff norms, the interior Gram tradeoff,
  the negative fat-node exponent, thin activity, or a bulk interaction bound.
-/
