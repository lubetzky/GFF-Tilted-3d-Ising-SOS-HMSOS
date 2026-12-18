-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarRestoredSampling
import Mathlib.Tactic

/-! # Phase factorization of the projected planar sampled kernel

The exterior projection preserves the common product of leg phases. This
holds for arbitrary planar measures, before proving their re-anchoring law.
-/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The exterior average of the phase-free sampled expressions. -/
@[expose] noncomputable def referencePlanar_projectedSampledAmplitude
    (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) →
      VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ) : ℂ :=
  ((n + 1).factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)),
    (Equiv.Perm.sign π : ℂ) *
      (if ∀ i, (a (π i)).2 = JetMultiIndex.zero then
        ((n + 1).factorial : ℂ) * referencePlanar_sampledValue k
          (μ n fun i => (a (π i)).1) (x ∘ π)
       else 0)

/-- On a balanced even word the exterior projection factors into the
phase-free projected sample and the product of its Fermi leg phases. -/
theorem referencePlanar_sampledKernel_phaseFactorization
    (p : Fin 2 → ℝ × ℝ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) →
      VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (h : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)) :
    (referencePlanar_sampledKernel p k μ).value (n + 1) a x =
      referencePlanar_projectedSampledAmplitude k μ n a x *
        ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i).1) (x i) := by
  classical
  rw [referencePlanar_sampledKernel_eq_projected_sampled p k μ n a x h]
  unfold referencePlanar_projectedSampledAmplitude
  rw [mul_assoc, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hp : (∏ i, renormalizedLatticeCharacter
      (referencePlanar_legMomentum p (a (π i)).1) (x (π i))) =
      ∏ i, renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i).1) (x i) :=
    Equiv.prod_comp π (fun i =>
      renormalizedLatticeCharacter (referencePlanar_legMomentum p (a i).1) (x i))
  rw [hp]
  split_ifs <;> simp [mul_assoc]

/-- For balanced even words the sampled kernel's Fermi phases cancel
the colour twist, before periodization or taking absolute values. -/
theorem referencePlanar_sampledKernel_mul_colourTwist
    (p : Fin 2 → ℝ × ℝ) (θ : AddChar (ℤ × ℤ) ℂ) (k : ℝ × ℝ → ℂ)
    (μ : (n : ℕ) → (Fin (n + 1) → Fin 4) →
      VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ)
    (n : ℕ) (a : Fin (n + 1) → JetLeg) (x : Fin (n + 1) → ℤ × ℤ)
    (h : 2 ≤ n + 1 ∧ Even (n + 1) ∧ InfraredBalancedLabels (fun i => (a i).1)) :
    (referencePlanar_sampledKernel p k μ).value (n + 1) a x *
        (∏ i, finiteVolumeBBFColourTwist p θ (a i).1 (x i)) =
      referencePlanar_projectedSampledAmplitude k μ n a x *
        ∏ i, if (a i).1.val % 2 = 0 then (θ (x i))⁻¹ else θ (x i) := by
  rw [referencePlanar_sampledKernel_phaseFactorization p k μ n a x h, mul_assoc,
    referencePlanar_wordPhase_mul_colourTwist]

end TiltedIsing.Impl.RG
