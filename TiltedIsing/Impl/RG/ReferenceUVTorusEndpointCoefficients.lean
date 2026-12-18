-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusUniformComparison
public import TiltedIsing.Impl.RG.ReferenceUVTorusHigherSourceAnalytic
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceFreeSmallness
import TiltedIsing.Impl.RG.ReferenceUVTorusContractionPairing
import Mathlib.Tactic

/-! # Orderwise coefficients at the matching scale -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem uvJointMass_single_le
    (γ ζ : ℝ≥0∞) (mass : ℕ → ℕ → ℕ → ℝ≥0∞) (r q f : ℕ) :
    γ^r*ζ^q*mass r q f ≤ referenceUV_uvJointMass γ ζ mass := by
  unfold referenceUV_uvJointMass
  exact (ENNReal.le_tsum (f := fun i => γ^r*ζ^q*mass r q i) f).trans
    ((ENNReal.le_tsum (f := fun j => ∑' i, γ^r*ζ^j*mass r j i) q).trans
      (ENNReal.le_tsum (f := fun s => ∑' j, ∑' i, γ^s*ζ^j*mass s j i) r))

/-- At the matching scale, the joint norm bounds the weighted
variation of every individual coupling, source and field degree. -/
theorem referenceUV_torusEndpointCoefficient_weightedVariation_le
    {f q : ℕ} (hf : 2 ≤ f ∧ Even f)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (M n r : ℕ) (κ ε ρ : ℝ) (γ B : ℝ≥0∞)
    (hB : referenceUV_uvNormScale 0 * referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ 0)
      (referenceUV_torusSteinerInputMass L hL v M 0 n κ (referenceUV_fermionFugacity ε 0)) ≤ B)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) :
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    (γ^r * (referenceUV_sourceFugacity ρ 0)^q *
      ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f)) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M 0 n j).variation) ≤ B := by
  classical
  intro j
  let A := referenceUV_fermionFugacity ε 0
  let W (c : Fin q → Bool) (a : Fin f → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(referenceUV_torusCoefficient (r := r) L hL v c a M 0 n j).variation
  have hW : W χ α ≤ ∑ c, ∑ a, W c a :=
    (Finset.single_le_sum (f := W χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ a, W c a) (fun _ _ => zero_le) (Finset.mem_univ χ))
  have h := uvJointMass_single_le γ (referenceUV_sourceFugacity ρ 0)
    (referenceUV_torusSteinerInputMass L hL v M 0 n κ A) r q f
  rw [referenceUV_torusSteinerInputMass, dif_pos hf, ← mul_assoc] at h
  have hscale : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  rw [hscale, one_mul] at hB
  exact (mul_le_mul' le_rfl hW).trans (h.trans hB)

/-- The same extraction after subtracting the actual cutoff kernels.
Their difference is formed before taking total variation. -/
theorem referenceUV_torusEndpointCoefficient_weightedDifference_le
    {f q : ℕ} (hf : 2 ≤ f ∧ Even f)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (M n p r : ℕ) (κ ε ρ : ℝ) (γ B : ℝ≥0∞)
    (hB : referenceUV_torusNormalizedCutoffDifference L hL M 0 n p v κ ε ρ γ ≤ B)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) :
    let j : Fin f ⊕ Fin q := finSumFinEquiv.symm ⟨0, by omega⟩
    (γ^r*(referenceUV_sourceFugacity ρ 0)^q*ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f)) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := r) L hL v χ α M 0 n j -
          referenceUV_torusCoefficient (r := r) L hL v χ α M 0 p j).variation) ≤ B := by
  classical
  intro j
  let A := referenceUV_fermionFugacity ε 0
  let W (c : Fin q → Bool) (a : Fin f → Bool × Bool) :=
    ∫⁻ x, referenceUV_torusSteinerWeight L κ x
      ∂(referenceUV_torusCoefficient (r := r) L hL v c a M 0 n j -
        referenceUV_torusCoefficient (r := r) L hL v c a M 0 p j).variation
  have hW : W χ α ≤ ∑ c, ∑ a, W c a :=
    (Finset.single_le_sum (f := W χ) (fun _ _ => zero_le) (Finset.mem_univ α)).trans
      (Finset.single_le_sum (f := fun c => ∑ a, W c a) (fun _ _ => zero_le) (Finset.mem_univ χ))
  have h := uvJointMass_single_le γ (referenceUV_sourceFugacity ρ 0)
    (referenceUV_torusSteinerInputDifferenceMass L hL v M 0 n p κ A) r q f
  rw [referenceUV_torusSteinerInputDifferenceMass, dif_pos hf, ← mul_assoc] at h
  have hscale : referenceUV_uvNormScale 0 = 1 := by simp [referenceUV_uvNormScale]
  rw [referenceUV_torusNormalizedCutoffDifference, hscale, one_mul] at hB
  exact (mul_le_mul' le_rfl hW).trans (h.trans hB)

end TiltedIsing.Impl.RG
