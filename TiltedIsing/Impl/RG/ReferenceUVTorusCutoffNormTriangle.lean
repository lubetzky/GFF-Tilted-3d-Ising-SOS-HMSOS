-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusDangerousCutoffMemory
import Mathlib.Tactic

/-! # Finite mass of the difference family -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The difference mass is dominated by the sum of the two
absolute masses, even for coefficient measures with atoms. -/
theorem referenceUV_torusSteinerInputDifferenceMass_le_add
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (M : ℕ) (h : ℤ) (n p : ℕ) (κ A : ℝ) (r q f : ℕ) :
    referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ A r q f ≤
      referenceUV_torusSteinerInputMass L hL v M h n κ A r q f +
      referenceUV_torusSteinerInputMass L hL v M h p κ A r q f := by
  classical
  unfold referenceUV_torusSteinerInputDifferenceMass referenceUV_torusSteinerInputMass
  split_ifs <;> try dsimp only
  · rw [← mul_add, ← Finset.sum_add_distrib]
    apply mul_le_mul' le_rfl
    refine Finset.sum_le_sum fun χ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α _ => ?_
    exact (lintegral_mono' VectorMeasure.variation_sub_le le_rfl).trans_eq (lintegral_add_measure _ _ _)
  · rw [add_zero]

/-- Uniform absolute norm bounds give a finite bound for the
full normalized cutoff difference. -/
theorem referenceUV_torusNormalizedCutoffDifference_le_add
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n p : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (κ ε ρ : ℝ) (γ B B' : ℝ≥0∞)
    (hn : referenceUV_uvNormScale h*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h n κ (referenceUV_fermionFugacity ε h)) ≤ B)
    (hp : referenceUV_uvNormScale h*referenceUV_uvJointMass γ (referenceUV_sourceFugacity ρ h)
      (referenceUV_torusSteinerInputMass L hL v M h p κ (referenceUV_fermionFugacity ε h)) ≤ B') :
    referenceUV_torusNormalizedCutoffDifference L hL M h n p v κ ε ρ γ ≤ B+B' := by
  let s := referenceUV_uvNormScale h
  let ζ := referenceUV_sourceFugacity ρ h
  let A := referenceUV_fermionFugacity ε h
  let F (i : ℕ) := referenceUV_torusSteinerInputMass L hL v M h i κ A
  let D := referenceUV_torusSteinerInputDifferenceMass L hL v M h n p κ A
  have H : referenceUV_uvJointMass γ ζ D ≤
      referenceUV_uvJointMass γ ζ (fun r q f => F n r q f+F p r q f) := by
    apply ENNReal.tsum_le_tsum
    intro r
    apply ENNReal.tsum_le_tsum
    intro q
    apply ENNReal.tsum_le_tsum
    intro f
    exact mul_le_mul' le_rfl (referenceUV_torusSteinerInputDifferenceMass_le_add L hL v M h n p κ A r q f)
  have He : referenceUV_uvJointMass γ ζ (fun r q f => F n r q f+F p r q f) =
      referenceUV_uvJointMass γ ζ (F n)+referenceUV_uvJointMass γ ζ (F p) := by
    unfold referenceUV_uvJointMass
    simp only [mul_add, ENNReal.tsum_add]
  change s*referenceUV_uvJointMass γ ζ D ≤ _
  exact (mul_le_mul' le_rfl (H.trans_eq He)).trans
    ((mul_add _ _ _).le.trans (add_le_add hn hp))

end TiltedIsing.Impl.RG
