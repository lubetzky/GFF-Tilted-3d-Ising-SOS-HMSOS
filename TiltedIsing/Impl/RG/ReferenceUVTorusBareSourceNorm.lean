-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBareSourceEndpoint
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Uniform norm of the uncontracted source endpoint -/

public section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace TiltedIsing.Impl.RG

/-- The spatial weight at a tuple of coincident positions is one. -/
theorem referenceUV_torusSteinerWeight_zero {I : Type*} [Fintype I] [Nonempty I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) :
    referenceUV_torusSteinerWeight L κ (0 : I → ℝ × ℝ) = 1 := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  let z := referenceUV_toSquareTorus L (0 : ℝ × ℝ)
  have h : (Finset.univ : Finset I).image (fun _ => z) = {z} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨_,he⟩ => he.symm, fun he => ⟨Classical.choice inferInstance, he.symm⟩⟩
  change ENNReal.ofReal (referenceUV_steinerWeight κ ((Finset.univ : Finset I).image (fun _ => z))) = _
  rw [h]
  simp [referenceUV_steinerWeight, referenceUV_steinerLength_singleton]

/-- The bare source's weighted norm equals its total variation,
because all the variation is at the common origin. -/
theorem referenceUV_torusCoefficient_bareSource_steiner_eq_variation
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (κ : ℝ) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j : Fin 2 ⊕ Fin 1) :
    let W := referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂W.variation) = W.variation Set.univ := by
  intro W
  have h₀ : ∀ᵐ x ∂W.variation, x = 0 := by
    rw [ae_iff]
    exact (VectorMeasure.variation_apply_eq_zero (measurableSet_singleton (0 :
      (Fin 2 ⊕ Fin 1) → ℝ × ℝ)).compl).mpr fun A hA hAm =>
      referenceUV_torusCoefficient_bareSource_apply_eq_zero L hL v χ α M h n j A hAm
        (fun h => (hA h) (Set.mem_singleton _))
  have hw : (fun x => referenceUV_torusSteinerWeight L κ x) =ᵐ[W.variation] fun _ => 1 := by
    filter_upwards [h₀] with x hx
    rw [hx, referenceUV_torusSteinerWeight_zero]
  rw [lintegral_congr_ae hw, lintegral_const, one_mul]

/-- The total color budget of the bare source is bounded by one
absolute finite constant, uniformly in the geometry and the cutoff. -/
theorem referenceUV_torusCoefficient_bareSource_summedNorm_uniform :
    ∃ C : ℝ≥0, ∀ (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (κ : ℝ)
      (v : ReferenceUVSquareTorus L → ℂ) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin 2 ⊕ Fin 1),
      (∑ χ : Fin 1 → Bool, ∑ α : Fin 2 → Bool × Bool,
        ∫⁻ x, referenceUV_torusSteinerWeight L κ x
          ∂(referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j).variation) ≤ (C : ℝ≥0∞) := by
  classical
  let W (j : Fin 2 ⊕ Fin 1) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :=
    referenceUV_torusCoefficient (r := 0) 1 (by norm_num) (fun _ => 0) χ α 0 0 0 j
  let c (j : Fin 2 ⊕ Fin 1) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :=
    (W j χ α).variation Set.univ
  have hc (j : Fin 2 ⊕ Fin 1) (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) : c j χ α ≠ ⊤ :=
    (referenceUV_torusCoefficient_finiteVariation (r := 0) 1 (by norm_num) (fun _ => 0)
      χ α 0 0 0 j).measure_univ_lt_top.ne
  let C : ℝ≥0 := ∑ j, ∑ χ, ∑ α, (c j χ α).toNNReal
  refine ⟨C, ?_⟩
  intro L _ hL κ v M h n j
  have H (χ : Fin 1 → Bool) (α : Fin 2 → Bool × Bool) :
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x
        ∂(referenceUV_torusCoefficient (r := 0) L hL v χ α M h n j).variation) = c j χ α := by
    rw [referenceUV_torusCoefficient_bareSource_steiner_eq_variation L hL κ v χ α M h n j]
    exact congrArg (fun ν : VectorMeasure ((Fin 2 ⊕ Fin 1) → ℝ × ℝ) ℂ => ν.variation Set.univ)
      (referenceUV_torusCoefficient_bareSource_geometryIndependent L 1 hL (by norm_num)
        v (fun _ => 0) χ α M 0 h 0 n 0 j)
  simp_rw [H]
  have hC : (C : ℝ≥0∞) = ∑ j, ∑ χ, ∑ α, c j χ α := by
    simp only [C, ENNReal.coe_finsetSum, ENNReal.coe_toNNReal (hc _ _ _)]
  rw [hC]
  exact Finset.single_le_sum
    (f := fun j : Fin 2 ⊕ Fin 1 => ∑ χ, ∑ α, c j χ α)
    (fun _ _ => bot_le) (Finset.mem_univ j)

end TiltedIsing.Impl.RG
