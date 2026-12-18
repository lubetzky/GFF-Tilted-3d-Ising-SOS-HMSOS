-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothedScalarProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSmoothingLinear
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import Mathlib.Tactic

/-! # Source symmetrization in the smoothed scalar norm -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

private theorem finTwo_choices (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> decide

private theorem finTwo_perm_choices (p : Equiv.Perm (Fin 2)) :
    (p 0 = 0 ∧ p 1 = 1) ∨ (p 0 = 1 ∧ p 1 = 0) := by
  have h : p 0 ≠ p 1 := fun he => (by decide : (0 : Fin 2) ≠ 1) (p.injective he)
  rcases finTwo_choices (p 0) with h₀ | h₀ <;> rcases finTwo_choices (p 1) with h₁ | h₁
  · exact (h (h₀.trans h₁.symm)).elim
  · exact Or.inl ⟨h₀,h₁⟩
  · exact Or.inr ⟨h₀,h₁⟩
  · exact (h (h₀.trans h₁.symm)).elim

/-- After smoothing by an even potential, permuting the two surviving
sources preserves the signed displacement up to reflection and costs
at most the same scalar edge norm. -/
theorem referenceUV_torusScalarSmoothDisplacement_permute_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ x, v (-x) = v x)
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation]
    (μ : VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (p : Equiv.Perm (Fin 0)) (t : Equiv.Perm (Fin 2)) :
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let w := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(S (μ.map (fun x => x ∘ p.sumCongr t))).variation) ≤
      ∫⁻ z, w z ∂(S μ).variation := by
  intro S w
  let X := (Fin 0 ⊕ Fin 2) → ℝ × ℝ
  let G := ReferenceUVSquareTorus L
  let D := referenceUV_torusScalarDisplacement L
  let P (x : X) := x ∘ p.sumCongr t
  let ρ := (volume : Measure G).withDensityᵥ v
  have hP : Measurable P := Measurable.of_eval fun i => measurable_pi_apply (p.sumCongr t i)
  have hD : Measurable D := referenceUV_torusScalarDisplacement_measurable L
  have hPmap := referenceUV_vectorMeasure_map_comp μ P D hP hD
  have H : S (μ.map P) = referenceUV_torusScalarConvolution L ((μ.map P).map D) ρ :=
    referenceUV_torusScalarSmoothDisplacement_apply L ρ _
  have H' : S μ = referenceUV_torusScalarConvolution L (μ.map D) ρ :=
    referenceUV_torusScalarSmoothDisplacement_apply L ρ _
  change (∫⁻ z, w z ∂(S (μ.map P)).variation) ≤ _
  rw [H, H', hPmap]
  rcases finTwo_perm_choices t with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · have h : D ∘ P = D := by
      funext x
      simp [Function.comp_apply, D, P, referenceUV_torusScalarDisplacement, h₀,h₁]
    rw [h]
  · have h : D ∘ P = Neg.neg ∘ D := by
      funext x
      let Q := referenceUV_toSquareTorus L
      change Q (x (.inr (t 1))-x (.inr (t 0))) = -Q (x (.inr 1)-x (.inr 0))
      rw [h₀,h₁]
      change Q (x (.inr 0)-x (.inr 1)) = Q (-(x (.inr 1)-x (.inr 0)))
      rw [neg_sub]
    rw [h, ← referenceUV_vectorMeasure_map_comp μ D Neg.neg hD measurable_neg]
    have he := referenceUV_torusScalarConvolution_map_neg L (μ.map D) ρ
    rw [referenceUV_torusPotentialDensity_map_neg_eq L v hv hev] at he
    rw [← he]
    exact referenceUV_torusScalarEdgeVariation_map_neg_le L κ _

private theorem weightedVariation_finsetSum_le {X A : Type*} [MeasurableSpace X]
    (w : X → ℝ≥0∞) (F : Finset A) (μ : A → VectorMeasure X ℂ) :
    (∫⁻ x, w x ∂(∑ i ∈ F, μ i).variation) ≤ ∑ i ∈ F, ∫⁻ x, w x ∂(μ i).variation :=
  (lintegral_mono' (VectorMeasure.variation_finsetSum_le F μ) le_rfl).trans_eq
    (lintegral_finsetSum_measure F w (fun i => (μ i).variation))

set_option backward.isDefEq.respectTransparency false in
/-- The scalar smoothing norm is controlled by the projection's
average of ordered input norms. The cutoff difference can be used
as an ordered input because both operations are complex linear. -/
theorem referenceUV_torusScalarSmoothDisplacement_project_le
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ x, v (-x) = v x)
    [IsFiniteMeasure ((volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ v).variation]
    (W : (Fin 2 → Bool) → (Fin 0 → Bool × Bool) → (Fin 0 ⊕ Fin 2) →
      VectorMeasure ((Fin 0 ⊕ Fin 2) → ℝ × ℝ) ℂ)
    (hW : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (χ : Fin 2 → Bool) (α : Fin 0 → Bool × Bool) (j : Fin 0 ⊕ Fin 2) :
    let S := referenceUV_torusScalarSmoothDisplacement L (volume.withDensityᵥ v)
    let w := referenceUV_torusScalarEdgeWeight L κ
    (∫⁻ z, w z ∂(S (referenceUV_symmetrizeCoefficient W χ α j)).variation) ≤
      ‖((2 : ℂ)⁻¹)‖ₑ *
        ∑ p : Equiv.Perm (Fin 0), ∑ t : Equiv.Perm (Fin 2),
          ∫⁻ z, w z ∂(S (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j))).variation := by
  classical
  intro S w
  have hs (p : Equiv.Perm (Fin 0)) : (p.sign : ℂ) = 1 := by
    rw [Subsingleton.elim p 1, Equiv.Perm.sign_one]
    simp
  have hc : ((↑(0 : ℕ).factorial : ℂ) * ↑(2 : ℕ).factorial)⁻¹ = (2 : ℂ)⁻¹ := by
    norm_num [Nat.factorial]
  unfold referenceUV_symmetrizeCoefficient
  simp only [map_smul, map_sum, hs, one_smul, hc, VectorMeasure.variation_smul,
    lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul]
  apply mul_le_mul' le_rfl
  refine (weightedVariation_finsetSum_le w _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (weightedVariation_finsetSum_le w _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  have := hW (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
  exact referenceUV_torusScalarSmoothDisplacement_permute_le L κ v hv hev _ p t

end TiltedIsing.Impl.RG
