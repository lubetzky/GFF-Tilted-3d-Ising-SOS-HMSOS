-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import Mathlib.Tactic

/-! # Weighted variation of the signed projection -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- The position weight is invariant under permutations of all the slots. -/
theorem referenceUV_torusSteinerWeight_comp_perm {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (κ : ℝ) (e : Equiv.Perm I) (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight L κ (x ∘ e) = referenceUV_torusSteinerWeight L κ x := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
  congr 2
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, hi⟩, fun ⟨i, hi⟩ => ⟨e.symm i, by simpa only [e.apply_symm_apply]⟩⟩

private theorem variation_sum_integral_le {X A : Type*} [MeasurableSpace X]
    (w : X → ℝ≥0∞) (S : Finset A) (μ : A → VectorMeasure X ℂ) :
    (∫⁻ x, w x ∂(∑ i ∈ S, μ i).variation) ≤ ∑ i ∈ S, ∫⁻ x, w x ∂(μ i).variation := by
  exact (lintegral_mono' (VectorMeasure.variation_finsetSum_le S μ) le_rfl).trans_eq
    (lintegral_finsetSum_measure S w (fun i => (μ i).variation))

/-- Signed projection costs at most the average of the weighted norms
of the ordered measures, with both labels and the anchor permuted. -/
theorem referenceUV_symmetrizeCoefficient_steinerVariation_le {f q : ℕ}
    (L : ℝ) [Fact (0 < L)] (κ : ℝ)
    (W : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(referenceUV_symmetrizeCoefficient W χ α j).variation) ≤
      ‖((f.factorial : ℂ) * (q.factorial : ℂ))⁻¹‖ₑ *
        ∑ p : Equiv.Perm (Fin f), ∑ t : Equiv.Perm (Fin q),
          ∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂
            (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).variation := by
  classical
  letI : Nonempty (Fin f ⊕ Fin q) := ⟨j⟩
  let w := referenceUV_torusSteinerWeight (I := Fin f ⊕ Fin q) L κ
  rw [referenceUV_symmetrizeCoefficient, VectorMeasure.variation_smul, lintegral_smul_measure]
  apply mul_le_mul' le_rfl
  refine (variation_sum_integral_le w _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  refine (variation_sum_integral_le w _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  let e := p.sumCongr t
  let K := W (χ ∘ t.symm) (α ∘ p.symm) (e j)
  have he : Measurable (fun x : (Fin f ⊕ Fin q) → ℝ × ℝ => x ∘ e) :=
    Measurable.of_eval (fun i => measurable_pi_apply (e i))
  have hs : ‖(p.sign : ℂ)‖₊ = 1 := by
    rcases Int.units_eq_one_or p.sign with h | h <;> simp [h]
  change (∫⁻ x, w x ∂((p.sign : ℂ) • K.map (fun x => x ∘ e)).variation) ≤
    ∫⁻ x, w x ∂K.variation
  rw [VectorMeasure.variation_smul, lintegral_smul_measure, hs, one_smul]
  refine (lintegral_mono' VectorMeasure.variation_map_le le_rfl).trans_eq ?_
  rw [lintegral_map (referenceUV_torusSteinerWeight_measurable L κ) he]
  exact lintegral_congr (referenceUV_torusSteinerWeight_comp_perm L κ e)

/-- Taking a cutoff difference commutes with the finite signed projection. -/
theorem referenceUV_symmetrizeCoefficient_sub {f q : ℕ}
    (W V : (Fin q → Bool) → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    referenceUV_symmetrizeCoefficient (fun c a p => W c a p - V c a p) χ α j =
      referenceUV_symmetrizeCoefficient W χ α j - referenceUV_symmetrizeCoefficient V χ α j := by
  have hmap (μ ν : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
      (g : ((Fin f ⊕ Fin q) → ℝ × ℝ) → ((Fin f ⊕ Fin q) → ℝ × ℝ)) :
      (μ - ν).map g = μ.map g - ν.map g :=
    map_sub (VectorMeasure.mapGm g) μ ν
  simp only [referenceUV_symmetrizeCoefficient, hmap, smul_sub, Finset.sum_sub_distrib]

end TiltedIsing.Impl.RG
