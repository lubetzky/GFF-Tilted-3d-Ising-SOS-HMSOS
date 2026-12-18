-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredSourceProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSingleMarkedReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVComplexContractionPairing
import Mathlib.Tactic

/-! # Pairing a restored source product with an exterior word -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Exterior word of one incoming coefficient with its marked
source held aside for the interaction potential. -/
@[expose] noncomputable def referenceUV_exteriorMarkedWord {f q d : ℕ}
    (β : Fin f → Bool × Bool) (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (φ : Fin q → ℝ × ℝ → ℂ) (x : (Fin f ⊕ Fin (q+1)) → ℝ × ℝ) : Algebra d :=
  (∏ i, φ i (x (Sum.inr (Fin.castAdd 1 i)))) •
    ExteriorAlgebra.ιMulti ℂ f (fun i => Q (β i) (x (.inl i)))

/-- The signed exterior pairing of the product acts on the exterior
product of the two incoming test words. -/
theorem referenceUV_exteriorCoefficientTest_mergeSourceProduct
    {f₁ f₂ q₁ q₂ d : ℕ} (u : Finset (Fin (2*d)))
    (β₁ : Fin f₁ → Bool × Bool) (β₂ : Fin f₂ → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (x : (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) (y : (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) :
    referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ₁ φ₂)
      (referenceUV_mergeSourceProduct x y) =
      (monomialBasis d).coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ x * referenceUV_exteriorMarkedWord β₂ Q φ₂ y) := by
  let D (i : Fin f₁) := Q (β₁ i) (x (.inl i))
  let E (i : Fin f₂) := Q (β₂ i) (y (.inl i))
  have he : (fun i => Q (Fin.append β₁ β₂ i) (referenceUV_mergeSourceProduct x y (.inl i))) =
      Fin.append D E := by
    funext i
    refine Fin.addCases (motive := fun i =>
      Q (Fin.append β₁ β₂ i) (referenceUV_mergeSourceProduct x y (.inl i)) = Fin.append D E i) ?_ ?_ i
    · intro i; simp [D, referenceUV_mergeSourceProduct]
    · intro i; simp [E, referenceUV_mergeSourceProduct]
  unfold referenceUV_exteriorCoefficientTest referenceUV_exteriorMarkedWord
  rw [Fin.prod_univ_add, he]
  simp only [Fin.append_left, Fin.append_right, referenceUV_mergeSourceProduct, Sum.elim_inr,
    Fin.addCases_left, Fin.addCases_right, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
    smul_eq_mul]
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  dsimp only [D, E]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Testing the restored product of two coefficients retains both
marked source positions and the exact exterior product of the
surviving tests. The density is integrated on the full product measure. -/
theorem referenceUV_restoredSourceProduct_pair_exterior
    {f₁ f₂ q₁ q₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (v : ReferenceUVSquareTorus L → ℂ)
    (hv : Continuous v)
    (μ : VectorMeasure ((Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ) ℂ)
    (ν : VectorMeasure ((Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (u : Finset (Fin (2*d)))
    (β₁ : Fin f₁ → Bool × Bool) (β₂ : Fin f₂ → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (hQ : ∀ a, Continuous (Q a)) (hQB : ∀ a, ∃ K, ∀ x, ‖Q a x‖ ≤ K)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Measurable (φ₁ i)) (hφ₂ : ∀ i, Measurable (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    let T := referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ₁ φ₂)
    (∫ᵛ x, T x ∂[B; referenceUV_restoredSourceProduct L v μ ν]) =
      ∫ᵛ p, (monomialBasis d).coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ p.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ p.2) *
        v (referenceUV_toSquareTorus L (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
        ∂[B; μ.prod ν B] := by
  intro B T
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let Z := (Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ
  let D (p : X × Y) := v (referenceUV_toSquareTorus L
    (p.1 (.inr (Fin.last q₁)) - p.2 (.inr (Fin.last q₂))))
  let keep (p : X × Y) : Z := referenceUV_mergeSourceProduct p.1 p.2
  have hD : Measurable D := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    (((measurable_pi_apply _).comp measurable_fst).sub ((measurable_pi_apply _).comp measurable_snd)))
  obtain ⟨K₀,hK₀⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hi : (μ.prod ν B).Integrable D := Integrable.of_bound hD.aestronglyMeasurable K₀
    (Filter.Eventually.of_forall fun _ => hK₀ _ (Set.mem_univ _))
  have hkeep : Measurable keep := referenceUV_mergeSourceProduct_measurable
  have hφ (i : Fin (q₁+q₂)) : Measurable (Fin.append φ₁ φ₂ i) := by
    refine Fin.addCases (motive := fun i => Measurable (Fin.append φ₁ φ₂ i)) ?_ ?_ i
    · intro i; simpa using hφ₁ i
    · intro i; simpa using hφ₂ i
  have hb (i : Fin (q₁+q₂)) (x : ℝ × ℝ) : ‖Fin.append φ₁ φ₂ i x‖ ≤ 1 := by
    refine Fin.addCases (motive := fun i => ‖Fin.append φ₁ φ₂ i x‖ ≤ 1) ?_ ?_ i
    · intro i; simpa using hb₁ i x
    · intro i; simpa using hb₂ i x
  obtain ⟨hT,K,hK⟩ := referenceUV_exteriorCoefficientTest_measurable_bounded u
    (Fin.append β₁ β₂) Q hQ hQB (Fin.append φ₁ φ₂) hφ hb
  change (∫ᵛ x, T x ∂[B; ((μ.prod ν B).withDensity D B).map keep]) = _
  rw [referenceUV_pair_weightedPushforward _ _ hi _ hkeep T hT K hK]
  apply VectorMeasure.integral_congr_ae
  filter_upwards [] with p
  rw [show T (keep p) = _ from referenceUV_exteriorCoefficientTest_mergeSourceProduct u β₁ β₂ Q φ₁ φ₂ p.1 p.2]

end TiltedIsing.Impl.RG
