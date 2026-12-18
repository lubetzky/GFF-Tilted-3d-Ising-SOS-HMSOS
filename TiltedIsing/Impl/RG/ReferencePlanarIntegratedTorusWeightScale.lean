-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarTorusHistoryWeightScale
public import TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import all TiltedIsing.Impl.RG.ReferencePlanarIntegratedHistory
import Mathlib.Tactic

/-! # Weighted torus history pairings of incoming coefficient products -/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

open Grassmann

set_option backward.isDefEq.respectTransparency false in
/-- After the Haar area of the common translation is removed, a tested
torus history is bounded by the product of incoming weighted variations.
The spatial weight scale can be capped independently of the Gram factor
and the shell line masses. -/
theorem referencePlanar_torusHistory_integrated_mass_le_of_weightScale
    (cstar : ℝ) (hcstar : 0 < cstar) :
    ∃ C B κ₀ : ℝ, 0 < C ∧ 0 < B ∧ 0 < κ₀ ∧
      ∀ {r q n q' d : ℕ} (a : GaussianOccurrenceFamily (Fin (r+1)) (q+q+n))
      (ha : ∀ i, Even (a.words i).length) (hn : Even n)
      (e : Fin n → GeneratorSpace d) (u : Finset (Fin (2*d)))
      (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (σ : ℝ) [Fact (0 < σ * L)],
      1 ≤ L → h ≤ M → cstar ≤ L * (2 : ℝ)^h → 0 < σ → σ ≤ (2 : ℝ)^h →
      ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      ∀ (χ ψ : Fin q → Bool)
      (f g : Fin (r+1) → ℕ) [∀ i, Nonempty (Fin (f i) ⊕ Fin (g i))]
      (pick : Fin (q+q+n) ≃ Σ i, Fin (f i)),
      (∀ k, a.owner k = (pick k).1) →
      ∀ (src : Fin q' → Σ i, Fin (g i)) (j : Fin n ⊕ Fin q')
      (F : ((Fin n ⊕ Fin q') → ℝ × ℝ) → ℂ) (_hF : Measurable F) (K : ℝ), 0 ≤ K →
      (∀ x, ‖F x‖ₑ ≤ ENNReal.ofReal K *
        referenceUV_torusSteinerWeight (σ * L) κ (fun i => σ • x i)) →
      ∀ (root : Fin (r+1)) (z₀ : ReferenceUVSquareTorus L)
      (μ : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ℂ)
      [∀ i, IsFiniteMeasure (μ i).variation],
      let I := {i : Fin (r+1) // i ≠ root}
      let extend (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1)) :=
        if hi : i ≠ root then z ⟨i, hi⟩ else z₀
      let shifted (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ)
          (z : I → ReferenceUVSquareTorus L) (i : Fin (r+1))
          (k : Fin (f i) ⊕ Fin (g i)) := pos i k + referenceUV_squareCellLift L (extend z i)
      let weight (i : Fin (r+1)) (x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :=
        referenceUV_torusSteinerWeight (σ * L) κ (fun j => σ • x j)
      let A := ‖(monomialBasis d).coord u (ExteriorAlgebra.ιMulti ℂ n e)‖
      let T pos := ∫ z, referencePlanar_torusHistoryTest a e u H.1.val H.2.val L hL M (h-1) 1
        χ ψ f g pick src j F (shifted pos z)
        ∂Measure.pi (fun _ : I => (volume : Measure (ReferenceUVSquareTorus L)))
      let ν := referenceUV_coefficientProduct μ
      let B₀ := ContinuousLinearMap.mul ℝ ℂ
      ν.Integrable T ∧
      ‖∫ᵛ x, T x ∂[B₀; ν]‖ₑ ≤
        (ENNReal.ofReal (K * ((C*(2 : ℝ)^h)^(q-H.1.val.toList.length) * A)) *
          ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h))) *
          ∏ i, ∫⁻ x, weight i x ∂(μ i).variation := by
  classical
  obtain ⟨C, B, κ₀, hC, hB, hκ₀, hmass⟩ := referencePlanar_torusHistory_pinned_absMass_le_of_weightScale
    cstar hcstar
  refine ⟨C, B, κ₀, hC, hB, hκ₀, ?_⟩
  intro r q n q' d a ha hn e u H L _ hL M h σ _ hL₁ hh hstop hσ hσs κ hκ hκ₀' χ ψ
    f g _ pick hOwner src j F hF K hK hFw root z₀ μ _ I extend shifted weight A T ν B₀
  let s := (2 : ℝ)^h
  have : Nonempty (Fin n ⊕ Fin q') := ⟨j⟩
  obtain ⟨K₀, hK₀, hW₀⟩ := referencePlanar_torusSteinerWeight_bounded (I := Fin n ⊕ Fin q') (σ*L) κ
  have hFb (x) : ‖F x‖ ≤ K*K₀ := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK hK₀)).mp
    rw [ofReal_norm, ENNReal.ofReal_mul hK]
    exact (hFw x).trans (mul_le_mul' le_rfl (hW₀ _))
  have : IsFiniteMeasure ν.variation := referenceUV_coefficientProduct_finite _
  have hshift :
      Measurable (fun p : (∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) ×
        (I → ReferenceUVSquareTorus L) => shifted p.1 p.2) := by
    apply Measurable.of_eval
    intro i
    apply Measurable.of_eval
    intro j
    apply Measurable.add
    · have hi : Measurable (fun x : (∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) => x i) :=
        measurable_pi_apply i
      have hj : Measurable (fun x : (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ => x j) :=
        measurable_pi_apply j
      exact (hj.comp hi).comp measurable_fst
    · refine (referenceUV_squareCellLift_measurable L).comp ?_
      change Measurable ((fun y : I → ReferenceUVSquareTorus L => extend y i) ∘ Prod.snd)
      apply Measurable.comp _ measurable_snd
      by_cases hi : i ≠ root
      · simpa only [extend, dite_eq_left hi] using
          (measurable_pi_apply (⟨i, hi⟩ : I) :
            Measurable (fun y : I → ReferenceUVSquareTorus L => y ⟨i, hi⟩))
      · simp only [extend, dite_eq_right hi]
        exact measurable_const
  have hTi : ν.Integrable T :=
    torusHistory_pinned_integrable a e u H.1.val H.2.val L hL M h χ ψ f g pick src j F
      H.1.property hL₁ hF (K*K₀) hFb ν (fun p => shifted p.1 p.2) hshift
  let C₀ := ENNReal.ofReal (K * ((C*s)^(q-H.1.val.toList.length) * A)) *
    ∏ _ : I, ENNReal.ofReal (B * (2 : ℝ)^(-h))
  have hw (i : Fin (r+1)) : Measurable (weight i) :=
    (referenceUV_torusSteinerWeight_measurable (σ*L) κ).comp
      (Measurable.of_eval fun j => (measurable_pi_apply j).const_smul σ)
  have hT (pos : ∀ i, (Fin (f i) ⊕ Fin (g i)) → ℝ × ℝ) :
      ‖T pos‖ₑ ≤ C₀ * ∏ i, weight i (pos i) := by
    refine (enorm_integral_le_lintegral_enorm _).trans ?_
    have hd := hmass a ha hn e u H L hL M h σ hL₁ hh hstop hσ hσs κ hκ hκ₀'
      χ ψ f g pick hOwner src j F K hK hFw pos root z₀
    dsimp only at hd
    refine hd.trans_eq ?_
    let W (i : Fin (r+1)) := referenceUV_steinerWeight κ
      (Finset.univ.image fun k => referenceUV_toSquareTorus (σ*L) (σ • pos i k))
    have hW (i : Fin (r+1)) : 0 ≤ W i := by unfold W referenceUV_steinerWeight; positivity
    have hw' (i : Fin (r+1)) : weight i (pos i) = ENNReal.ofReal (W i) := rfl
    simp only [hw', ← ENNReal.ofReal_prod_of_nonneg (fun i _ => hW i), C₀]
    rw [ENNReal.ofReal_mul (mul_nonneg hK (Finset.prod_nonneg fun i _ => hW i)),
      ENNReal.ofReal_mul hK, ENNReal.ofReal_mul hK]
    ring
  refine ⟨hTi, ?_⟩
  have Hbound := referencePlanar_historyProduct_pair_sub_enorm_le_of_majorant μ T (fun _ => 0)
    weight hw 1 C₀ ENNReal.one_ne_top hTi (integrable_zero _ _ _) (Eventually.of_forall fun x => by
      simpa only [one_mul, sub_zero] using hT x)
  simpa only [one_mul, VectorMeasure.integral_zero, sub_zero] using Hbound

end TiltedIsing.Impl.RG
