-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVMarkedProductMeasure
public import TiltedIsing.Impl.RG.ReferenceUVTorusExteriorSourceProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusTraceProductReadout
import Mathlib.Tactic

/-! # The full measure on a marked source -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- The pointwise cumulant with one inserted source, after testing
all remaining sources and surviving fermion slots. -/
@[expose] noncomputable def referenceUV_torusOneMarkedCumulant
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) : Algebra d :=
  let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
  let φ₀ := Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ))
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
  let W := fun i => referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ₀ i x ∂μ i)
  let mark := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  gaussianCovarianceJointCumulant C
    (Function.update W mark (referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)))

set_option backward.isDefEq.respectTransparency false in
/-- The marked point remains a variable in the cumulant, and its
dependence is continuous. -/
theorem referenceUV_torusOneMarkedCumulant_continuous
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    Continuous (referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω) := by
  unfold referenceUV_torusOneMarkedCumulant
  dsimp only
  apply referenceUV_gaussianCumulant_continuous_of_words
  intro i
  by_cases hi : i = (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  · subst i
    simp only [Function.update_self]
    let D := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let E : Algebra D →L[ℂ] GaussianExternalAlgebra D d :=
      (referenceUV_externalSubstitution P).toLinearMap.toContinuousLinearMap
    exact E.continuous.comp (referenceUV_densityOnTorus_continuous L hL M ω)
  · simp only [Function.update_of_ne hi]
    exact continuous_const

/-- Each exterior coordinate of a marked test word is integrable for
any finite coefficient measure under the bounded probe conditions. -/
theorem referenceUV_exteriorMarkedWord_coord_integrable
    {q d : ℕ} (u : Finset (Fin (2*d))) (β : Fin u.card → Bool × Bool)
    (Q : (Bool × Bool) → (ℝ × ℝ) → GeneratorSpace d)
    (hQ : ∀ a, Continuous (Q a)) (hQB : ∀ a, ∃ K, ∀ x, ‖Q a x‖ ≤ K)
    (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (μ : VectorMeasure ((Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) ℂ)
    [IsFiniteMeasure μ.variation] :
    μ.Integrable (fun x => (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x)) := by
  let keep (x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) (i : Fin u.card ⊕ Fin q) :=
    x (i.map id (Fin.castAdd 1))
  have hkeep : Measurable keep := Measurable.of_eval fun i => measurable_pi_apply _
  obtain ⟨hm,K,hK⟩ := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ hφ hb
  have he (x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ) :
      (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x) =
        referenceUV_exteriorCoefficientTest u β Q φ (keep x) := by
    simp only [keep, referenceUV_exteriorMarkedWord, referenceUV_exteriorCoefficientTest,
      map_smul, smul_eq_mul, Sum.map_inl, Sum.map_inr, id_eq]
  rw [show (fun x => (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x)) =
    fun x => referenceUV_exteriorCoefficientTest u β Q φ (keep x) from funext he]
  exact Integrable.of_bound (hm.comp hkeep).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x => hK (keep x))

set_option backward.isDefEq.respectTransparency false in
/-- A tested incoming coefficient has an explicit marginal on the
marked source. The sum over fermion words and the normalized cumulant
density agree as measures, including on the coincidence sets. -/
theorem referenceUV_torusOneMarkedSource_marginal
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin (q+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' := Fin.addCases χ (fun _ : Fin 1 => ω)
    let mark := fun x : (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ =>
      referenceUV_toSquareTorus L (x (.inr (Fin.last q)))
    let F := referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω
    let c := ((r.factorial : ℂ) * ((q+1).factorial : ℂ))⁻¹
    (∑ β, ((referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j).withDensity
      (fun x => (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x))
      (ContinuousLinearMap.mul ℝ ℂ)).map mark) =
      (volume : Measure (ReferenceUVSquareTorus L)).withDensityᵥ
        (fun z => c * (monomialBasis d).coord u (F z)) := by
  classical
  intro Q χ' mark F c
  let X := (Fin u.card ⊕ Fin (q+1)) → ℝ × ℝ
  let W (β : Fin u.card → Bool × Bool) :=
    referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n j
  let keep (x : X) (i : Fin u.card ⊕ Fin q) := x (i.map id (Fin.castAdd 1))
  let A (β : Fin u.card → Bool × Bool) (x : X) :=
    (monomialBasis d).coord u (referenceUV_exteriorMarkedWord β Q φ x)
  have hA (β : Fin u.card → Bool × Bool) (x : X) :
      A β x = referenceUV_exteriorCoefficientTest u β Q φ (keep x) := by
    simp only [A, keep, referenceUV_exteriorMarkedWord, referenceUV_exteriorCoefficientTest,
      map_smul, smul_eq_mul, Sum.map_inl, Sum.map_inr, id_eq]
  have hmark : Measurable mark := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let B := P.toContinuousLinearMap
    exact ⟨‖B‖*K, fun x => (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  haveI (β : Fin u.card → Bool × Bool) : IsFiniteMeasure (W β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ' β M h n j
  have hi β : (W β).Integrable (A β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb (W β)
  let B := ((monomialBasis d).coord u).toContinuousLinearMap
  have hF : Continuous F := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ φ P ω
  have hF' : Integrable (fun z => c * B (F z)) :=
    (continuous_const.mul (B.continuous.comp hF)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∑ β, ((W β).withDensity (A β) _).map mark) = _
  apply referenceUV_markedMeasure_eq_density_of_tests W mark hmark A hi _ _ hF'
  intro t ht htb
  let ψ (z : ReferenceUVSquareTorus L) := (t z : ℂ)
  have hψ : Continuous ψ := Complex.continuous_ofReal.comp ht
  have hψb (z : ReferenceUVSquareTorus L) : ‖ψ z‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (htb z).1]
    exact (htb z).2
  have H := referenceUV_torusRestoredCoefficient_pair_oneMarkedSource (r := r)
    L hL M h n v hv hev χ φ hφ hb u j P ω ψ hψ hψb
  change (∑ β, ∫ᵛ x, ψ (mark x) * referenceUV_exteriorCoefficientTest u β Q φ (keep x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; W β]) =
    c * B (∫ z, ψ z • F z) at H
  simp_rw [hA]
  refine H.trans ?_
  have hInt : Integrable (fun z => ψ z • F z) :=
    (hψ.smul hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← B.integral_comp_comm hInt, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [map_smul, smul_eq_mul]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- A product of two exterior coordinates of actual source kernels
has the joint-potential pairing of their two marked cumulants.
The normalization is the product of the two incoming factorials. -/
theorem referenceUV_torusMarkedSourceProduct_pair_coords
    {r₁ r₂ q₁ q₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1)
    (u₁ u₂ : Finset (Fin (2*d)))
    (j₁ : Fin u₁.card ⊕ Fin (q₁+1)) (j₂ : Fin u₂.card ⊕ Fin (q₂+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ₁' := Fin.addCases χ₁ (fun _ : Fin 1 => true)
    let χ₂' := Fin.addCases χ₂ (fun _ : Fin 1 => false)
    let W₁ := fun β => referenceUV_torusRestoredCoefficient (r := r₁) L hL v χ₁' β M h n j₁
    let W₂ := fun β => referenceUV_torusRestoredCoefficient (r := r₂) L hL v χ₂' β M h n j₂
    let a₁ := fun (β : Fin u₁.card → Bool × Bool) x => (monomialBasis d).coord u₁ (referenceUV_exteriorMarkedWord β Q φ₁ x)
    let a₂ := fun (β : Fin u₂.card → Bool × Bool) x => (monomialBasis d).coord u₂ (referenceUV_exteriorMarkedWord β Q φ₂ x)
    let F := referenceUV_torusOneMarkedCumulant (r := r₁) L hL M h n v χ₁ φ₁ P true
    let G := referenceUV_torusOneMarkedCumulant (r := r₂) L hL M h n v χ₂ φ₂ P false
    let c₁ := ((r₁.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹
    let c₂ := ((r₂.factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹
    (∑ β₁, ∑ β₂, ∫ᵛ z, v (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁))) -
                           referenceUV_toSquareTorus L (z.2 (.inr (Fin.last q₂)))) *
      (a₁ β₁ z.1 * a₂ β₂ z.2) ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, v (z.1-z.2) * ((c₁ * (monomialBasis d).coord u₁ (F z.1)) *
                                   (c₂ * (monomialBasis d).coord u₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ a₁ a₂ F G c₁ c₂
  let X := (Fin u₁.card ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin u₂.card ⊕ Fin (q₂+1)) → ℝ × ℝ
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let v' (z : S × S) := v (z.1-z.2)
  let F' (z : S) := c₁ * (monomialBasis d).coord u₁ (F z)
  let G' (z : S) := c₂ * (monomialBasis d).coord u₂ (G z)
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hv' : Measurable v' := hv.measurable.comp (measurable_fst.sub measurable_snd)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hB (z : S × S) : ‖v' z‖ ≤ C := hC _ (Set.mem_univ _)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let D := P.toContinuousLinearMap
    exact ⟨‖D‖*K, fun x => (D.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  haveI (β : Fin u₁.card → Bool × Bool) : IsFiniteMeasure (W₁ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₁' β M h n j₁
  haveI (β : Fin u₂.card → Bool × Bool) : IsFiniteMeasure (W₂ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₂' β M h n j₂
  have h₁ (β : Fin u₁.card → Bool × Bool) : (W₁ β).Integrable (a₁ β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u₁ β Q hQ hQB φ₁
      (fun i => (hφ₁ i).measurable) hb₁ (W₁ β)
  have h₂ (β : Fin u₂.card → Bool × Bool) : (W₂ β).Integrable (a₂ β) :=
    referenceUV_exteriorMarkedWord_coord_integrable u₂ β Q hQ hQB φ₂
      (fun i => (hφ₂ i).measurable) hb₂ (W₂ β)
  have hF₀ : Continuous F := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₁ φ₁ P true
  have hG₀ : Continuous G := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₂ φ₂ P false
  have hF : Integrable F' :=
    (continuous_const.mul (((monomialBasis d).coord u₁).continuous_of_finiteDimensional.comp hF₀)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hG : Integrable G' :=
    (continuous_const.mul (((monomialBasis d).coord u₂).continuous_of_finiteDimensional.comp hG₀)
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hW₁ := referenceUV_torusOneMarkedSource_marginal (r := r₁)
    L hL M h n v hv hev χ₁ φ₁ hφ₁ hb₁ u₁ j₁ P true
  have hW₂ := referenceUV_torusOneMarkedSource_marginal (r := r₂)
    L hL M h n v hv hev χ₂ φ₂ hφ₂ hb₂ u₂ j₂ P false
  have H := referenceUV_pair_markedProduct_of_marginals W₁ W₂ p q hp hq a₁ a₂ h₁ h₂
    volume volume F' G' hF hG v' hv' C hB hW₁ hW₂
  exact H

end TiltedIsing.Impl.RG
