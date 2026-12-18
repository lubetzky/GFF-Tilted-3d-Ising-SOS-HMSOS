-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitProduct
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVContractionPairing
import Mathlib.Tactic

/-! # Source product pairings with an independent joining kernel -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- A tested incoming coefficient has an explicit marginal on the
marked source. The sum over fermion words and the normalized cumulant
density agree as measures, including on the coincidence sets. -/
theorem referenceUV_torusOneMarkedSource_marginal_of_continuous
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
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
  have H := referenceUV_torusRestoredCoefficient_pair_oneMarkedSource_of_continuous (r := r)
    L hL M h n v hv χ φ hφ hb u j P ω ψ hψ hψb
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
theorem referenceUV_torusMarkedSourceProduct_pair_coords_of_continuous
    {r₁ r₂ q₁ q₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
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
    (∑ β₁, ∑ β₂, ∫ᵛ z, w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁))) -
                           referenceUV_toSquareTorus L (z.2 (.inr (Fin.last q₂)))) *
      (a₁ β₁ z.1 * a₂ β₂ z.2) ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, w (z.1-z.2) * ((c₁ * (monomialBasis d).coord u₁ (F z.1)) *
                                   (c₂ * (monomialBasis d).coord u₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ a₁ a₂ F G c₁ c₂
  let X := (Fin u₁.card ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin u₂.card ⊕ Fin (q₂+1)) → ℝ × ℝ
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let v' (z : S × S) := w (z.1-z.2)
  let F' (z : S) := c₁ * (monomialBasis d).coord u₁ (F z)
  let G' (z : S) := c₂ * (monomialBasis d).coord u₂ (G z)
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hv' : Measurable v' := hw.measurable.comp (measurable_fst.sub measurable_snd)
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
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
  have hW₁ := referenceUV_torusOneMarkedSource_marginal_of_continuous (r := r₁)
    L hL M h n v hv χ₁ φ₁ hφ₁ hb₁ u₁ j₁ P true
  have hW₂ := referenceUV_torusOneMarkedSource_marginal_of_continuous (r := r₂)
    L hL M h n v hv χ₂ φ₂ hφ₂ hb₂ u₂ j₂ P false
  have H := referenceUV_pair_markedProduct_of_marginals W₁ W₂ p q hp hq a₁ a₂ h₁ h₂
    volume volume F' G' hF hG v' hv' C hB hW₁ hW₂
  exact H

set_option backward.isDefEq.respectTransparency false in
/-- The fixed-degree exterior pairing of the restored product is
the product of the two marked exterior components, integrated against
the potential. Both independent incoming measures retain their atoms. -/
theorem referenceUV_torusRestoredMarkedProduct_pair_exterior_of_continuous
    {r₁ r₂ q₁ q₂ f₁ f₂ d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ₁ : Fin q₁ → Bool) (χ₂ : Fin q₂ → Bool)
    (φ₁ : Fin q₁ → ℝ × ℝ → ℂ) (φ₂ : Fin q₂ → ℝ × ℝ → ℂ)
    (hφ₁ : ∀ i, Continuous (φ₁ i)) (hφ₂ : ∀ i, Continuous (φ₂ i))
    (hb₁ : ∀ i x, ‖φ₁ i x‖ ≤ 1) (hb₂ : ∀ i x, ‖φ₂ i x‖ ≤ 1)
    (u : Finset (Fin (2*d)))
    (j₁ : Fin f₁ ⊕ Fin (q₁+1)) (j₂ : Fin f₂ ⊕ Fin (q₂+1))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let S := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ₁' := Fin.addCases χ₁ (fun _ : Fin 1 => true)
    let χ₂' := Fin.addCases χ₂ (fun _ : Fin 1 => false)
    let W₁ := fun β => referenceUV_torusRestoredCoefficient (r := r₁) L hL v χ₁' β M h n j₁
    let W₂ := fun β => referenceUV_torusRestoredCoefficient (r := r₂) L hL v χ₂' β M h n j₂
    let F := referenceUV_torusOneMarkedCumulant (r := r₁) L hL M h n v χ₁ φ₁ P true
    let G := referenceUV_torusOneMarkedCumulant (r := r₂) L hL M h n v χ₂ φ₂ P false
    let E (f : ℕ) (A : Algebra d) :=
      ∑ i : {i : Finset (Fin (2*d)) // i.card = f}, (monomialBasis d).coord i.val A • (monomialBasis d) i.val
    let c₁ := ((r₁.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹
    let c₂ := ((r₂.factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹
    (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
      (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L w (W₁ β₁) (W₂ β₂)]) =
      c₁*c₂ * (monomialBasis d).coord u (∫ z : S × S, w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
  classical
  intro S B Q χ₁' χ₂' W₁ W₂ F G E c₁ c₂
  let A := Fin f₁ → Bool × Bool
  let D := Fin f₂ → Bool × Bool
  let X := (Fin f₁ ⊕ Fin (q₁+1)) → ℝ × ℝ
  let Y := (Fin f₂ ⊕ Fin (q₂+1)) → ℝ × ℝ
  let I := {i : Finset (Fin (2*d)) // i.card = f₁}
  let J := {j : Finset (Fin (2*d)) // j.card = f₂}
  let p (x : X) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₁)))
  let q (x : Y) := referenceUV_toSquareTorus L (x (.inr (Fin.last q₂)))
  let V (z : X × Y) := w (p z.1-q z.2)
  let b := monomialBasis d
  let e (i : I) (j : J) := b.coord u (b i.val * b j.val)
  let a₁ (i : I) (β : A) (x : X) := b.coord i.val (referenceUV_exteriorMarkedWord β Q φ₁ x)
  let a₂ (j : J) (β : D) (x : Y) := b.coord j.val (referenceUV_exteriorMarkedWord β Q φ₂ x)
  let test (i : I) (j : J) (β₁ : A) (β₂ : D) (z : X × Y) :=
    V z * (a₁ i β₁ z.1 * a₂ j β₂ z.2)
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let T := P.toContinuousLinearMap
    exact ⟨‖T‖*K, fun x => (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  haveI (β : A) : IsFiniteMeasure (W₁ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₁' β M h n j₁
  haveI (β : D) : IsFiniteMeasure (W₂ β).variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv χ₂' β M h n j₂
  have h₁ (i : I) (β : A) : (W₁ β).Integrable (a₁ i β) := by
    obtain ⟨i, hi⟩ := i
    subst f₁
    exact referenceUV_exteriorMarkedWord_coord_integrable i β Q hQ hQB φ₁
      (fun k => (hφ₁ k).measurable) hb₁ _
  have h₂ (j : J) (β : D) : (W₂ β).Integrable (a₂ j β) := by
    obtain ⟨j, hj⟩ := j
    subst f₂
    exact referenceUV_exteriorMarkedWord_coord_integrable j β Q hQ hQB φ₂
      (fun k => (hφ₂ k).measurable) hb₂ _
  obtain ⟨K,hK⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  have hp : Measurable p := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hq : Measurable q := (referenceUV_toSquareTorus_measurable L).comp (measurable_pi_apply _)
  have hV : Measurable V := hw.measurable.comp ((hp.comp measurable_fst).sub (hq.comp measurable_snd))
  have hi (i : I) (j : J) (β₁ : A) (β₂ : D) : ((W₁ β₁).prod (W₂ β₂) B).Integrable (test i j β₁ β₂) := by
    apply (((h₁ i β₁).mul_prod (h₂ j β₂)).bdd_mul hV.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun z => hK (p z.1-q z.2) (Set.mem_univ _)))).prod_vectorMeasure
  have hpair (β₁ : A) (β₂ : D) :
      (∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q
        (Fin.append φ₁ φ₂) x ∂[B; referenceUV_restoredSourceProduct L w (W₁ β₁) (W₂ β₂)]) =
      ∑ i : I, ∑ j : J, e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
    rw [referenceUV_restoredSourceProduct_pair_exterior L w hw _ _ u β₁ β₂ Q hQ hQB φ₁ φ₂
      (fun k => (hφ₁ k).measurable) (fun k => (hφ₂ k).measurable) hb₁ hb₂]
    have hEq (z : X × Y) :
        b.coord u (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
         w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂)))) =
         ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z := by
      rw [referenceUV_exteriorMarkedWord_mul_coord, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv' (x y : ℝ × ℝ) : referenceUV_toSquareTorus L (x-y) =
          referenceUV_toSquareTorus L x - referenceUV_toSquareTorus L y :=
        Prod.ext (AddCircle.coe_sub L x.1 y.1) (AddCircle.coe_sub L x.2 y.2)
      rw [hv']
      dsimp only [e, test, V, p, q, a₁, a₂, b]
      ring
    change (∫ᵛ z : X × Y, b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))
        ∂[B; (W₁ β₁).prod (W₂ β₂) B]) = _
    rw [show (fun z : X × Y => b.coord u
        (referenceUV_exteriorMarkedWord β₁ Q φ₁ z.1 * referenceUV_exteriorMarkedWord β₂ Q φ₂ z.2) *
        w (referenceUV_toSquareTorus L (z.1 (.inr (Fin.last q₁)) - z.2 (.inr (Fin.last q₂))))) =
      (fun z => ∑ i : I, ∑ j : J, e i j * test i j β₁ β₂ z) from funext hEq]
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun i z =>
      ∑ j : J, e i j * test i j β₁ β₂ z) Finset.univ (fun i _ =>
      VectorMeasure.Integrable.fun_finsetSum _ (fun j _ => (hi i j β₁ β₂).const_mul _))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [VectorMeasure.integral_finsetSum (B := B) (f := fun j z =>
      e i j * test i j β₁ β₂ z) Finset.univ (fun j _ => (hi i j β₁ β₂).const_mul _)]
    exact Finset.sum_congr rfl fun j _ => referenceUV_pair_const_mul _ _ (hi i j β₁ β₂) _
  have hcoord (i : I) (j : J) :
      (∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B]) =
      ∫ z : S × S, w (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))) := by
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    subst f₁
    subst f₂
    exact referenceUV_torusMarkedSourceProduct_pair_coords_of_continuous (r₁ := r₁) (r₂ := r₂)
      L hL M h n v hv w hw χ₁ χ₂ φ₁ φ₂ hφ₁ hφ₂ hb₁ hb₂ i j j₁ j₂ P
  simp_rw [hpair]
  calc
    _ = ∑ i : I, ∑ j : J, e i j *
        ∑ β₁ : A, ∑ β₂ : D, ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := by
      simp only [Finset.mul_sum]
      calc
        _ = ∑ β₁ : A, ∑ i : I, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ β₂ : D, ∑ j : J,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] := Finset.sum_comm
        _ = ∑ i : I, ∑ β₁ : A, ∑ j : J, ∑ β₂ : D,
            e i j * ∫ᵛ z, test i j β₁ β₂ z ∂[B; (W₁ β₁).prod (W₂ β₂) B] :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β₁ _ => Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp_rw [hcoord]
      have hF : Continuous F := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₁ φ₁ P true
      have hG : Continuous G := referenceUV_torusOneMarkedCumulant_continuous L hL M h n v χ₂ φ₂ P false
      let zterm (i : I) (j : J) (z : S × S) :=
        e i j * (w (z.1-z.2) * ((c₁ * b.coord i.val (F z.1)) * (c₂ * b.coord j.val (G z.2))))
      have hz (i : I) (j : J) : Continuous (zterm i j) := by
        exact continuous_const.mul (((hw.comp (continuous_fst.sub continuous_snd))).mul
          ((continuous_const.mul ((b.coord i.val).continuous_of_finiteDimensional.comp (hF.comp continuous_fst))).mul
            (continuous_const.mul ((b.coord j.val).continuous_of_finiteDimensional.comp (hG.comp continuous_snd)))))
      have hzi (i : I) (j : J) : Integrable (zterm i j) :=
        (hz i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [← integral_const_mul]
      change (∑ i : I, ∑ j : J, ∫ z, zterm i j z) = _
      have hxi (i : I) : (∑ j : J, ∫ z, zterm i j z) = ∫ z, ∑ j : J, zterm i j z :=
        (integral_finsetSum _ (fun j _ => hzi i j)).symm
      simp_rw [hxi]
      rw [← integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hzi i j))]
      let T := (b.coord u).toContinuousLinearMap
      have hE (f : ℕ) : Continuous (E f) :=
        continuous_finset_sum _ (fun i _ => (b.coord i.val).continuous_of_finiteDimensional.smul continuous_const)
      have hT : Integrable (fun z : S × S => w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2))) := by
        exact ((hw.comp (continuous_fst.sub continuous_snd)).smul
          (((hE f₁).comp (hF.comp continuous_fst)).mul ((hE f₂).comp (hG.comp continuous_snd)))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change _ = c₁*c₂ * T (∫ z : S × S, w (z.1-z.2) • (E f₁ (F z.1) * E f₂ (G z.2)))
      rw [← T.integral_comp_comm hT, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      dsimp only [Function.comp_def, T, E, zterm, e]
      simp only [map_smul, Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc,
        mul_smul_comm, smul_eq_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [LinearMap.coe_toContinuousLinearMap', b]
      ring

/-- The restored ordered source product for one split of the bare
coupling order and of the surviving fermion and source degrees. -/
@[expose] noncomputable def referenceUV_torusOrientedRestoredSourceSplitTerm
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v w : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_restoredSourceProduct L w
    (referenceUV_torusRestoredCoefficient (r := k) L hL v
      (referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true)
      (α ∘ Fin.castAdd f₂) M h n (.inr (Fin.last q₁)))
    (referenceUV_torusRestoredCoefficient (r := r-k) L hL v
      (referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false)
      (α ∘ Fin.natAdd f₁) M h n (.inr (Fin.last q₂)))

/-- Sum over split coupling orders and project onto the usual
alternating fermion and symmetric source kernel family. -/
@[expose] noncomputable def referenceUV_torusOrientedRestoredSourceSplitProduct
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v w : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun χ' β _ =>
    ∑ k ∈ Finset.range (r+1), referenceUV_torusOrientedRestoredSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v w χ' β) χ α j

/-- Every summand of the source split is finite and centrally supported. -/
theorem referenceUV_torusOrientedRestoredSourceSplitTerm_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    let W := referenceUV_torusOrientedRestoredSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v w χ α
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  let χ₁ := referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true
  let χ₂ := referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false
  let P := referenceUV_torusRestoredCoefficient (r := k) L hL v χ₁
    (α ∘ Fin.castAdd f₂) M h n (.inr (Fin.last q₁))
  let Q := referenceUV_torusRestoredCoefficient (r := r-k) L hL v χ₂
    (α ∘ Fin.natAdd f₁) M h n (.inr (Fin.last q₂))
  haveI : IsFiniteMeasure P.variation := referenceUV_torusRestoredCoefficient_finiteVariation
    L hL v hv χ₁ _ M h n (.inr (Fin.last q₁))
  haveI : IsFiniteMeasure Q.variation := referenceUV_torusRestoredCoefficient_finiteVariation
    L hL v hv χ₂ _ M h n (.inr (Fin.last q₂))
  exact referenceUV_restoredSourceProduct_finite_central L w hw P Q
    (referenceUV_torusRestoredCoefficient_ae_central (r := k) L hL v χ₁ _ M h n _)
    (referenceUV_torusRestoredCoefficient_ae_central (r := r-k) L hL v χ₂ _ M h n _)

private theorem orientedSourceSplitSum_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    let ν (k : ℕ) := referenceUV_torusOrientedRestoredSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v w χ α
    let W := ∑ k ∈ Finset.range (r+1), ν k
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro ν W
  have h (k : ℕ) := referenceUV_torusOrientedRestoredSourceSplitTerm_finite_central
    (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v hv w hw χ α
  have : IsFiniteMeasure (∑ k ∈ Finset.range (r+1), (ν k).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ => (h k).1.measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _), ?_⟩
  simpa only [one_smul] using referenceUV_finsetSum_ae_central L (Finset.range (r+1)) (fun _ => 1)
    ν (fun k _ => (h k).2)

/-- The projected split product has finite variation on the chart
required for Fourier uniqueness. -/
theorem referenceUV_torusOrientedRestoredSourceSplitProduct_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    let W := referenceUV_torusOrientedRestoredSourceSplitProduct
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r L hL M h n v w χ α j
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  have H (χ' : Fin (q₁+q₂) → Bool) (β : Fin (f₁+f₂) → Bool × Bool) :=
    orientedSourceSplitSum_finite_central (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
      r L hL M h n v hv w hw χ' β
  exact ⟨referenceUV_symmetrizeCoefficient_finiteVariation _ (fun χ' β _ => (H χ' β).1) χ α j,
    referenceUV_symmetrizeCoefficient_ae_central L _ (fun χ' β _ => (H χ' β).2) χ α j⟩

set_option backward.isDefEq.respectTransparency false in
/-- The pairing of the split product is the average over all source
permutations of the ordered exterior pairings. This carries both
the source colors and their tests through the same relabeling. -/
theorem referenceUV_torusOrientedRestoredSourceSplitProduct_pair
    {f₁ f₂ q₁ q₂ d : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (w : ReferenceUVSquareTorus L → ℂ) (hw : Continuous w)
    (χ : Fin (q₁+q₂) → Bool) (φ : Fin (q₁+q₂) → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let W₁ (t : Equiv.Perm (Fin (q₁+q₂))) (k : ℕ) (β : Fin f₁ → Bool × Bool) :=
      referenceUV_torusRestoredCoefficient (r := k) L hL v
        (referenceUV_appendMarkedColor (χ ∘ t.symm ∘ Fin.castAdd q₂) true)
        β M h n (.inr (Fin.last q₁))
    let W₂ (t : Equiv.Perm (Fin (q₁+q₂))) (k : ℕ) (β : Fin f₂ → Bool × Bool) :=
      referenceUV_torusRestoredCoefficient (r := r-k) L hL v
        (referenceUV_appendMarkedColor (χ ∘ t.symm ∘ Fin.natAdd q₁) false)
        β M h n (.inr (Fin.last q₂))
    (∑ α, ∫ᵛ x, referenceUV_exteriorCoefficientTest u α Q φ x
      ∂[B; referenceUV_torusOrientedRestoredSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L hL M h n v w χ α j]) =
    (((q₁+q₂).factorial : ℂ))⁻¹ * ∑ t : Equiv.Perm (Fin (q₁+q₂)), ∑ k ∈ Finset.range (r+1),
      ∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (φ ∘ t.symm) x
        ∂[B; referenceUV_restoredSourceProduct L w (W₁ t k β₁) (W₂ t k β₂)] := by
  classical
  intro Q B W₁ W₂
  let A (χ' : Fin (q₁+q₂) → Bool) (β : Fin (f₁+f₂) → Bool × Bool) (_ : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :=
    ∑ k ∈ Finset.range (r+1), referenceUV_torusOrientedRestoredSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v w χ' β
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htests (β : Fin (f₁+f₂) → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
  have he := referenceUV_symmetrizeCoefficient_pair_exterior A
    (fun χ' β _ => (orientedSourceSplitSum_finite_central (f₁ := f₁) (f₂ := f₂)
      (q₁ := q₁) (q₂ := q₂) r L hL M h n v hv w hw χ' β).1)
    (fun _ _ _ _ => rfl) χ j u Q φ (fun β => (htests β).1) (fun β => (htests β).2)
  refine he.trans (congrArg (fun z : ℂ => (((q₁+q₂).factorial : ℂ))⁻¹ * z) ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  let τ (k : ℕ) (β : Fin (f₁+f₂) → Bool × Bool) := referenceUV_torusOrientedRestoredSourceSplitTerm
    (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL M h n v w (χ ∘ t.symm) β
  let test (β : Fin (f₁+f₂) → Bool × Bool) := referenceUV_exteriorCoefficientTest u β Q (φ ∘ t.symm)
  have hi (β : Fin (f₁+f₂) → Bool × Bool) (k : ℕ) : (τ k β).Integrable (test β) := by
    have : IsFiniteMeasure (τ k β).variation :=
      (referenceUV_torusOrientedRestoredSourceSplitTerm_finite_central (f₁ := f₁) (f₂ := f₂)
        (q₁ := q₁) (q₂ := q₂) r k L hL M h n v hv w hw (χ ∘ t.symm) β).1
    obtain ⟨h₁,K,h₂⟩ := referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB
      (φ ∘ t.symm) (fun i => (hφ (t.symm i)).measurable) (fun i x => hb (t.symm i) x)
    exact Integrable.of_bound h₁.aestronglyMeasurable K (Filter.Eventually.of_forall h₂)
  change (∑ β, ∫ᵛ x, test β x ∂[B; ∑ k ∈ Finset.range (r+1), τ k β]) = _
  simp_rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun k _ => hi _ k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fintype.sum_prod_type']
  let e := Fin.appendEquiv (α := Bool × Bool) f₁ f₂
  apply Fintype.sum_equiv e.symm
  intro β
  have he' : Fin.append (e.symm β).1 (e.symm β).2 = β := e.apply_symm_apply β
  have h₁ : (e.symm β).1 = β ∘ Fin.castAdd f₂ := by rfl
  have h₂ : (e.symm β).2 = β ∘ Fin.natAdd f₁ := by rfl
  rw [he', h₁, h₂]
  rfl

end TiltedIsing.Impl.RG
