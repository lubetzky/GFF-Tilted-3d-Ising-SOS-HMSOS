-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedMarkedProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusOrientedCouplingTraceProduct
public import TiltedIsing.Impl.RG.ReferenceUVTraceProductSpeciesSplit
import TiltedIsing.Impl.RG.ReferenceUVTorusTwoSourceDerivativePairing
import TiltedIsing.Impl.RG.ReferenceUVTwoSourceSplits
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.FirstSourcesSquarefreeConvolution
import Mathlib.Tactic

/-! # Signed oriented coupling derivative tested at two scalar sources -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

/-- Integration of the actual bare vertex gives the corresponding
entry of the ordered interaction and source word list. -/
theorem referenceUV_bareSpatialVertex_integral_eq_integratedBareWord_reflected
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (i : Fin (r+q)) :
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ φ i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2)))) =
      referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i := by
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective i
  unfold referenceUV_torusIntegratedBareWord
  simp only [Equiv.symm_apply_apply]
  cases j with
  | inl k => exact referenceUV_bareSpatialVertex_integral_coupling_reflected L hL M v hv χ φ k
  | inr k => exact referenceUV_bareSpatialVertex_integral_source L hL M v χ φ hφ k

set_option backward.isDefEq.respectTransparency false in
/-- The tested one-marked cumulant uses the same unmarked integrated
words as the unpolarized coupling and source expansion. The point
density is appended exactly once at the final label. -/
theorem referenceUV_torusOneMarkedCumulant_eq_lastCases_reflected
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    let X := fun i : Fin (r+q) => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i)
    let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)
    referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω z =
      gaussianCovarianceJointCumulant C (Fin.lastCases D X) := by
  classical
  intro C X D
  let χ' : Fin (q+1) → Bool := fun i => Fin.addCases χ (fun _ : Fin 1 => ω) i
  let φ' : Fin (q+1) → ℝ × ℝ → ℂ := fun i =>
    Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
  let W (i : Fin (r+(q+1))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x ∂μ i)
  let a := (finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.natAdd q (0 : Fin 1)))
  change gaussianCovarianceJointCumulant C (Function.update W a D) = _
  apply congrArg (gaussianCovarianceJointCumulant C)
  have ha : a = Fin.last (r+q) := by apply Fin.ext; rfl
  rw [ha]
  funext i
  refine Fin.lastCases (n := r+q) (motive := fun i =>
    Function.update W (Fin.last (r+q)) D i = Fin.lastCases D X i) ?_ ?_ i
  · simp only [Function.update_self, Fin.lastCases_last]
  · intro k
    rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last k)), Fin.lastCases_castSucc]
    have hφ' (i : Fin (q+1)) : Measurable (φ' i) := by
      refine Fin.addCases (motive := fun i => Measurable (φ' i)) ?_ ?_ i
      · intro j; simpa [φ'] using hφ j
      · intro j; simp [φ']
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective k
    unfold X referenceUV_torusIntegratedBareWord
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl l =>
      simp only [Sum.elim_inl]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inl l)) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling_reflected L hL M v hv χ' φ' l]
    | inr l =>
      simp only [Sum.elim_inr]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.castAdd 1 l))) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_source L hL M v χ' φ' hφ']
      simp only [χ', φ', Fin.addCases_left]

/-- A marked subfamily can be read on its own ordered list of
coupling and source indices, with its mark kept at the specified point. -/
theorem referenceUV_torusOneMarkedCumulant_eq_of_labelEquiv_reflected
    {I : Type*} [LinearOrder I] {r q d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L)
    (S : Finset I) (a : I) (ha : a ∉ S) (e : Fin (r+q) ≃ S)
    (W : I → GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)
    (hW : ∀ i j, Commute (W i) (W j))
    (hbase : ∀ i, W (e i) = referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i))
    (hmark : W a = referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL M ω z)) :
    gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
        (fun i : ↥(insert a S) => W i) =
      referenceUV_torusOneMarkedCumulant (r := r) L hL M h n v χ φ P ω z := by
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last _ S a ha e W hW,
    referenceUV_torusOneMarkedCumulant_eq_lastCases_reflected L hL M h n v hv χ φ hφ P ω z]
  rw [hmark, show (fun i => W (e i)) =
    (fun i => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i)) from funext hbase]

/-- Restrict a distinguished-source cumulant to one specified
subfamily of coupling and source labels. The other mark drops out
exactly because it is outside the cumulant's label set. -/
theorem referenceUV_torusMarkedLabeledCumulant_eq_oneMarked_reflected
    {r q r' q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    let B := (referenceUV_bareBlockEmbedding e t).trans (Fin.castAddEmb 3)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map B
    referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P (insert a S) z =
      referenceUV_torusOneMarkedCumulant (r := r') L hL M h n v (χ ∘ t) (φ ∘ t) P ω
        (if ω then z.1 else z.2) := by
  classical
  intro a B S
  let W := referenceUV_torusMarkedLabeledWord (r := r) L hL M (v ∘ Neg.neg) χ φ z
  have ha : a ∉ S := by
    intro hm
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
    have hval := congrArg Fin.val hi
    change (referenceUV_bareBlockEmbedding e t i).val =
      (r+q) + (if ω then (1 : Fin 3) else 2).val at hval
    have hlt := (referenceUV_bareBlockEmbedding e t i).isLt
    omega
  let E : Fin (r'+q') ≃ S := Equiv.ofBijective
    (fun i => ⟨B i, Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)
    ⟨fun i j h => B.injective (congrArg Subtype.val h), fun i => by
      obtain ⟨j, _, hj⟩ := Finset.mem_map.mp i.property
      exact ⟨j, Subtype.ext hj⟩⟩
  have he (i : Fin ((r+q)+3)) : GrassmannEven (W i) :=
    referenceUV_torusMarkedLabeledWord_even_of_continuous L hL M (v ∘ Neg.neg) χ φ hφ z i
  refine referenceUV_torusOneMarkedCumulant_eq_of_labelEquiv_reflected L hL M h n v hv
    (χ ∘ t) (φ ∘ t) (fun i => (hφ (t i)).measurable) P ω (if ω then z.1 else z.2) S a ha E
    (fun i => referenceUV_externalSubstitution P (W i))
    (fun i j => ((he i).commute (W j)).map _) ?_ ?_
  · intro i
    apply congrArg (referenceUV_externalSubstitution P)
    change referenceUV_torusMarkedLabeledWord (r := r) L hL M (v ∘ Neg.neg) χ φ z
      (Fin.castAdd 3 (referenceUV_bareBlockEmbedding e t i)) = _
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left]
    exact referenceUV_torusIntegratedBareWord_restrict L hL M (v ∘ Neg.neg) χ φ e t i
  · apply congrArg (referenceUV_externalSubstitution P)
    cases ω <;> simp [a, W, referenceUV_torusMarkedLabeledWord, Fin.addCases_right]

/-- A labeled block assigned its own unmarked source list gives the
single-marked cumulant of that list and of its number of coupling labels. -/
theorem referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected
    {r q q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (C : Finset (Fin r)) (J : Finset (Fin q)) (t : Fin q' ↪ Fin q)
    (ht : (Finset.univ : Finset (Fin q')).map t = J)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P
      (insert a (referenceUV_bareLabelSubset C J)) z =
    referenceUV_torusOneMarkedCumulant (r := C.card) L hL M h n v (χ ∘ t) (φ ∘ t) P ω
      (if ω then z.1 else z.2) := by
  intro a
  have hC := referenceUV_finsetLabelEmbedding_map_univ C
  rw [referenceUV_bareLabelSubset_eq_map_of_restrictions C J (referenceUV_finsetLabelEmbedding C) t hC ht]
  exact referenceUV_torusMarkedLabeledCumulant_eq_oneMarked_reflected L hL M h n v hv χ φ hφ
    (referenceUV_finsetLabelEmbedding C) t P ω z

private theorem coupling_label_factor (r k q₁ q₂ : ℕ) (hk : k ≤ r) :
    (r.factorial : ℂ)⁻¹ * (r.choose k : ℂ) =
      (((q₁+1).factorial : ℂ) * ((q₂+1).factorial : ℂ)) *
      (((k.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹ *
       (((r-k).factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹) := by
  have hF : (((r.choose k) : ℕ) : ℂ) * (k.factorial : ℂ) * ((r-k).factorial : ℂ) =
      (r.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hx (x : ℕ) : (x.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero x
  field_simp [hx]
  linear_combination hF

set_option backward.isDefEq.respectTransparency false in
/-- For one fixed division of the source labels, the coupling labels
sum to the ordinary convolution of bare-coupling orders. The two
remaining factorials belong to the source lists including their marks. -/
theorem referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit_reflected
    {r q q₁ q₂ f₁ f₂ d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (J : Finset (Fin q)) (t₁ : Fin q₁ ↪ Fin q) (t₂ : Fin q₂ ↪ Fin q)
    (ht₁ : (Finset.univ : Finset (Fin q₁)).map t₁ = J)
    (ht₂ : (Finset.univ : Finset (Fin q₂)).map t₂ = Finset.univ \ J)
    (u : Finset (Fin (2*d)))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ₁ := referenceUV_appendMarkedColor (χ ∘ t₁) true
    let χ₂ := referenceUV_appendMarkedColor (χ ∘ t₂) false
    let W₁ k (β : Fin f₁ → Bool × Bool) := referenceUV_torusRestoredCoefficient (r := k)
      L hL v χ₁ β M h n (.inr (Fin.last q₁))
    let W₂ k (β : Fin f₂ → Bool × Bool) := referenceUV_torusRestoredCoefficient (r := k)
      L hL v χ₂ β M h n (.inr (Fin.last q₂))
    let a := Fin.natAdd (r+q) (1 : Fin 3)
    let b := Fin.natAdd (r+q) (2 : Fin 3)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P
    let E := referenceUV_exteriorComponent (d := d)
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∑ C : Finset (Fin r),
        ∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) •
          (E f₁ (K (insert a (referenceUV_bareLabelSubset C J)) z) *
            E f₂ (K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z))) =
    (((q₁+1).factorial : ℂ) * ((q₂+1).factorial : ℂ)) *
      ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
        ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
          ∂[B; referenceUV_restoredSourceProduct L (v ∘ Neg.neg) (W₁ k β₁) (W₂ (r-k) β₂)] := by
  classical
  intro T B Q χ₁ χ₂ W₁ W₂ a b K E
  let F (k : ℕ) := referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t₁) (φ ∘ t₁) P true
  let G (k : ℕ) := referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t₂) (φ ∘ t₂) P false
  have ha (C : Finset (Fin r)) (z : T × T) :
      K (insert a (referenceUV_bareLabelSubset C J)) z = F C.card z.1 :=
    referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P C J t₁ ht₁ true z
  have hb' (C : Finset (Fin r)) (z : T × T) :
      K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z =
        G (Finset.univ \ C).card z.2 :=
    referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P
      (Finset.univ \ C) (Finset.univ \ J) t₂ ht₂ false z
  simp_rw [ha, hb', map_sum]
  let D (k l : ℕ) := (monomialBasis d).coord u
    (∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) • (E f₁ (F k z.1) * E f₂ (G l z.2)))
  have hc := firstSource_subset_card_convolution (Finset.univ : Finset (Fin r)) D
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hc
  change (r.factorial : ℂ)⁻¹ * (∑ C : Finset (Fin r), D C.card (Finset.univ \ C).card) = _
  simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hc ⊢
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have H := referenceUV_torusRestoredMarkedProduct_pair_exterior_of_continuous (r₁ := k) (r₂ := r-k)
    L hL M h n v hv (v ∘ Neg.neg) (hv.comp continuous_neg) (χ ∘ t₁) (χ ∘ t₂) (φ ∘ t₁) (φ ∘ t₂)
    (fun i => hφ (t₁ i)) (fun i => hφ (t₂ i)) (fun i => hb (t₁ i)) (fun i => hb (t₂ i)) u
    (.inr (Fin.last q₁) : Fin f₁ ⊕ Fin (q₁+1)) (.inr (Fin.last q₂) : Fin f₂ ⊕ Fin (q₂+1)) P
  change (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
    ∂[B; referenceUV_restoredSourceProduct L (v ∘ Neg.neg) (W₁ k β₁) (W₂ (r-k) β₂)]) =
    (((k.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹ *
      (((r-k).factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹) * D k (r-k) at H
  rw [H, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, coupling_label_factor r k q₁ q₂ (by have h' := Finset.mem_range.mp hk; omega)]

set_option backward.isDefEq.respectTransparency false in
/-- The restored coupling derivative reads the coefficient with one
additional bare coupling label. Both surviving factorials are exact. -/
theorem referenceUV_torusRestored_couplingDerivative_readout_reflected
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_torusRestoredCoefficient (r := r+1) L hL v χ β M h n j]) =
    ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant C (fun i : Fin ((r+1)+q) => referenceUV_externalSubstitution P
        (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i))) := by
  classical
  intro Q C
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL M a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K : ℝ, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL M a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg F))⟩
  have htest (β : Fin u.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
  haveI : Nonempty (Fin ((r+1)+q)) := ⟨⟨0, by omega⟩⟩
  have H := referenceUV_torusRestoredCoefficient_pair_eq_bareCumulant
    (r := r+1) L hL M h n v hv χ φ hφ u j P (fun β => (htest β).1) (fun β => (htest β).2)
  dsimp only at H
  simp_rw [referenceUV_bareSpatialVertex_integral_eq_integratedBareWord_reflected L hL M v hv χ φ
    (fun i => (hφ i).measurable)] at H
  rw [H, ← mul_assoc]
  congr 1
  simp only [Nat.factorial_succ, Nat.cast_mul]
  have h₀ : ((r+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show r+1 ≠ 0 by omega)
  have h₁ : (r.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
  have h₂ : (q.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero q
  field_simp [h₀,h₁,h₂]

set_option backward.isDefEq.respectTransparency false in
/-- Pairing the actual labeled trace equals the two-marked
cumulant integrated against the interaction potential. -/
theorem referenceUV_torusRestoredLabeledSourceTrace_readout_reflected
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin u.card ⊕ Fin q) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoredLabeledSourceTrace L (v ∘ Neg.neg)
        (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n (referenceUV_keepSourcePair j))]) =
    ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
      (∫ z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L, (v ∘ Neg.neg) (z.1-z.2) •
        referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P z) := by
  classical
  intro Q χ'
  have H := referenceUV_torusRestoredLabeledSourceTrace_pair_of_continuous (r := r) L hL M h n v hv (v ∘ Neg.neg) (hv.comp continuous_neg) χ φ hφ hb
    u (referenceUV_keepSourcePair j) P
  let T := ReferenceUVSquareTorus L
  let A := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let ρ := referenceUV_densityOnTorus L hL M
  let φ' : Fin (q+2) → ℝ × ℝ → ℂ := fun i => Fin.addCases φ (fun (_ : Fin 2) (_ : ℝ × ℝ) => 1) i
  let W (i : Fin (r+(q+2))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL M v χ' φ' i x
      ∂(Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+2) i =>
        volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))))
  let a (i : Fin 2) := (finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.natAdd q i))
  let Z (z : T × T) := Function.update (Function.update W (a 0)
    (referenceUV_externalSubstitution P (ρ true z.1))) (a 1)
    (referenceUV_externalSubstitution P (ρ false z.2))
  change _ = ((r.factorial : ℂ) * (q.factorial : ℂ))⁻¹ * (monomialBasis d).coord u
    (∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) • gaussianCovarianceJointCumulant C (Z z)) at H
  have hZ (z : T × T) : gaussianCovarianceJointCumulant C (Z z) =
      referenceUV_torusTwoMarkedCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P z := by
    unfold referenceUV_torusTwoMarkedCumulant
    dsimp only
    apply congrArg (gaussianCovarianceJointCumulant C)
    let D₁ := referenceUV_externalSubstitution P (ρ true z.1)
    let D₂ := referenceUV_externalSubstitution P (ρ false z.2)
    let X (i : Fin (r+q)) := referenceUV_externalSubstitution P (referenceUV_torusIntegratedBareWord L hL M (v ∘ Neg.neg) χ φ i)
    have ha₁ : a 0 = Fin.castSucc (Fin.last (r+q)) := by apply Fin.ext; rfl
    have ha₂ : a 1 = Fin.last ((r+q)+1) := by apply Fin.ext; rfl
    change Function.update (Function.update W (a 0) D₁) (a 1) D₂ =
      Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₂
        (Fin.lastCases (motive := fun _ => GaussianExternalAlgebra A d) D₁ X)
    rw [ha₁, ha₂]
    funext i
    refine Fin.lastCases (n := (r+q)+1) (motive := fun i =>
      Function.update (Function.update W (Fin.castSucc (Fin.last (r+q))) D₁)
        (Fin.last ((r+q)+1)) D₂ i = Fin.lastCases D₂ (Fin.lastCases D₁ X) i) ?_ ?_ i
    · simp only [Function.update_self, Fin.lastCases_last]
    · intro i
      rw [Function.update_of_ne (Fin.ne_of_lt (Fin.castSucc_lt_last i)), Fin.lastCases_castSucc]
      refine Fin.lastCases (n := r+q) (motive := fun i =>
        Function.update W (Fin.castSucc (Fin.last (r+q))) D₁ (Fin.castSucc i) = Fin.lastCases D₁ X i) ?_ ?_ i
      · simp only [Function.update_self, Fin.lastCases_last]
      · intro k
        have hne : Fin.castSucc (Fin.castSucc k) ≠ Fin.castSucc (Fin.last (r+q)) :=
          fun e => (Fin.ne_of_lt (Fin.castSucc_lt_last k)) (Fin.castSucc_injective _ e)
        rw [Function.update_of_ne hne, Fin.lastCases_castSucc]
        have hφ' (i : Fin (q+2)) : Measurable (φ' i) := by
          refine Fin.addCases (motive := fun i => Measurable (φ' i)) ?_ ?_ i
          · intro j; simpa [φ'] using (hφ j).measurable
          · intro j; simp [φ']
        obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective k
        unfold X referenceUV_torusIntegratedBareWord
        simp only [Equiv.symm_apply_apply]
        rcases u with u | u
        · simp only [Sum.elim_inl]
          change W ((finSumFinEquiv (m := r) (n := q+2)) (.inl u)) = _
          unfold W
          rw [referenceUV_bareSpatialVertex_integral_coupling_reflected L hL M v hv χ' φ' u]
        · simp only [Sum.elim_inr]
          change W ((finSumFinEquiv (m := r) (n := q+2)) (.inr (Fin.castAdd 2 u))) = _
          unfold W
          rw [referenceUV_bareSpatialVertex_integral_source L hL M v χ' φ' hφ']
          simp only [χ', φ', Fin.addCases_left]
  simp_rw [hZ] at H
  exact H

set_option backward.isDefEq.respectTransparency false in
/-- With two surviving sources and no fermions, each factor must carry
one unmarked source, because the one-mark scalar vanishes. The sum
over the two ordered label splits is the projected product with
factor `4`, after the two-source factorial is divided out. -/
theorem referenceUV_torusTwoSourceLabeledProduct_pair_reflected
    (p : GMT20WardTorusParameters) (σ : ℝ × ℝ) (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) 
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hHat : referenceUV_potentialFourier L (v ∘ Neg.neg) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample p L))
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (j : Fin 0 ⊕ Fin 2) :
    let d := 0
    let P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d := 0
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let a := Fin.natAdd (r+2) (1 : Fin 3)
    let b := Fin.natAdd (r+2) (2 : Fin 3)
    let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P
    let prod := referenceUV_torusOrientedRestoredSourceSplitProduct (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1)
      r L hL M h n v (v ∘ Neg.neg) χ
    ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * (monomialBasis d).coord ∅
      (∑ J : Finset (Fin 2), ∑ C : Finset (Fin r),
        ∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) •
          (K (insert a (referenceUV_bareLabelSubset C J)) z *
           K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z)) =
    (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q φ x
      ∂[B; prod β j]) := by
  classical
  intro d P T B Q a b K prod
  let t₀ : Fin 0 ↪ Fin 2 := ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  let t₂ : Fin 2 ↪ Fin 2 := Function.Embedding.refl _
  have ht₀ : (Finset.univ : Finset (Fin 0)).map t₀ = ∅ := by simp
  have ht₂ : (Finset.univ : Finset (Fin 2)).map t₂ = Finset.univ := by simp [t₂]
  have ht₀' : (Finset.univ : Finset (Fin 0)).map t₀ = (Finset.univ : Finset (Fin 2)) \ Finset.univ := by
    simpa only [Finset.sdiff_self] using ht₀
  have ht₂' : (Finset.univ : Finset (Fin 2)).map t₂ = (Finset.univ : Finset (Fin 2)) \ ∅ := by
    simpa only [Finset.sdiff_empty] using ht₂
  let U (C : Finset (Fin r)) := Finset.univ \ C
  let V (J : Finset (Fin 2)) := Finset.univ \ J
  let E := referenceUV_exteriorComponent (d := d) 0
  let R := (monomialBasis d).coord ∅
  let D (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) •
      (K (insert a (referenceUV_bareLabelSubset C J)) z *
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z)
  let D' (J : Finset (Fin 2)) (C : Finset (Fin r)) :=
    ∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) •
      (E (K (insert a (referenceUV_bareLabelSubset C J)) z) *
        E (K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z))
  let A {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) :=
    referenceUV_torusOneMarkedCumulant (r := k) L hL M h n v (χ ∘ t) (φ ∘ t) P ω
  have hA {q : ℕ} (t : Fin q ↪ Fin 2) (k : ℕ) (ω : Bool) : Continuous (A t k ω) :=
    referenceUV_torusOneMarkedCumulant_continuous L hL M h n v (χ ∘ t) (φ ∘ t) P ω
  have hzero k ω z : E (A t₀ k ω z) = 0 := by
    apply referenceUV_exteriorComponent_zero_of_scalarZero
    have hχ : χ ∘ t₀ = (Fin.elim0 : Fin 0 → Bool) := funext fun i => Fin.elim0 i
    have hf : φ ∘ t₀ = (Fin.elim0 : Fin 0 → ℝ × ℝ → ℂ) := funext fun i => Fin.elim0 i
    unfold A
    rw [hχ, hf]
    exact by rw [show P = 0 from rfl, referenceUV_torusOneMarkedCumulant_zero_of_modulatedSample p σ k L hL M h n v hv hHat ω z, map_zero]
  have hP {q₁ q₂ : ℕ} (J : Finset (Fin 2)) (C : Finset (Fin r))
      (s : Fin q₁ ↪ Fin 2) (t : Fin q₂ ↪ Fin 2)
      (hs : Finset.univ.map s = J) (ht : Finset.univ.map t = V J) :
      R (D J C) = R (D' J C) := by
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C J)) z = A s C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P C J s hs true z
    have hm (z : T × T) :
        K (insert b (referenceUV_bareLabelSubset (U C) (V J))) z = A t (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P (U C) (V J) t ht false z
    unfold D D'
    simp_rw [hp, hm]
    exact referenceUV_integral_scalarProduct_eq (v ∘ Neg.neg) (hv.comp continuous_neg) _ _ (hA s _ _) (hA t _ _)
  have h₀ (C : Finset (Fin r)) : R (D ∅ C) = 0 := by
    rw [hP ∅ C t₀ t₂ ht₀ ht₂']
    have hp (z : T × T) : K (insert a (referenceUV_bareLabelSubset C ∅)) z = A t₀ C.card true z.1 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P C ∅ t₀ ht₀ true z
    unfold D'
    simp only [hp, hzero, zero_mul, smul_zero, integral_zero, map_zero]
  have h₂ (C : Finset (Fin r)) : R (D Finset.univ C) = 0 := by
    rw [hP Finset.univ C t₂ t₀ ht₂ ht₀']
    have hm (z : T × T) : K (insert b (referenceUV_bareLabelSubset (U C) (V Finset.univ))) z =
        A t₀ (U C).card false z.2 :=
      referenceUV_torusMarkedLabeledCumulant_eq_speciesBlock_reflected L hL M h n v hv χ φ hφ P
        (U C) (V Finset.univ) t₀ ht₀' false z
    unfold D'
    simp only [hm, hzero, mul_zero, smul_zero, integral_zero, map_zero]
  let left (t : Equiv.Perm (Fin 2)) : Fin 1 ↪ Fin 2 :=
    (Fin.castAddEmb 1).trans t.symm.toEmbedding
  let right (t : Equiv.Perm (Fin 2)) : Fin 1 ↪ Fin 2 :=
    (Fin.natAddEmb 1).trans t.symm.toEmbedding
  have hone : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i
    simp [Fin.eq_zero i]
  have hs (t : Equiv.Perm (Fin 2)) : Finset.univ.map (left t) = {t.symm 0} := by
    rw [hone, Finset.map_singleton]
    rfl
  have ht (t : Equiv.Perm (Fin 2)) : Finset.univ.map (right t) = V {t.symm 0} := by
    rw [hone, Finset.map_singleton]
    change {right t 0} = (Finset.univ : Finset (Fin 2)) \ {t.symm 0}
    rw [referenceUV_twoSourceSingleton_complement]
    rfl
  have hφt (t : Equiv.Perm (Fin 2)) :
      Fin.append (φ ∘ left t) (φ ∘ right t) = φ ∘ t.symm := by
    funext i
    refine Fin.addCases (m := 1) (n := 1) (motive := fun i =>
      Fin.append (φ ∘ left t) (φ ∘ right t) i = (φ ∘ t.symm) i) ?_ ?_ i
    · intro k
      simp only [Fin.append_left]
      rfl
    · intro k
      simp only [Fin.append_right]
      rfl
  have H (t : Equiv.Perm (Fin 2)) :=
    referenceUV_torusMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit_reflected
      (r := r) (f₁ := 0) (f₂ := 0) L hL M h n v hv χ φ hφ hb
      {t.symm 0} (left t) (right t) (hs t) (ht t) ∅ P
  have hprod := referenceUV_torusOrientedRestoredSourceSplitProduct_pair
    (f₁ := 0) (f₂ := 0) (q₁ := 1) (q₂ := 1) r L hL M h n v hv (v ∘ Neg.neg) (hv.comp continuous_neg) χ φ hφ hb P ∅ j
  have hc₁ (t : Equiv.Perm (Fin 2)) : χ ∘ left t =
      χ ∘ t.symm ∘ (Fin.castAdd 1 : Fin 1 → Fin 2) := rfl
  have hc₂ (t : Equiv.Perm (Fin 2)) : χ ∘ right t =
      χ ∘ t.symm ∘ (Fin.natAdd 1 : Fin 1 → Fin 2) := rfl
  dsimp only at H hprod
  simp only [hφt, hc₁, hc₂] at H
  change ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * R (∑ J, ∑ C, D J C) =
    (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest (∅ : Finset (Fin (2*d))) β Q φ x ∂[B; prod β j])
  rw [hprod]
  simp only [map_sum]
  rw [referenceUV_sum_twoSourceSingletons (fun J => ∑ C, R (D J C))
    (Finset.sum_eq_zero fun C _ => h₀ C) (Finset.sum_eq_zero fun C _ => h₂ C)]
  rw [← mul_assoc (4 : ℂ), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  have H' := H t
  simp only [map_sum] at H'
  simp_rw [hP _ _ (left t) (right t) (hs t) (ht t)]
  rw [mul_inv_rev, mul_assoc]
  rw [show ((r.factorial : ℂ)⁻¹ * (∑ C, R (D' {t.symm 0} C))) = _ from H']
  norm_num [Nat.factorial] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- With two surviving sources and no fermions, the coupling derivative
pairs as the opposite-source trace plus the symmetric scalar product. -/
theorem referenceUV_torusRestoredTwoSource_couplingDerivative_pair_reflected
    (p : GMT20WardTorusParameters) (σ : ℝ × ℝ) (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) 
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (hHat : referenceUV_potentialFourier L (v ∘ Neg.neg) =
      referenceDensityModulatedSample σ (gmt20WardPotentialSample p L))
    (χ : Fin 2 → Bool) (φ : Fin 2 → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (j : Fin 0 ⊕ Fin 2) :
    let P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace 0 := 0
    let B := ContinuousLinearMap.mul ℝ ℂ
    let u : Finset (Fin (2*0)) := ∅
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL M a.1 a.2 x)
    let χ' : Fin 4 → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
    let W (k : ℕ) β := referenceUV_torusRestoredCoefficient (r := k) L hL v χ β M h n j
    let prod := referenceUV_torusOrientedRestoredSourceSplitProduct (f₁ := 0) (f₂ := 0)
      (q₁ := 1) (q₂ := 1) r L hL M h n v (v ∘ Neg.neg) χ
    (↑(r+1) : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; W (r+1) β]) =
      (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
        ∂[B; referenceUV_restoredLabeledSourceTrace L (v ∘ Neg.neg)
          (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n
            (referenceUV_keepSourcePair j))]) +
      (4 : ℂ) * (∑ β, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x ∂[B; prod β j]) := by
  classical
  intro P B u Q χ' W prod
  let T := ReferenceUVSquareTorus L
  let I := Fin ((r+2)+3)
  let a : I := Fin.natAdd (r+2) (1 : Fin 3)
  let b : I := Fin.natAdd (r+2) (2 : Fin 3)
  let K := referenceUV_torusMarkedLabeledCumulant (r := r) L hL M h n (v ∘ Neg.neg) χ φ P
  let F (C D : Finset I) := ∫ z : T × T, (v ∘ Neg.neg) (z.1-z.2) • (K (insert a C) z * K (insert b D) z)
  let R := (monomialBasis 0).coord u
  have h0 := referenceUV_torusRestored_couplingDerivative_readout_reflected (r := r)
    L hL M h n v hv χ φ hφ hb P u j
  have h1 := referenceUV_torusRestoredLabeledSourceTrace_readout_reflected (r := r)
    L hL M h n v hv χ φ hφ hb P u j
  have h2 := referenceUV_torusIntegratedBareCumulant_traceProduct_of_continuous (r := r)
    L hL M h n (v ∘ Neg.neg) (hv.comp continuous_neg) χ φ hφ P
  have h3 := referenceUV_sum_bareLabelSubset (r := r) (q := 2) F
  have h4 := referenceUV_torusTwoSourceLabeledProduct_pair_reflected
    p σ r L hL M h n v hv hHat χ φ hφ hb j
  dsimp only at h0 h1 h2 h3 h4
  change (↑(r+1) : ℂ) * (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; W (r+1) β]) = _ at h0
  change (∑ β : Fin 0 → Bool × Bool, ∫ᵛ x, referenceUV_exteriorCoefficientTest u β Q φ x
    ∂[B; referenceUV_restoredLabeledSourceTrace L (v ∘ Neg.neg)
      (referenceUV_torusRestoredCoefficient (r := r) L hL v χ' β M h n (referenceUV_keepSourcePair j))]) =
    _ at h1
  rw [h0, h1]
  rw [h2]
  change ((r.factorial : ℂ) * (2 : ℕ).factorial)⁻¹ * R (_ + ∑ U ∈ (Finset.univ.map (Fin.castAddEmb 3)).powerset,
      F U (Finset.univ.map (Fin.castAddEmb 3) \ U)) = _
  rw [h3, map_add, mul_add]
  exact congrArg (_ + ·) h4

end TiltedIsing.Impl.RG
