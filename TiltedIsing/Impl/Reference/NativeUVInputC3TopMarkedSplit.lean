-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedProduct
public import TiltedIsing.Impl.Reference.NativeUVInputC3CouplingLabels
public import TiltedIsing.Impl.RG.ReferenceUVTraceProductSpeciesSplit
import all TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitLabelSum
public import TiltedIsing.Impl.RG.ReferenceUVTorusQuarticProductProjection
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitProduct
import TiltedIsing.Impl.Reference.NativeUVInputC3FormalBlocks
import all TiltedIsing.Impl.Reference.GMT20UVVacuumTrace
import Mathlib.Tactic

/-! # Source-label splits for the transported C.3 coupling derivative -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The tested one-marked cumulant uses the same unmarked integrated
words as the unpolarized coupling and source expansion. The point
density is appended exactly once at the final label. -/
theorem nativeUVC3TopOneMarkedCumulant_eq_lastCases
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
    let X := fun i : Fin (r+q) => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL ambient v χ φ i)
    let D := referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)
    nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v χ φ P ω z =
      gaussianCovarianceJointCumulant C (Fin.lastCases D X) := by
  classical
  intro C X D
  let χ' : Fin (q+1) → Bool := fun i => Fin.addCases χ (fun _ : Fin 1 => ω) i
  let φ' : Fin (q+1) → ℝ × ℝ → ℂ := fun i =>
    Fin.addCases φ (fun (_ : Fin 1) (_ : ℝ × ℝ) => (1 : ℂ)) i
  let m := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
  let μ := fun i : Fin (r+(q+1)) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r (q+1) i => m
  let W (i : Fin (r+(q+1))) := referenceUV_externalSubstitution P
    (∫ x, referenceUV_bareSpatialVertex L hL ambient v χ' φ' i x ∂μ i)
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
      · intro j
        simpa [φ'] using hφ j
      · intro j
        simp [φ']
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m := r) (n := q)).surjective k
    unfold X referenceUV_torusIntegratedBareWord
    simp only [Equiv.symm_apply_apply]
    cases j with
    | inl l =>
      simp only [Sum.elim_inl]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inl l)) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_coupling L hL ambient v hv hev χ' φ' l]
    | inr l =>
      simp only [Sum.elim_inr]
      change W ((finSumFinEquiv (m := r) (n := q+1)) (.inr (Fin.castAdd 1 l))) = _
      unfold W
      rw [referenceUV_bareSpatialVertex_integral_source L hL ambient v χ' φ' hφ']
      simp only [χ', φ', Fin.addCases_left]

private theorem gaussianCumulant_even_of_evenWords {I : Type*} [Fintype I] [LinearOrder I]
    {n d : ℕ} (C : Matrix (Fin n) (Fin n) ℂ) (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (A : I → Algebra n) (he : ∀ i, GrassmannEven (A i)) :
    GrassmannEven (gaussianCovarianceJointCumulant C
      (fun i => referenceUV_externalSubstitution P (A i))) := by
  classical
  let U := (Finset.univ : Finset I)
  let e : U ≃ I := Equiv.ofBijective Subtype.val
    ⟨Subtype.val_injective, fun i => ⟨⟨i, Finset.mem_univ i⟩, rfl⟩⟩
  let W (i : I) : Algebra.even n := ⟨A i, he i⟩
  have hc := nativeUVFormalLog_coeff_labels_eq_cumulant C P W U
  have hre := referenceUV_gaussianCovarianceJointCumulant_equiv C
    (fun i => referenceUV_externalSubstitution P (A i))
    (fun i j => ((he i).commute (A j)).map _) e
  rw [← hre]
  change GrassmannEven (gaussianCovarianceJointCumulant C
    (fun i : U => referenceUV_externalSubstitution P (W i).val))
  rw [← hc]
  exact Subtype.property _

/-- Gaussian integration preserves the even parity of the transported
pointwise marked cumulants. -/
theorem nativeUVC3TopOneMarkedCumulant_even
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L) :
    GrassmannEven (nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v χ φ P ω z) := by
  classical
  let C := -nativeUVC3TopBandCovarianceOn L hL top h M ambient
  let D := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  let A : Fin ((r+q)+1) → Algebra D :=
    Fin.lastCases (referenceUV_densityOnTorus L hL ambient ω z)
      (referenceUV_torusIntegratedBareWord L hL ambient v χ φ)
  have he (i : Fin ((r+q)+1)) : GrassmannEven (A i) := by
    refine Fin.lastCases (n := r+q) (motive := fun i => GrassmannEven (A i)) ?_ ?_ i
    · simpa only [A, Fin.lastCases_last] using referenceUV_densityOnTorus_even L hL ambient ω z
    · intro j
      simpa only [A, Fin.lastCases_castSucc] using
        referenceUV_torusIntegratedBareWord_even L hL ambient v hv hev χ φ hφ j
  have H := gaussianCumulant_even_of_evenWords C P A he
  unfold A at H
  rw [externalSubstitution_finLastCases] at H
  rw [nativeUVC3TopOneMarkedCumulant_eq_lastCases L hL top h M ambient v hv hev χ φ
    (fun i => (hφ i).measurable) P ω z]
  exact H

/-- A marked subfamily can be read on its own ordered list of
coupling and source indices, with its mark kept at the specified point. -/
private theorem nativeUVC3TopOneMarkedCumulant_eq_of_labelEquiv
    {I : Type*} [LinearOrder I] {r q d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Measurable (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) (ω : Bool) (z : ReferenceUVSquareTorus L)
    (S : Finset I) (a : I) (ha : a ∉ S) (e : Fin (r+q) ≃ S)
    (W : I → GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) d)
    (hW : ∀ i j, Commute (W i) (W j))
    (hbase : ∀ i, W (e i) = referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL ambient v χ φ i))
    (hmark : W a = referenceUV_externalSubstitution P (referenceUV_densityOnTorus L hL ambient ω z)) :
    gaussianCovarianceJointCumulant (-nativeUVC3TopBandCovarianceOn L hL top h M ambient)
        (fun i : ↥(insert a S) => W i) =
      nativeUVC3TopOneMarkedCumulant (r := r) L hL top h M ambient v χ φ P ω z := by
  rw [referenceUV_gaussianCovarianceJointCumulant_insert_last _ S a ha e W hW,
    nativeUVC3TopOneMarkedCumulant_eq_lastCases L hL top h M ambient v hv hev χ φ hφ P ω z]
  rw [hmark, show (fun i => W (e i)) =
    (fun i => referenceUV_externalSubstitution P
      (referenceUV_torusIntegratedBareWord L hL ambient v χ φ i)) from funext hbase]

/-- Restrict a distinguished-source cumulant to one specified
subfamily of coupling and source labels. The other mark drops out
exactly because it is outside the cumulant's label set. -/
private theorem nativeUVC3TopMarkedLabeledCumulant_eq_oneMarked
    {r q r' q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    let B := (referenceUV_bareBlockEmbedding e t).trans (Fin.castAddEmb 3)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map B
    nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P (insert a S) z =
      nativeUVC3TopOneMarkedCumulant (r := r') L hL top h M ambient v (χ ∘ t) (φ ∘ t) P ω
        (if ω then z.1 else z.2) := by
  classical
  intro a B S
  let W := referenceUV_torusMarkedLabeledWord (r := r) L hL ambient v χ φ z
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
    referenceUV_torusMarkedLabeledWord_even L hL ambient v hv hev χ φ hφ z i
  refine nativeUVC3TopOneMarkedCumulant_eq_of_labelEquiv L hL top h M ambient v hv hev
    (χ ∘ t) (φ ∘ t) (fun i => (hφ (t i)).measurable) P ω (if ω then z.1 else z.2) S a ha E
    (fun i => referenceUV_externalSubstitution P (W i))
    (fun i j => ((he i).commute (W j)).map _) ?_ ?_
  · intro i
    apply congrArg (referenceUV_externalSubstitution P)
    change referenceUV_torusMarkedLabeledWord (r := r) L hL ambient v χ φ z
      (Fin.castAdd 3 (referenceUV_bareBlockEmbedding e t i)) = _
    simp only [referenceUV_torusMarkedLabeledWord, Fin.addCases_left]
    exact referenceUV_torusIntegratedBareWord_restrict L hL ambient v χ φ e t i
  · apply congrArg (referenceUV_externalSubstitution P)
    cases ω <;> simp [a, W, referenceUV_torusMarkedLabeledWord, Fin.addCases_right]

/-- A labeled block assigned its own unmarked source list gives the
single-marked cumulant of that list and of its number of coupling labels. -/
theorem nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock
    {r q q' d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (C : Finset (Fin r)) (J : Finset (Fin q)) (t : Fin q' ↪ Fin q)
    (ht : (Finset.univ : Finset (Fin q')).map t = J)
    (ω : Bool) (z : ReferenceUVSquareTorus L × ReferenceUVSquareTorus L) :
    let a := Fin.natAdd (r+q) (if ω then (1 : Fin 3) else 2)
    nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
      (insert a (referenceUV_bareLabelSubset C J)) z =
    nativeUVC3TopOneMarkedCumulant (r := C.card) L hL top h M ambient v (χ ∘ t) (φ ∘ t) P ω
      (if ω then z.1 else z.2) := by
  intro a
  have hC := referenceUV_finsetLabelEmbedding_map_univ C
  rw [referenceUV_bareLabelSubset_eq_map_of_restrictions C J (referenceUV_finsetLabelEmbedding C) t hC ht]
  exact nativeUVC3TopMarkedLabeledCumulant_eq_oneMarked L hL top h M ambient v hv hev χ φ hφ
    (referenceUV_finsetLabelEmbedding C) t P ω z

/-- For one fixed division of the source labels, the coupling labels
sum to the ordinary convolution of bare-coupling orders. The two
remaining factorials belong to the source lists including their marks. -/
theorem nativeUVC3TopMarkedProduct_sumCoupling_eq_orderedPairings_of_sourceSplit
    {r q q₁ q₂ f₁ f₂ d : ℕ}
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (hev : ∀ z, v (-z) = v z)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (J : Finset (Fin q)) (t₁ : Fin q₁ ↪ Fin q) (t₂ : Fin q₂ ↪ Fin q)
    (ht₁ : (Finset.univ : Finset (Fin q₁)).map t₁ = J)
    (ht₂ : (Finset.univ : Finset (Fin q₂)).map t₂ = Finset.univ \ J)
    (u : Finset (Fin (2*d)))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d) :
    let T := ReferenceUVSquareTorus L
    let B := ContinuousLinearMap.mul ℝ ℂ
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let χ₁ := referenceUV_appendMarkedColor (χ ∘ t₁) true
    let χ₂ := referenceUV_appendMarkedColor (χ ∘ t₂) false
    let W₁ k (β : Fin f₁ → Bool × Bool) := nativeUVC3TopFullCoefficient (r := k)
      L hL v top h M χ₁ β (.inr (Fin.last q₁))
    let W₂ k (β : Fin f₂ → Bool × Bool) := nativeUVC3TopFullCoefficient (r := k)
      L hL v top h M χ₂ β (.inr (Fin.last q₂))
    let a := Fin.natAdd (r+q) (1 : Fin 3)
    let b := Fin.natAdd (r+q) (2 : Fin 3)
    let K := nativeUVMarkedLabeledCumulant (r := r) L hL ambient (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) v χ φ P
    let E := referenceUV_exteriorComponent (d := d)
    (r.factorial : ℂ)⁻¹ * (monomialBasis d).coord u
      (∑ C : Finset (Fin r),
        ∫ z : T × T, v (z.1-z.2) •
          (E f₁ (K (insert a (referenceUV_bareLabelSubset C J)) z) *
            E f₂ (K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z))) =
    (((q₁+1).factorial : ℂ) * ((q₂+1).factorial : ℂ)) *
      ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
        ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
          ∂[B; referenceUV_restoredSourceProduct L v (W₁ k β₁) (W₂ (r-k) β₂)] := by
  classical
  intro T B Q χ₁ χ₂ W₁ W₂ a b K E
  let F (k : ℕ) := nativeUVC3TopOneMarkedCumulant (r := k) L hL top h M ambient v (χ ∘ t₁) (φ ∘ t₁) P true
  let G (k : ℕ) := nativeUVC3TopOneMarkedCumulant (r := k) L hL top h M ambient v (χ ∘ t₂) (φ ∘ t₂) P false
  have ha (C : Finset (Fin r)) (z : T × T) :
      K (insert a (referenceUV_bareLabelSubset C J)) z = F C.card z.1 :=
    nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P C J t₁ ht₁ true z
  have hb' (C : Finset (Fin r)) (z : T × T) :
      K (insert b (referenceUV_bareLabelSubset (Finset.univ \ C) (Finset.univ \ J))) z =
        G (Finset.univ \ C).card z.2 :=
    nativeUVC3TopMarkedLabeledCumulant_eq_speciesBlock L hL top h M ambient v hv hev χ φ hφ P
      (Finset.univ \ C) (Finset.univ \ J) t₂ ht₂ false z
  simp_rw [ha, hb', map_sum]
  let D (k l : ℕ) := (monomialBasis d).coord u
    (∫ z : T × T, v (z.1-z.2) • (E f₁ (F k z.1) * E f₂ (G l z.2)))
  have hc := firstSource_subset_card_convolution (Finset.univ : Finset (Fin r)) D
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at hc
  change (r.factorial : ℂ)⁻¹ * (∑ C : Finset (Fin r), D C.card (Finset.univ \ C).card) = _
  simp only [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin] at hc ⊢
  rw [hc, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have H := nativeUVC3TopRestoredMarkedProduct_pair_exterior (r₁ := k) (r₂ := r-k)
    L hL top h M ambient hh hambient v hv hev v hv (χ ∘ t₁) (χ ∘ t₂) (φ ∘ t₁) (φ ∘ t₂)
    (fun i => hφ (t₁ i)) (fun i => hφ (t₂ i)) (fun i => hb (t₁ i)) (fun i => hb (t₂ i)) u
    (.inr (Fin.last q₁) : Fin f₁ ⊕ Fin (q₁+1)) (.inr (Fin.last q₂) : Fin f₂ ⊕ Fin (q₂+1)) P
  change (∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append (φ ∘ t₁) (φ ∘ t₂)) x
    ∂[B; referenceUV_restoredSourceProduct L v (W₁ k β₁) (W₂ (r-k) β₂)]) =
    (((k.factorial : ℂ) * ((q₁+1).factorial : ℂ))⁻¹ *
      (((r-k).factorial : ℂ) * ((q₂+1).factorial : ℂ))⁻¹) * D k (r-k) at H
  have hkr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [H, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, coupling_label_factor r k q₁ q₂ hkr]

end TiltedIsing.Impl.Reference
