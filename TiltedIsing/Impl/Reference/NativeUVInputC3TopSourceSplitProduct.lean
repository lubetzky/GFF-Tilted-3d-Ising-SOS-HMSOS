-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedProduct
public import TiltedIsing.Impl.RG.ReferenceUVTorusSourceSplitProduct
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import Mathlib.Tactic

/-! # Restored source-split products for the transported C.3 band -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The restored ordered source product for one split of the bare
coupling order and of the surviving fermion and source degrees. -/
@[expose] noncomputable def nativeUVC3TopFullSourceSplitTerm
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_restoredSourceProduct L v
    (nativeUVC3TopFullCoefficient (r := k) L hL v top h M
      (referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true)
      (α ∘ Fin.castAdd f₂) (.inr (Fin.last q₁)))
    (nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M
      (referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false)
      (α ∘ Fin.natAdd f₁) (.inr (Fin.last q₂)))

/-- Sum over split coupling orders and project onto the usual
alternating fermion and symmetric source kernel family. -/
@[expose] noncomputable def nativeUVC3TopFullSourceSplitProduct
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun χ' β _ =>
    ∑ k ∈ Finset.range (r+1), nativeUVC3TopFullSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v χ' β) χ α j

/-- Every summand of the source split is finite and centrally supported. -/
theorem nativeUVC3TopFullSourceSplitTerm_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r k : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    let W := nativeUVC3TopFullSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v χ α
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  let χ₁ := referenceUV_appendMarkedColor (χ ∘ Fin.castAdd q₂) true
  let χ₂ := referenceUV_appendMarkedColor (χ ∘ Fin.natAdd q₁) false
  let P := nativeUVC3TopFullCoefficient (r := k) L hL v top h M χ₁
    (α ∘ Fin.castAdd f₂) (.inr (Fin.last q₁))
  let Q := nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M χ₂
    (α ∘ Fin.natAdd f₁) (.inr (Fin.last q₂))
  haveI : IsFiniteMeasure P.variation := topFullCoefficient_finiteVariation
    L hL v hv top h M χ₁ _ (.inr (Fin.last q₁))
  haveI : IsFiniteMeasure Q.variation := topFullCoefficient_finiteVariation
    L hL v hv top h M χ₂ _ (.inr (Fin.last q₂))
  exact referenceUV_restoredSourceProduct_finite_central L v hv P Q
    (nativeUVC3TopFullCoefficient_ae_central (r := k) L hL v hv χ₁ _ top h M _)
    (nativeUVC3TopFullCoefficient_ae_central (r := r-k) L hL v hv χ₂ _ top h M _)

private theorem orderedSourceSplitSum_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool) :
    let ν (k : ℕ) := nativeUVC3TopFullSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v χ α
    let W := ∑ k ∈ Finset.range (r+1), ν k
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro ν W
  have h (k : ℕ) := nativeUVC3TopFullSourceSplitTerm_finite_central
    (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v hv χ α
  have : IsFiniteMeasure (∑ k ∈ Finset.range (r+1), (ν k).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ => (h k).1.measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _), ?_⟩
  simpa only [one_smul] using referenceUV_finsetSum_ae_central L (Finset.range (r+1)) (fun _ => 1)
    ν (fun k _ => (h k).2)

/-- The projected split product has finite variation on the chart
required for Fourier uniqueness. -/
theorem nativeUVC3TopFullSourceSplitProduct_finite_central
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin (q₁+q₂) → Bool) (α : Fin (f₁+f₂) → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    let W := nativeUVC3TopFullSourceSplitProduct
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r L hL top h M v χ α j
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  have H (χ' : Fin (q₁+q₂) → Bool) (β : Fin (f₁+f₂) → Bool × Bool) :=
    orderedSourceSplitSum_finite_central (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
      r L hL top h M v hv χ' β
  exact ⟨referenceUV_symmetrizeCoefficient_finiteVariation _ (fun χ' β _ => (H χ' β).1) χ α j,
    referenceUV_symmetrizeCoefficient_ae_central L _ (fun χ' β _ => (H χ' β).2) χ α j⟩

/-- The split product alternates in the surviving fermion slots. -/
theorem nativeUVC3TopFullSourceSplitProduct_map_fermionPerm
    {f₁ f₂ q₁ q₂ : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin (q₁+q₂) → Bool)
    (α : Fin (f₁+f₂) → Bool × Bool) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂))
    (p : Equiv.Perm (Fin (f₁+f₂))) :
    let W := fun β => nativeUVC3TopFullSourceSplitProduct
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r L hL top h M v χ β j
    (W α).map (fun x => x ∘ p.sumCongr (Equiv.refl (Fin (q₁+q₂)))) =
      (p.sign : ℂ) • W (α ∘ p) := by
  intro W
  let A (χ' : Fin (q₁+q₂) → Bool) (β : Fin (f₁+f₂) → Bool × Bool) (_ : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :=
    ∑ k ∈ Finset.range (r+1), nativeUVC3TopFullSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v χ' β
  let t := Equiv.refl (Fin (q₁+q₂))
  have he := referenceUV_symmetrizeCoefficient_map_permute A χ α j p t
  change W (α ∘ p) = (p.sign : ℂ) • (W α).map (fun x => x ∘ p.sumCongr t) at he
  have hs : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hsign | hsign <;> simp [hsign]
  symm
  simpa only [smul_smul, hs, one_smul] using
    congrArg (fun ν : VectorMeasure ((Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) → ℝ × ℝ) ℂ => (p.sign : ℂ) • ν) he

/-- The pairing of the split product is the average over all source
permutations of the ordered exterior pairings. This carries both
the source colors and their tests through the same relabeling. -/
theorem nativeUVC3TopFullSourceSplitProduct_pair
    {f₁ f₂ q₁ q₂ d : ℕ} (r : ℕ)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin (q₁+q₂) → Bool) (φ : Fin (q₁+q₂) → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let B := ContinuousLinearMap.mul ℝ ℂ
    let W₁ (t : Equiv.Perm (Fin (q₁+q₂))) (k : ℕ) (β : Fin f₁ → Bool × Bool) :=
      nativeUVC3TopFullCoefficient (r := k) L hL v top h M
        (referenceUV_appendMarkedColor (χ ∘ t.symm ∘ Fin.castAdd q₂) true)
        β (.inr (Fin.last q₁))
    let W₂ (t : Equiv.Perm (Fin (q₁+q₂))) (k : ℕ) (β : Fin f₂ → Bool × Bool) :=
      nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M
        (referenceUV_appendMarkedColor (χ ∘ t.symm ∘ Fin.natAdd q₁) false)
        β (.inr (Fin.last q₂))
    (∑ α, ∫ᵛ x, referenceUV_exteriorCoefficientTest u α Q φ x
      ∂[B; nativeUVC3TopFullSourceSplitProduct (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂)
        r L hL top h M v χ α j]) =
    (((q₁+q₂).factorial : ℂ))⁻¹ * ∑ t : Equiv.Perm (Fin (q₁+q₂)), ∑ k ∈ Finset.range (r+1),
      ∑ β₁, ∑ β₂, ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (φ ∘ t.symm) x
        ∂[B; referenceUV_restoredSourceProduct L v (W₁ t k β₁) (W₂ t k β₂)] := by
  classical
  intro Q B W₁ W₂
  let A (χ' : Fin (q₁+q₂) → Bool) (β : Fin (f₁+f₂) → Bool × Bool) (_ : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) :=
    ∑ k ∈ Finset.range (r+1), nativeUVC3TopFullSourceSplitTerm
      (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v χ' β
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htests (β : Fin (f₁+f₂) → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => (hφ i).measurable) hb
  have he := referenceUV_symmetrizeCoefficient_pair_exterior A
    (fun χ' β _ => (orderedSourceSplitSum_finite_central (f₁ := f₁) (f₂ := f₂)
      (q₁ := q₁) (q₂ := q₂) r L hL top h M v hv χ' β).1)
    (fun _ _ _ _ => rfl) χ j u Q φ (fun β => (htests β).1) (fun β => (htests β).2)
  refine he.trans (congrArg (fun z : ℂ => (((q₁+q₂).factorial : ℂ))⁻¹ * z) ?_)
  refine Finset.sum_congr rfl fun t _ => ?_
  let τ (k : ℕ) (β : Fin (f₁+f₂) → Bool × Bool) := nativeUVC3TopFullSourceSplitTerm
    (f₁ := f₁) (f₂ := f₂) (q₁ := q₁) (q₂ := q₂) r k L hL top h M v (χ ∘ t.symm) β
  let test (β : Fin (f₁+f₂) → Bool × Bool) := referenceUV_exteriorCoefficientTest u β Q (φ ∘ t.symm)
  have hi (β : Fin (f₁+f₂) → Bool × Bool) (k : ℕ) : (τ k β).Integrable (test β) := by
    have : IsFiniteMeasure (τ k β).variation :=
      (nativeUVC3TopFullSourceSplitTerm_finite_central (f₁ := f₁) (f₂ := f₂)
        (q₁ := q₁) (q₂ := q₂) r k L hL top h M v hv (χ ∘ t.symm) β).1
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

end TiltedIsing.Impl.Reference
