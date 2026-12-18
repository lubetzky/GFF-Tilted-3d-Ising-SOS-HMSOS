-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopMarkedProduct
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTracePairing
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.RG.ReferenceUVTorusRestoredProductSupport
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import Mathlib.Tactic

/-! # The projected quartic product of transported C.3 coefficients -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The ordered quartic product of the two opposite-source kernels
with two fermions each, at fixed total bare-coupling order. -/
@[expose] noncomputable def nativeUVC3TopFullQuarticOrderedProduct
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (α : Fin 4 → Bool × Bool) :
    VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  ∑ k ∈ Finset.range (r+1), referenceUV_restoredSourceProduct L v
    (nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => true)
      (fun i : Fin 2 => α (Fin.castAdd 2 i)) (.inr 0))
    (nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M (fun _ : Fin 1 => false)
      (fun i : Fin 2 => α (Fin.natAdd 2 i)) (.inr 0))

/-- The quartic product with the exterior projection on all surviving
fermion slots. Its restored form is independent of the output pin. -/
@[expose] noncomputable def nativeUVC3TopFullQuarticProduct
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient
    (fun _ β _ => nativeUVC3TopFullQuarticOrderedProduct r L hL top h M v β) Fin.elim0 α j

/-- Each ordered summand has finite variation on the central chart. -/
theorem nativeUVC3TopFullQuarticProduct_term_finite_central
    (r k : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (α : Fin 4 → Bool × Bool) :
    let W := referenceUV_restoredSourceProduct L v
      (nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => true)
        (fun i : Fin 2 => α (Fin.castAdd 2 i)) (.inr 0))
      (nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M (fun _ : Fin 1 => false)
        (fun i : Fin 2 => α (Fin.natAdd 2 i)) (.inr 0))
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  let P := nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => true)
    (fun i : Fin 2 => α (Fin.castAdd 2 i)) (.inr 0)
  let M' := nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M (fun _ : Fin 1 => false)
    (fun i : Fin 2 => α (Fin.natAdd 2 i)) (.inr 0)
  have : IsFiniteMeasure P.variation := topFullCoefficient_finiteVariation
    L hL v hv top h M _ _ (.inr 0)
  have : IsFiniteMeasure M'.variation := topFullCoefficient_finiteVariation
    L hL v hv top h M _ _ (.inr 0)
  exact referenceUV_restoredSourceProduct_finite_central L v hv P M'
    (nativeUVC3TopFullCoefficient_ae_central (r := k) L hL v hv _ _ top h M (.inr 0))
    (nativeUVC3TopFullCoefficient_ae_central (r := r-k) L hL v hv _ _ top h M (.inr 0))

private theorem topQuarticOrderedProduct_finite_central
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v) (α : Fin 4 → Bool × Bool) :
    let W := nativeUVC3TopFullQuarticOrderedProduct r L hL top h M v α
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  let ν (k : ℕ) := referenceUV_restoredSourceProduct L v
    (nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => true)
      (fun i : Fin 2 => α (Fin.castAdd 2 i)) (.inr 0))
    (nativeUVC3TopFullCoefficient (r := r-k) L hL v top h M (fun _ : Fin 1 => false)
      (fun i : Fin 2 => α (Fin.natAdd 2 i)) (.inr 0))
  change IsFiniteMeasure (∑ k ∈ Finset.range (r+1), ν k).variation ∧ _
  have : IsFiniteMeasure (∑ k ∈ Finset.range (r+1), (ν k).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun k _ =>
      (nativeUVC3TopFullQuarticProduct_term_finite_central r k L hL top h M v hv α).1.measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le _ _), ?_⟩
  unfold W nativeUVC3TopFullQuarticOrderedProduct
  simpa only [one_smul] using referenceUV_finsetSum_ae_central L (Finset.range (r+1)) (fun _ => 1)
    ν (fun k _ => (nativeUVC3TopFullQuarticProduct_term_finite_central r k L hL top h M v hv α).2)

/-- Total variation and central support pass through the exterior
projection of the ordered quartic product. -/
theorem nativeUVC3TopFullQuarticProduct_finite_central
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    let W := nativeUVC3TopFullQuarticProduct r L hL top h M v α j
    IsFiniteMeasure W.variation ∧
      (∀ᵐ x ∂W.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i) := by
  intro W
  constructor
  · exact referenceUV_symmetrizeCoefficient_finiteVariation
      _ (fun _ β _ => (topQuarticOrderedProduct_finite_central r L hL top h M v hv β).1) _ α j
  · exact referenceUV_symmetrizeCoefficient_ae_central L _ (fun _ β _ =>
      (topQuarticOrderedProduct_finite_central r L hL top h M v hv β).2) _ α j

/-- The product projection is alternating in all four fermion slots. -/
theorem nativeUVC3TopFullQuarticProduct_map_fermionPerm
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0)
    (p : Equiv.Perm (Fin 4)) :
    let W := fun β => nativeUVC3TopFullQuarticProduct r L hL top h M v β j
    (W α).map (fun x => x ∘ p.sumCongr (Equiv.refl (Fin 0))) = (p.sign : ℂ) • W (α ∘ p) := by
  intro W
  let A := fun (_ : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (_ : Fin 4 ⊕ Fin 0) =>
    nativeUVC3TopFullQuarticOrderedProduct r L hL top h M v β
  let t := Equiv.refl (Fin 0)
  have he := referenceUV_symmetrizeCoefficient_map_permute A Fin.elim0 α j p t
  change W (α ∘ p) = (p.sign : ℂ) • (W α).map (fun x => x ∘ p.sumCongr t) at he
  have hs : (p.sign : ℂ) * (p.sign : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hsign | hsign <;> simp [hsign]
  symm
  simpa only [smul_smul, hs, one_smul] using
    congrArg (fun ν : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ => (p.sign : ℂ) • ν) he

/-- Moving the exterior projection onto the tests leaves the paired
quartic product unchanged. The ordered fermion words are exactly the
appendings of the two incoming words. -/
theorem nativeUVC3TopFullQuarticProduct_pair
    (r : ℕ) {d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)) →ₗ[ℂ]
      GeneratorSpace d)
    (u : Finset (Fin (2*d))) (j : Fin 4 ⊕ Fin 0) :
    let Q := fun (a : Bool × Bool) x => P (referenceUV_positionFieldVector L hL ambient a.1 a.2 x)
    let φ : Fin 0 → ℝ × ℝ → ℂ := Fin.elim0
    let B := ContinuousLinearMap.mul ℝ ℂ
    let W (k : ℕ) (ω : Bool) (β : Fin 2 → Bool × Bool) :=
      nativeUVC3TopFullCoefficient (r := k) L hL v top h M (fun _ : Fin 1 => ω) β (.inr 0)
    (∑ α, ∫ᵛ x, referenceUV_exteriorCoefficientTest u α Q φ x
      ∂[B; nativeUVC3TopFullQuarticProduct r L hL top h M v α j]) =
    ∑ k ∈ Finset.range (r+1), ∑ β₁, ∑ β₂,
      ∫ᵛ x, referenceUV_exteriorCoefficientTest u (Fin.append β₁ β₂) Q (Fin.append φ φ) x
        ∂[B; referenceUV_restoredSourceProduct L v (W k true β₁) (W (r-k) false β₂)] := by
  classical
  intro Q φ B W
  let A := fun (_ : Fin 0 → Bool) (β : Fin 4 → Bool × Bool) (_ : Fin 4 ⊕ Fin 0) =>
    nativeUVC3TopFullQuarticOrderedProduct r L hL top h M v β
  have hQ (a : Bool × Bool) : Continuous (Q a) :=
    P.continuous_of_finiteDimensional.comp (referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
  have hQB (a : Bool × Bool) : ∃ K, ∀ x, ‖Q a x‖ ≤ K := by
    obtain ⟨K,hK⟩ := referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2
    let F := P.toContinuousLinearMap
    exact ⟨‖F‖*K, fun x => (F.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg _))⟩
  have htests (β : Fin 4 → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q hQ hQB φ
      (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
  have he := referenceUV_symmetrizeCoefficient_pair_exterior A
    (fun _ β _ => (topQuarticOrderedProduct_finite_central r L hL top h M v hv β).1)
    (fun _ _ _ _ => rfl) Fin.elim0 j u Q φ (fun β => (htests β).1) (fun β => (htests β).2)
  have hφ (p : Equiv.Perm (Fin 0)) : φ ∘ p.symm = φ := funext fun i => Fin.elim0 i
  letI : Unique (Equiv.Perm (Fin 0)) := ⟨⟨1⟩, fun p => Subsingleton.elim p 1⟩
  simp only [hφ, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, A, Fintype.sum_unique] at he
  refine he.trans ?_
  let τ (k : ℕ) (α : Fin 4 → Bool × Bool) :=
    referenceUV_restoredSourceProduct L v (W k true (fun i : Fin 2 => α (Fin.castAdd 2 i)))
      (W (r-k) false (fun i : Fin 2 => α (Fin.natAdd 2 i)))
  let test (α : Fin 4 → Bool × Bool) := referenceUV_exteriorCoefficientTest u α Q φ
  have hi (α : Fin 4 → Bool × Bool) (k : ℕ) : (τ k α).Integrable (test α) := by
    have : IsFiniteMeasure (τ k α).variation :=
      (nativeUVC3TopFullQuarticProduct_term_finite_central r k L hL top h M v hv α).1
    obtain ⟨h₁,K,h₂⟩ := htests α
    exact Integrable.of_bound h₁.aestronglyMeasurable K (Filter.Eventually.of_forall h₂)
  change (∑ α, ∫ᵛ x, test α x ∂[B; ∑ k ∈ Finset.range (r+1), τ k α]) = _
  simp_rw [VectorMeasure.integral_finsetSum_vectorMeasure (fun k _ => hi _ k)]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fintype.sum_prod_type']
  let e := Fin.appendEquiv (α := Bool × Bool) 2 2
  apply Fintype.sum_equiv e.symm
  intro α
  have he' : (Fin.append (e.symm α).1 (e.symm α).2) = α := e.apply_symm_apply α
  have h₁ (i : Fin 2) : (e.symm α).1 i = α (Fin.castAdd 2 i) := rfl
  have h₂ (i : Fin 2) : (e.symm α).2 i = α (Fin.natAdd 2 i) := rfl
  rw [he', show (e.symm α).1 = _ from funext h₁, show (e.symm α).2 = _ from funext h₂]
  unfold test τ
  rw [show Fin.append φ φ = φ from funext fun i => Fin.elim0 i]

end TiltedIsing.Impl.Reference
