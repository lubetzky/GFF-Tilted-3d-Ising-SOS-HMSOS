-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockCumulants
import Mathlib.Tactic

/-! # Algebra readout of one restored incoming block

The coordinate identities reconstruct the homogeneous incoming
polynomial, so that a Gaussian shell substitution may act on the
entire block before the connected cumulant is taken.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Reconstruct one incoming exterior sector from its actual restored
coefficient measures. The coupling and source factorials undo the
polarized measure normalization, exactly once for this block. -/
theorem referenceUV_torusFormalLog_bareBlock_degree_eq_restoredPairings_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))]
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q') :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let U := {u : Finset (Fin (2*m)) // Even u.card ∧ u.card = f}
    let a := fun (u : U) => Sum.map (Fin.cast u.property.2.symm) id j
    let T := fun (u : U) (β : Fin u.val.card → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u.val β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      ∑ u : U,
        (((r'.factorial : ℂ) * (q'.factorial : ℂ)) *
          ∑ β, ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n (a u)]) •
        monomialBasis m u.val := by
  classical
  intro m S cell μ X HX W Q U a T hT hbound
  have hpair (u : U) :
      (monomialBasis m).coord u.val (coeff (referenceUV_labelIndex S) W : Algebra.even m) =
        ((r'.factorial : ℂ) * (q'.factorial : ℂ)) *
          ∑ β, ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n (a u)] := by
    have hu := referenceUV_torusFormalLog_bareBlock_coord_eq_restoredPairings e t L hL M h n
      v hv χ φ hφ u.val (a u) LinearMap.id (hT u) (hbound u)
    dsimp only at hu
    have hfact : (r'.factorial : ℂ) * (q'.factorial : ℂ) ≠ 0 := mul_ne_zero
      (by exact_mod_cast Nat.factorial_ne_zero r') (by exact_mod_cast Nat.factorial_ne_zero q')
    apply (inv_mul_eq_iff_eq_mul₀ hfact).mp
    exact hu
  simp_rw [← hpair]
  let D := (Finset.univ : Finset (Finset (Fin (2*m)))).filter
    (fun u => Even u.card ∧ u.card = f)
  change (∑ u ∈ D, (monomialBasis m).coord u
      (coeff (referenceUV_labelIndex S) W : Algebra.even m) • monomialBasis m u) = _
  exact Finset.sum_subtype D (p := fun u => Even u.card ∧ u.card = f)
    (fun u => by simp [D]) (fun u : Finset (Fin (2*m)) =>
      (monomialBasis m).coord u (coeff (referenceUV_labelIndex S) W : Algebra.even m) •
        monomialBasis m u)

set_option backward.isDefEq.respectTransparency false in
/-- The restored upper-band measures reconstruct an entire incoming
word on the common carrier. Testing coordinates outside its exterior
degree contributes zero. -/
theorem referenceUV_torusFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))] (hf : Even f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q') :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      (((r'.factorial : ℂ) * (q'.factorial : ℂ))) •
        ∑ β : Fin f → Bool × Bool, ∑ u : Finset (Fin (2*m)),
          (∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n j]) •
            monomialBasis m u := by
  classical
  intro m S cell μ X HX W Q T hT hb
  let D := (Finset.univ : Finset (Finset (Fin (2*m)))).filter
    (fun u => Even u.card ∧ u.card = f)
  let U := {u : Finset (Fin (2*m)) // Even u.card ∧ u.card = f}
  let R (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) :=
    ∫ᵛ y, T u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
      referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n j]
  let a (u : U) := Sum.map (Fin.cast u.property.2.symm) id j
  let G (u : U) (β : Fin u.val.card → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest u.val β Q (φ ∘ t)
  have hG (u : U) : (∀ β, Measurable (G u β)) ∧ (∀ β, ∃ C : ℝ, ∀ y, ‖G u β y‖ ≤ C) := by
    obtain ⟨u, hu, he⟩ := u
    subst f
    exact ⟨hT u, hb u⟩
  have hread := referenceUV_torusFormalLog_bareBlock_degree_eq_restoredPairings_of_boundedTests
    e t L hL M h n v hv χ φ hφ j (fun u => (hG u).1) (fun u => (hG u).2)
  dsimp only at hread
  change (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val = _ at hread
  rw [hread, Finset.sum_comm, Finset.smul_sum]
  let c := ((r'.factorial : ℂ) * (q'.factorial : ℂ))
  have hzero (u : Finset (Fin (2*m))) (hu : u ∉ D) (β : Fin f → Bool × Bool) :
      R u β = 0 := by
    have hcard : f ≠ u.card := by
      intro he
      exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hf, he.symm⟩)
    have ht (y : (Fin f ⊕ Fin q') → ℝ × ℝ) : T u β y = 0 := by
      unfold T referenceUV_exteriorCoefficientTest
      rw [Module.Basis.coord_apply,
        monomialBasis_repr_eq_zero_of_mem_exteriorPower _ (ExteriorAlgebra.ιMulti_range ℂ f
          (Set.mem_range_self (fun i => Q (β i) (y (.inl i))))) u hcard, mul_zero]
    simp [R, ht]
  symm
  have hsub := Finset.sum_subset (Finset.subset_univ D)
    (f := fun u => c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u)
    (fun u _ hu => by simp only [hzero u hu, zero_smul, Finset.sum_const_zero, smul_zero])
  change (∑ u, c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u) = _
  rw [← hsub]
  rw [Finset.sum_subtype D (p := fun u => Even u.card ∧ u.card = f)
    (fun u => by simp [D]) (fun u => c • ∑ β : Fin f → Bool × Bool, R u β • monomialBasis m u)]
  apply Finset.sum_congr rfl
  rintro ⟨u, hu, he⟩ _
  subst f
  rw [Finset.smul_sum]
  simp only [smul_smul]
  rw [← Finset.sum_smul, ← Finset.mul_sum]
  have hj : Sum.map (Fin.cast (rfl : u.card = u.card)) id j = j := by
    cases j <;> rfl
  simp only [R, T, Q, c, hj, m]

set_option backward.isDefEq.respectTransparency false in
/-- The formal incoming coefficient vanishes above the number of
bare fermion slots. A larger Fourier basis creates no new orders. -/
theorem referenceUV_torusFormalLog_bareBlock_degree_eq_zero_of_degree_gt_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))] (hf : 4 * (r'+q') < f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0 := by
  classical
  intro m S cell μ X HX W Q T hT hb
  apply Subtype.ext
  by_cases he : Even f
  · let j : Fin f ⊕ Fin q' := .inl ⟨0, by omega⟩
    have hp := referenceUV_torusFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests
      he e t L hL M h n v hv χ φ hφ j hT hb
    dsimp only at hp
    rw [hp]
    simp only [referenceUV_torusRestoredCoefficient_eq_zero_of_degree_gt hf,
      VectorMeasure.integral_zero_vectorMeasure, zero_smul, Finset.sum_const_zero, smul_zero] <;> rfl
  · have h : (Finset.univ : Finset (Finset (Fin (2*m)))).filter
        (fun u => Even u.card ∧ u.card = f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hEven, hcard⟩ := (Finset.mem_filter.mp hu).2
      exact he (hcard ▸ hEven)
    dsimp only [m] at h
    simp only [referenceUV_evenExteriorDegree, h, Finset.sum_empty, Subalgebra.coe_zero]

set_option backward.isDefEq.respectTransparency false in
/-- Apply the exact shell substitution to the reconstructed sectors
in one incoming block family. Each polarization normalization is
removed from the block where it occurs. -/
theorem referenceUV_torusIncomingBlockCumulant_eq_restoredCoordinateCumulant_of_boundedTests
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q))
      (Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    [LinearOrder S]
    (r' q' : S → ℕ) [∀ i, Nonempty (Fin (r' i + q' i))]
    (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
    (hS : ∀ i : S, (Finset.univ : Finset (Fin (r' i+q' i))).map
      (referenceUV_bareBlockEmbedding (e i) (t i)) = i.val.1.val)
    (j : ∀ i : S, Fin i.val.2.val ⊕ Fin (q' i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    (C : Matrix (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M)))
      (Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) ℂ) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL h (h+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let A := fun i : S => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex i.val) W) i.val.2.val
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let U := fun i : S => {u : Finset (Fin (2*m)) // Even u.card ∧ u.card = i.val.2.val}
    let a := fun (i : S) (u : U i) => Sum.map (Fin.cast u.property.2.symm) id (j i)
    let T := fun (i : S) (u : U i) (β : Fin u.val.card → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u.val β Q (φ ∘ t i)
    (∀ i u β, Measurable (T i u β)) → (∀ i u β, ∃ K : ℝ, ∀ y, ‖T i u β y‖ ≤ K) →
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (A i).val) =
      gaussianCovarianceJointCumulant C (fun i => ∑ u : U i,
        (((r' i).factorial : ℂ) * ((q' i).factorial : ℂ) *
          ∑ β, ∫ᵛ y, T i u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ ∘ t i) β M h n (a i u)]) •
          referenceUV_externalSubstitution P (monomialBasis m u.val)) := by
  classical
  intro m cell μ X HX W A Q U a T hT hbound
  congr 1
  funext i
  have hi := referenceUV_torusFormalLog_bareBlock_degree_eq_restoredPairings_of_boundedTests
    (e i) (t i) L hL M h n v hv χ φ hφ (j i) (hT i) (hbound i)
  dsimp only at hi
  rw [hS i] at hi
  have hA : (A i).val = ∑ u : U i,
      (((r' i).factorial : ℂ) * ((q' i).factorial : ℂ) *
        ∑ β, ∫ᵛ y, T i u β y ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ ∘ t i) β M h n (a i u)]) •
        monomialBasis m u.val := hi
  rw [hA, map_sum]
  simp only [map_smul]

end TiltedIsing.Impl.RG
