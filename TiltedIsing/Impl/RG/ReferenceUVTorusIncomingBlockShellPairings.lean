-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIncomingBlockAlgebra
public import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegral
import Mathlib.Tactic

/-! # Substituting the shell probes into an actual incoming block -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann
open scoped FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- On the common Fourier carrier, the substituted incoming polynomial
is the sum of the pairings of its signed restored measures with the
substituted position words. -/
theorem referenceUV_torusIncomingBlock_substitution_eq_pairedWords_of_boundedTests
    {r q r' q' f d : ℕ} [Nonempty (Fin (r'+q'))] (hf : Even f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (j : Fin f ⊕ Fin q')
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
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
    let B := fun (β : Fin f → Bool × Bool) (y : (Fin f ⊕ Fin q') → ℝ × ℝ) =>
      (∏ i, φ (t i) (y (.inr i))) •
        ExteriorAlgebra.ιMulti ℂ f (fun i => (Q (β i) (y (.inl i)), P (Q (β i) (y (.inl i)))))
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    referenceUV_externalSubstitution P
      (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val =
      (((r'.factorial : ℂ) * (q'.factorial : ℂ))) •
        ∑ β : Fin f → Bool × Bool, ∑ l : J,
          (∫ᵛ y, b.coord l (B β y) ∂[ContinuousLinearMap.mul ℝ ℂ;
            referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n j]) • b l := by
  classical
  intro m S cell μ X HX W Q T B hT hb
  have hW := referenceUV_torusFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests hf e t L hL M h n
    v hv χ φ hφ j hT hb
  dsimp only at hW
  change (referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f).val = _ at hW
  rw [hW, map_smul, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro β _
  let η := referenceUV_torusRestoredCoefficient (r := r') L hL v (χ ∘ t) β M h n j
  let F := referenceUV_externalSubstitution P
  let A (y : (Fin f ⊕ Fin q') → ℝ × ℝ) :=
    (∏ i, φ (t i) (y (.inr i))) •
      ExteriorAlgebra.ιMulti ℂ f (fun i => Q (β i) (y (.inl i)))
  have hA (u : Finset (Fin (2*m))) : (fun y => (monomialBasis m).coord u (A y)) = T u β := by
    funext y
    simp only [A, map_smul, smul_eq_mul]
    rfl
  have : IsFiniteMeasure η.variation :=
    referenceUV_torusRestoredCoefficient_finiteVariation L hL v hv (χ ∘ t) β M h n j
  have hi (u : Finset (Fin (2*m))) : η.Integrable (fun y => (monomialBasis m).coord u (A y)) := by
    obtain ⟨K, hK⟩ := hb u β
    rw [hA]
    exact Integrable.of_bound (hT u β).aestronglyMeasurable K (Filter.Eventually.of_forall hK)
  have hB (y) : F (A y) = B β y := by
    simp only [A, F, B, map_smul, referenceUV_externalSubstitution, ExteriorAlgebra.map_apply_ιMulti]
    apply congrArg (fun z : Fin f → GeneratorSpace m × GeneratorSpace d =>
      (∏ i, φ (t i) (y (.inr i))) • ExteriorAlgebra.ιMulti ℂ f z)
    funext i
    simp [Function.comp_def]
  have he := referenceUV_basisPairing_map η (monomialBasis m) b F.toLinearMap A hi
  simpa only [hA, AlgHom.toLinearMap_apply, hB] using he

set_option backward.isDefEq.respectTransparency false in
/-- The shell cumulant of a family of occupied blocks is multilinear
in their restored words, in any finite enumeration of the blocks.
The product of incoming factorials is independent of the word choices. -/
theorem referenceUV_torusIncomingBlockCumulant_reindex_eq_sum_pairedWords_of_boundedTests
    {r q d D : ℕ} {I : Type*} [Fintype I] [LinearOrder I]
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (S : I → ReferenceUVIncomingBlock (Fin (r+q)) D)
    (r' q' : I → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
    (hS : ∀ i : I, (Finset.univ : Finset (Fin (r' i+q' i))).map
      (referenceUV_bareBlockEmbedding (e i) (t i)) = (S i).1.val)
    (hf : ∀ i : I, Even (S i).2.val)
    (j : ∀ i : I, Fin (S i).2.val ⊕ Fin (q' i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k (k+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let A := fun i : I => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex (S i)) W) (S i).2.val
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun (i : I) (u : Finset (Fin (2*m))) (β : Fin (S i).2.val → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t i)
    let B := fun (i : I) (β : Fin (S i).2.val → Bool × Bool)
      (y : (Fin (S i).2.val ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (∏ a, φ (t i a) (y (.inr a))) •
        ExteriorAlgebra.ιMulti ℂ (S i).2.val (fun a =>
          (Q (β a) (y (.inl a)), P (Q (β a) (y (.inl a)))))
    let W' := fun i β => ∑ l : J,
      (∫ᵛ y, b.coord l (B i β y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ ∘ t i) β M k n (j i)]) • b l
    let C := -referenceUV_bandCovariance L hL h k M
    (∀ i u β, Measurable (T i u β)) → (∀ i u β, ∃ K : ℝ, ∀ y, ‖T i u β y‖ ≤ K) →
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (A i).val) =
      (∏ i, ((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) •
        ∑ β : ∀ i : I, Fin (S i).2.val → Bool × Bool,
          gaussianCovarianceJointCumulant C (fun i => W' i (β i)) := by
  classical
  intro m cell μ X HX W A Q T B W' C hT hbound
  have hA (i : I) : referenceUV_externalSubstitution P (A i).val =
      (((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) • ∑ β, W' i β := by
    have hi := referenceUV_torusIncomingBlock_substitution_eq_pairedWords_of_boundedTests (hf i)
      (e i) (t i) L hL M k n v hv χ φ hφ (j i) P b (hT i) (hbound i)
    dsimp only at hi
    rw [hS i] at hi
    exact hi
  simp_rw [hA, ← firstSourceCumulantMultilinear_gaussian]
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum]

set_option backward.isDefEq.respectTransparency false in
/-- The shell cumulant of a family of occupied blocks is multilinear
in their restored words. The product of incoming factorials is
independent of the word choices. -/
theorem referenceUV_torusIncomingBlockCumulant_eq_sum_pairedWords_of_boundedTests
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i))
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q))
      (Fintype.card (ReferenceDensityTorusFieldMode L hL M))))
    [LinearOrder S]
    (r' q' : S → ℕ) [∀ i, Nonempty (Fin (r' i+q' i))]
    (e : ∀ i, Fin (r' i) ↪ Fin r) (t : ∀ i, Fin (q' i) ↪ Fin q)
    (hS : ∀ i : S, (Finset.univ : Finset (Fin (r' i+q' i))).map
      (referenceUV_bareBlockEmbedding (e i) (t i)) = i.val.1.val)
    (hf : ∀ i : S, Even i.val.2.val)
    (j : ∀ i : S, Fin i.val.2.val ⊕ Fin (q' i))
    (P : GeneratorSpace (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) →ₗ[ℂ] GeneratorSpace d)
    {J : Type*} [Fintype J] (b : Module.Basis J ℂ
      (GaussianExternalAlgebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) d)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL M v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL M v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_torusPartitionSeries L hL k (k+(n : ℤ)) M LinearMap.id X (fun i => (HX i).2))
    let A := fun i : S => referenceUV_evenExteriorDegree
      (coeff (referenceUV_incomingBlockIndex i.val) W) i.val.2.val
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL M a.1 a.2 x
    let T := fun (i : S) (u : Finset (Fin (2*m))) (β : Fin i.val.2.val → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t i)
    let B := fun (i : S) (β : Fin i.val.2.val → Bool × Bool)
      (y : (Fin i.val.2.val ⊕ Fin (q' i)) → ℝ × ℝ) =>
      (∏ a, φ (t i a) (y (.inr a))) •
        ExteriorAlgebra.ιMulti ℂ i.val.2.val (fun a =>
          (Q (β a) (y (.inl a)), P (Q (β a) (y (.inl a)))))
    let W' := fun i β => ∑ l : J,
      (∫ᵛ y, b.coord l (B i β y) ∂[ContinuousLinearMap.mul ℝ ℂ;
        referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ ∘ t i) β M k n (j i)]) • b l
    let C := -referenceUV_bandCovariance L hL h k M
    (∀ i u β, Measurable (T i u β)) → (∀ i u β, ∃ K : ℝ, ∀ y, ‖T i u β y‖ ≤ K) →
    gaussianCovarianceJointCumulant C (fun i => referenceUV_externalSubstitution P (A i).val) =
      (∏ i, ((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) •
        ∑ β : ∀ i : S, Fin i.val.2.val → Bool × Bool,
          gaussianCovarianceJointCumulant C (fun i => W' i (β i)) := by
  classical
  intro m cell μ X HX W A Q T B W' C hT hbound
  have hA (i : S) : referenceUV_externalSubstitution P (A i).val =
      (((r' i).factorial : ℂ) * ((q' i).factorial : ℂ)) • ∑ β, W' i β := by
    have hi := referenceUV_torusIncomingBlock_substitution_eq_pairedWords_of_boundedTests (hf i)
      (e i) (t i) L hL M k n v hv χ φ hφ (j i) P b (hT i) (hbound i)
    dsimp only at hi
    rw [hS i] at hi
    exact hi
  simp_rw [hA, ← firstSourceCumulantMultilinear_gaussian]
  rw [MultilinearMap.map_smul_univ, MultilinearMap.map_sum]

end TiltedIsing.Impl.RG
