-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellContraction
import TiltedIsing.Impl.RG.ReferenceUVTorusShellPlacementIntegrability
import Mathlib.Tactic

/-! # Finite variation of the connected shell contraction measure -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private def ShellContractionFiniteCentral {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (μ : VectorMeasure (I → ℝ × ℝ) ℂ) : Prop :=
  IsFiniteMeasure μ.variation ∧
    ∀ᵐ x ∂μ.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i

private theorem shellContractionFiniteCentral_zero {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] :
    ShellContractionFiniteCentral (I := I) L 0 := by
  simp [ShellContractionFiniteCentral] <;> infer_instance

private theorem shellContractionFiniteCentral_smul {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (c : ℝ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ)
    (h : ShellContractionFiniteCentral L μ) :
    ShellContractionFiniteCentral L (c • μ) := by
  have : IsFiniteMeasure μ.variation := h.1
  unfold ShellContractionFiniteCentral
  rw [VectorMeasure.variation_smul]
  exact ⟨inferInstance, Measure.ae_smul_measure h.2 _⟩

private theorem shellContractionFiniteCentral_sum {I A : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (s : Finset A) (ν : A → VectorMeasure (I → ℝ × ℝ) ℂ)
    (hν : ∀ a ∈ s, ShellContractionFiniteCentral L (ν a)) :
    ShellContractionFiniteCentral L (∑ a ∈ s, ν a) := by
  have : IsFiniteMeasure (∑ a ∈ s, (ν a).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun a ha => (hν a ha).1.measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s ν), ?_⟩
  simpa only [one_smul] using referenceUV_finsetSum_ae_central L s (fun _ => 1) ν
    (fun a ha => (hν a ha).2)

set_option backward.isDefEq.respectTransparency false in
private theorem shellContractionFiniteCentral_placed
    {b d f q : ℕ} (r' q' f' : Fin b → ℕ) (hr : ∀ i, 0 < r' i + q' i)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (M : ℕ) (h k : ℤ) (n : ℕ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ) :
    let τ := referenceUV_coefficientProduct (fun i =>
      referenceUV_torusRestoredCoefficient (r := r' i) L hL v (χ i) (β i) M k n (j i))
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h k M)
        (fun i => referenceUV_torusPlacedWord L hL M β κ E i (x i)))
    ShellContractionFiniteCentral L ((τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t)) := by
  classical
  intro τ D
  have (i : Fin b) : Nonempty (Fin (r' i+q' i)) := ⟨⟨0, hr i⟩⟩
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL M)
  let basis := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  have H := referenceUV_torusPlacedContractions_finite_central
    ({()} : Finset Unit) (fun _ => 1) (fun _ => b)
    (fun _ => r') (fun _ => q') (fun _ => f') L hL M h k n v hv
    (fun _ => χ) (fun _ => β) (fun _ => j) (fun _ => κ)
    (fun _ => e) (fun _ => t) E read basis
  simpa only [Finset.sum_singleton, one_smul, ShellContractionFiniteCentral] using H

set_option backward.isDefEq.respectTransparency false in
private theorem shellContractionFiniteCentral_block
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    ShellContractionFiniteCentral L
      (referenceUV_torusShellBlockContraction L hL M h s n v S layout χ u α) := by
  classical
  unfold referenceUV_torusShellBlockContraction
  dsimp only
  split
  · apply shellContractionFiniteCentral_smul
    apply shellContractionFiniteCentral_sum
    intro β _
    apply shellContractionFiniteCentral_sum
    intro κ _
    split
    · split
      · exact shellContractionFiniteCentral_placed _ _ _ (fun i => layout.occupied _)
          L hL M h _ n v hv _ β _ κ _ _ _ _
      · exact shellContractionFiniteCentral_zero L
    · exact shellContractionFiniteCentral_zero L
  · exact shellContractionFiniteCentral_zero L

/-- Every occupied family contributes a finite-variation measure, so
bounded tests commute with the outer sum over families. -/
theorem referenceUV_torusShellBlockContraction_finiteVariation
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    IsFiniteMeasure (referenceUV_torusShellBlockContraction L hL M h s n v S layout χ u α).variation :=
  (shellContractionFiniteCentral_block L hL M h s n v hv S layout χ u α).1

/-- The finite contraction of occupied blocks has finite total variation
and its surviving coordinates lie on the central chart. Its entire
measure, including mass on collision diagonals, admits labeled Fourier
uniqueness. -/
theorem referenceUV_torusConnectedShellContraction_finite_central
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (M : ℕ) (h : ℤ) (s n : ℕ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let ν := referenceUV_torusConnectedShellContraction (r := r) L hL M h s n v χ u α
    IsFiniteMeasure ν.variation ∧
      ∀ᵐ x ∂ν.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  dsimp only
  change ShellContractionFiniteCentral L _
  unfold referenceUV_torusConnectedShellContraction
  exact shellContractionFiniteCentral_sum L _ _ (fun S _ =>
    shellContractionFiniteCentral_block L hL M h s n v hv S.val _ χ u α)

end TiltedIsing.Impl.RG
