-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopShellPlacement
import TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionFinite
import all TiltedIsing.Impl.RG.ReferenceUVTorusShellContractionSupport
import Mathlib.Tactic

/-! # Finite variation and central support of the transported contraction -/

public section

open MeasureTheory
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private def TopContractionFiniteCentral {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (μ : VectorMeasure (I → ℝ × ℝ) ℂ) : Prop :=
  IsFiniteMeasure μ.variation ∧
    ∀ᵐ x ∂μ.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i

private theorem topContractionFiniteCentral_zero {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] :
    TopContractionFiniteCentral (I := I) L 0 := by
  simp [TopContractionFiniteCentral] <;> infer_instance

private theorem topContractionFiniteCentral_smul {I : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (c : ℝ) (μ : VectorMeasure (I → ℝ × ℝ) ℂ)
    (h : TopContractionFiniteCentral L μ) :
    TopContractionFiniteCentral L (c • μ) := by
  have : IsFiniteMeasure μ.variation := h.1
  unfold TopContractionFiniteCentral
  rw [VectorMeasure.variation_smul]
  exact ⟨inferInstance, Measure.ae_smul_measure h.2 _⟩

private theorem topContractionFiniteCentral_sum {I A : Type*} [Fintype I]
    (L : ℝ) [Fact (0 < L)] (s : Finset A) (ν : A → VectorMeasure (I → ℝ × ℝ) ℂ)
    (hν : ∀ a ∈ s, TopContractionFiniteCentral L (ν a)) :
    TopContractionFiniteCentral L (∑ a ∈ s, ν a) := by
  have : IsFiniteMeasure (∑ a ∈ s, (ν a).variation) := by
    constructor
    rw [Measure.finsetSum_apply]
    exact ENNReal.sum_lt_top.mpr fun a ha => (hν a ha).1.measure_univ_lt_top
  refine ⟨isFiniteMeasure_of_le _ (VectorMeasure.variation_finsetSum_le s ν), ?_⟩
  simpa only [one_smul] using referenceUV_finsetSum_ae_central L s (fun _ => 1) ν
    (fun a ha => (hν a ha).2)

private theorem topContractionFiniteCentral_placed
    {b d f q : ℕ} (r' q' f' : Fin b → ℕ) (hr : ∀ i, 0 < r' i + q' i)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : ∀ i, Fin (q' i) → Bool) (β : ∀ i, Fin (f' i) → Bool × Bool)
    (j : ∀ i, Fin (f' i) ⊕ Fin (q' i))
    (κ : ∀ i, Fin (f' i) → Option (Fin f))
    (e : Fin f ≃ Σ i, ↥(referenceUV_placedSlots κ i))
    (t : Fin q ≃ Σ i, Fin (q' i))
    (E : Fin f → GeneratorSpace d) (read : Algebra d →ₗ[ℂ] ℂ) :
    let τ := referenceUV_coefficientProduct (fun i =>
      nativeUVC3TopFullCoefficient (r := r' i) L hL v top k M (χ i) (β i) (j i))
    let D := fun (x : ∀ i, (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      read (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h k ambient)
        (fun i => referenceUV_torusPlacedWord L hL ambient β κ E i (x i)))
    TopContractionFiniteCentral L ((τ.withDensity D (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t)) := by
  classical
  intro τ D
  have (i : Fin b) : Nonempty (Fin (r' i+q' i)) := ⟨⟨0, hr i⟩⟩
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  let basis := Module.Basis.ExteriorAlgebra
    (((Pi.basisFun ℂ (Fin (2*m))).prod (Pi.basisFun ℂ (Fin (2*d)))).reindex finSumFinEquiv)
  let η i := nativeUVC3TopFullCoefficient (r := r' i) L hL v top k M (χ i) (β i) (j i)
  have hfin (i) : IsFiniteMeasure (η i).variation :=
    topFullCoefficient_finiteVariation L hL v hv top k M (χ i) (β i) (j i)
  have hcentral (i) : ∀ᵐ y ∂(η i).variation, ∀ l,
      referenceUV_squareCellLift L (referenceUV_toSquareTorus L (y l)) = y l :=
    nativeUVC3TopFullCoefficient_ae_central L hL v hv (χ i) (β i) top k M (j i)
  have hcell (i) : ∀ᵐ y ∂(η i).variation, ∀ l, y l ∈ Metric.closedBall 0 (L/2) :=
    (hcentral i).mono fun y hy l => hy l ▸ referenceUV_squareCellLift_mem_closedBall L _
  let Z := referenceUV_torusRetainedSlots (referenceUV_placedSlots κ) e t
  have hD : τ.Integrable D :=
    (uvShellPlacement_integrable_of_cell L hL ambient q' f'
      (-nativeUVC3BandCovariance L hL h k ambient) η hfin hcell β κ E basis read
      (fun _ _ => 1) (fun _ => measurable_const) (fun _ _ => by simp)).2
  have (i : Fin b) : IsFiniteMeasure (η i).variation := hfin i
  have hmeas : Measurable Z := referenceUV_torusRetainedSlots_measurable _ e t
  have := referenceUV_withComplexDensity_finiteVariation τ D hD
  refine ⟨isFiniteMeasure_of_le _ VectorMeasure.variation_map_le, ?_⟩
  have hτ := referenceUV_coefficientProduct_ae_forall η
    (fun i (x : (Fin (f' i) ⊕ Fin (q' i)) → ℝ × ℝ) =>
      ∀ l, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x l)) = x l)
    (fun _ => central_measurable L) hcentral
  exact ae_weighted_map τ D hD Z hmeas _ (central_measurable L) (by
    filter_upwards [hτ] with x hx
    intro i
    rcases i with i | i
    · exact hx (e i).1 (.inl (e i).2.val)
    · exact hx (t i).1 (.inr (t i).2))

private theorem topContractionFiniteCentral_block
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    TopContractionFiniteCentral L
      (nativeUVC3TopShellBlockContraction L hL top M ambient h k v S layout χ u α) := by
  classical
  unfold nativeUVC3TopShellBlockContraction
  dsimp only
  split
  · apply topContractionFiniteCentral_smul
    apply topContractionFiniteCentral_sum
    intro β _
    apply topContractionFiniteCentral_sum
    intro κ _
    split
    · split
      · exact topContractionFiniteCentral_placed _ _ _ (fun i => layout.occupied _)
          L hL top M ambient h k v hv _ β _ κ _ _ _ _
      · exact topContractionFiniteCentral_zero L
    · exact topContractionFiniteCentral_zero L
  · exact topContractionFiniteCentral_zero L

/-- Every occupied family contributes a finite-variation measure, so
bounded tests commute with the outer sum over families. -/
theorem nativeUVC3TopShellBlockContraction_finiteVariation
    {r q B d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (S : Finset (ReferenceUVIncomingBlock (Fin (r+q)) B))
    (layout : ReferenceUVIncomingBlockEnumeration S)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    IsFiniteMeasure (nativeUVC3TopShellBlockContraction L hL top M ambient h k v S layout χ u α).variation :=
  (topContractionFiniteCentral_block L hL top M ambient h k v hv S layout χ u α).1

/-- The finite contraction of occupied blocks has finite total variation
and its surviving coordinates lie on the central chart. Its entire
measure, including mass on collision diagonals, admits labeled Fourier
uniqueness. -/
theorem nativeUVC3TopConnectedShellContraction_finite_central
    {r q d : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (top : NativeUVC3TopDilation) (M ambient : ℕ) (h k : ℤ) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (u : Finset (Fin (2*d))) (α : Fin u.card → Bool × Bool) :
    let ν := nativeUVC3TopConnectedShellContraction (r := r) L hL top M ambient h k v χ u α
    IsFiniteMeasure ν.variation ∧
      ∀ᵐ x ∂ν.variation, ∀ i, referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x i)) = x i := by
  dsimp only
  change TopContractionFiniteCentral L _
  unfold nativeUVC3TopConnectedShellContraction
  exact topContractionFiniteCentral_sum L _ _ (fun S _ =>
    topContractionFiniteCentral_block L hL top M ambient h k v hv S.val _ χ u α)

end TiltedIsing.Impl.Reference
