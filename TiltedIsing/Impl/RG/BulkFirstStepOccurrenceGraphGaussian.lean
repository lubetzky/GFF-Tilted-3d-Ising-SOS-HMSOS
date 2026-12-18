-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.BulkFirstStepCanonicalMatching
import Mathlib.Tactic

/-! # The original occurrence Gaussian in physical graph coordinates

See the proof of Theorem 5.13 [`thm:bulk-first-step`]. Repeated physical vertices from different input
occurrences are allowed. The finite graph is enlarged to contain their
coordinates; no inverse of a physical covariance minor is assumed.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

variable {I : Type*} [Fintype I] [LinearOrder I] {n t : I → ℕ}

private theorem colourMap_ext {N : ℕ} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f g : GeneratorSpace N →ₗ[ℂ] M)
    (hb : ∀ i, f (blackVector i) = g (blackVector i))
    (hw : ∀ i, f (whiteVector i) = g (whiteVector i)) : f = g := by
  apply (Pi.basisFun ℂ (Fin (2*N))).ext
  intro j
  by_cases h : j.val < N
  · have he : (Pi.basisFun ℂ (Fin (2*N))) j = blackVector ⟨j.val,h⟩ := by
      rw [Pi.basisFun_apply]
      rfl
    rw [he]
    exact hb _
  · have he : (Pi.basisFun ℂ (Fin (2*N))) j = whiteVector ⟨j.val-N,by omega⟩ := by
      rw [Pi.basisFun_apply]
      change Pi.single j 1 = Pi.single ⟨N+(j.val-N),by omega⟩ 1
      congr 1
      apply Fin.ext
      dsimp
      omega
    rw [he]
    exact hw _

/-- Exact Gaussian functional on the common original occurrences, after
physical graph evaluation. Both covariance and insertion use the same
original endpoints, including repeated ones. -/
theorem firstBulkOccurrenceGraphGaussian
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    {m : ℕ} (b u : Fin m ↪ HexCoord) (w : LiquidHoneycombWeights)
    (bi wi : Fin (Fintype.card (Σ i, Fin (n i))) → Fin m)
    (hb : ∀ j, b (bi j) = (S (firstTreePatchEnum n j).1).black (firstTreePatchEnum n j).2)
    (hw : ∀ j, u (wi j) = (S (firstTreePatchEnum n j).1).white (firstTreePatchEnum n j).2)
    (X : Algebra (Fintype.card (Σ i, Fin (n i)))) :
    gaussianCovarianceFunctional (planePatternFreeKernel w b u)⁻¹
      (ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u)) X) =
      gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S w) X := by
  let Q : Fin (Fintype.card (Σ i, Fin (n i))) → Fin (m+m) → ℂ :=
    fun j k => if windowIndex m (bi j) = k then 1 else 0
  have hm : firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u) =
      firstTreeColumnGeneratorMap (fun i => windowIndex m (wi i)) Q := by
    apply colourMap_ext
    · intro i
      rw [firstBulkOccurrencePhysicalMap_black,firstTreeColumnGeneratorMap_black,← hw i,
        firstBulkGraphField_white]
    · intro i
      rw [firstBulkOccurrencePhysicalMap_white,firstTreeColumnGeneratorMap_white,← hb i,
        firstBulkGraphField_black]
      simp [Q]
  have hc : (Matrix.of (fun i j => ∑ k, Q j k *
      (planePatternFreeKernel w b u)⁻¹ (windowIndex m (wi i)) k)) =
      firstBulkPatchFreeCovariance S w := by
    ext i j
    simp only [Q,Matrix.of_apply,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
    rw [planePatternFreeKernel_covariance,firstBulkPatchFreeCovariance_physical,hw,hb]
  rw [hm]
  have h := LinearMap.congr_fun (firstTreeColumnFunctional_naturality
    (planePatternFreeKernel w b u)⁻¹ (fun i => windowIndex m (wi i)) Q) X
  simpa only [LinearMap.comp_apply,AlgHom.toLinearMap_apply,hc] using h

set_option backward.isDefEq.respectTransparency false in
/-- Physical graph evaluation is compatible with the actual analytic
Gaussian exponential, not just its polynomial tests. -/
theorem firstBulkOccurrenceGraphGaussian_exponential
    (S : ∀ i, SelectedPatchSupport (n i) (t i))
    {m : ℕ} (b u : Fin m ↪ HexCoord) (w : LiquidHoneycombWeights)
    (bi wi : Fin (Fintype.card (Σ i, Fin (n i))) → Fin m)
    (hb : ∀ j, b (bi j) = (S (firstTreePatchEnum n j).1).black (firstTreePatchEnum n j).2)
    (hw : ∀ j, u (wi j) = (S (firstTreePatchEnum n j).1).white (firstTreePatchEnum n j).2)
    (X : Algebra (Fintype.card (Σ i, Fin (n i)))) :
    gaussianCovarianceFunctional (planePatternFreeKernel w b u)⁻¹
      (NormedSpace.exp (ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u)) X)) =
      gaussianCovarianceFunctional (firstBulkPatchFreeCovariance S w) (NormedSpace.exp X) := by
  have hm := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ)
    (ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u)))
    (ExteriorAlgebra.map (firstBulkOccurrencePhysicalMap S (firstBulkGraphField b u))).toLinearMap.continuous_of_finiteDimensional X (by
      simpa only [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] using
        (edist_lt_top X (0 : Algebra (Fintype.card (Σ i, Fin (n i))))))
  rw [← hm]
  exact firstBulkOccurrenceGraphGaussian S b u w bi wi hb hw _

end TiltedIsing.Impl.RG
