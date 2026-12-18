-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarFibre
public import TiltedIsing.Impl.RG.CoefficientRgMovingSourceTaylor

/-! # Identifying the planar moving derivative with the signed bulk kernel -/

public section

namespace TiltedIsing.Impl.RG

open Classical Lozenge Grassmann

/-- The absolute source-polydisc estimate controls the single-edge
Taylor row of the same moving kernel, with the original field labels. -/
theorem movingSourceSingleEdgeRow_summable_of_doubleSummable
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (E : TorusFirstTreesPlanarSourceEdge) (r : ℝ) (hr : 0 < r)
    (hs : MovingFirstStepSourceDoubleSummable Q K L M sites q r {E.toFirstSourceEdge})
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S) :
    let site := firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)
    let U := firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S
    Summable (fun i : FirstTreeInputTupleIndex FirstSourceCombinedInput =>
      ‖movingSourceTupleTaylor Q K.weights (Finsupp.single E.toFirstSourceEdge 1) i *
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord U
          (movingFirstSourceUnitTerm L M K q site i)‖) := by
  intro site U
  let e := E.toFirstSourceEdge
  let J : Finset FirstSourceEdge := {e}
  let m : CoefficientRgFirstStepPlanarMultiIndex := Finsupp.single e 1
  let a : J → ℂ := fun _ => (r / 2 : ℝ)
  have ha (j : J) : ‖a j‖ < r := by
    simp only [a, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ r/2 by positivity)]
    linarith
  have hm : m ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hmval : mvMonomialValue (movingSourceExtend J a) m = (r/2 : ℝ) := by
    simp [m, mvMonomialValue, movingSourceExtend, J, a, Finsupp.prod_single_index]
  let ix (i : FirstTreeInputTupleIndex FirstSourceCombinedInput) := (i,m)
  have hix : Function.Injective ix := fun _ _ h => congrArg Prod.fst h
  have hsum : Summable (fun i => ‖movingSourceDoubleTerm Q K L M sites q J a S (i,m)‖) :=
    (hs a ha S hS).norm.comp_injective hix
  let t := r/2
  have ht : 0 < t := by dsimp [t]; positivity
  have he i : ‖movingSourceDoubleTerm Q K L M sites q J a S (i,m)‖ =
      t * ‖movingSourceTupleTaylor Q K.weights m i *
        (monomialBasis (firstTreeSupportWindowSize sites S)).coord U
          (movingFirstSourceUnitTerm L M K q site i)‖ := by
    simp only [movingSourceDoubleTerm, hm, ite_false, hmval, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.le, site, U, t]
    ring
  exact (hsum.mul_left t⁻¹).congr fun i => by
    rw [he, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]

/-- The full marked planar sum is the actual degree-one coefficient
of the moving signed bulk kernel at a physical support. The support
sign converts the ordered exterior coefficient to the kernel's indexing
(Theorem 5.13 [`thm:bulk-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem movingFirstStepBulkKernel_singleEdge_eq_planarMarkedSum_of_doubleSummable
    [LinearOrder FieldOccurrence]
    {Ξ : Type} [TopologicalSpace Ξ] {A : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ A.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ A.parameterRange} (Q : RGCoefficientSplitCertificate A β hβ ξ hξ)
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (q : ι)
    (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (sites : ℕ ≃ (ℤ × ℤ))
    (E : TorusFirstTreesPlanarSourceEdge) (r : ℝ) (hr : 0 < r)
    (hs : MovingFirstStepSourceDoubleSummable Q K L M sites q r {E.toFirstSourceEdge})
    (S : Finset FieldOccurrence) (hS : FirstTreePhysicalSupport S) :
    let site := firstTreeWindowSite sites (firstTreeSupportWindowSize sites S)
    let U := firstTreeWindowLabels sites (firstTreeSupportWindowSize sites S) S
    movingFirstStepBulkKernel Q K L M sites q S (Finsupp.single E.toFirstSourceEdge 1) =
      initialEndpoint_supportSign sites S *
        ∑' i, torusFirstTreesMovingMarkedPlanarTerm A β ξ K q L M 1 E site U i := by
  intro site U
  have h := movingSourceSingleEdgeRow_summable_of_doubleSummable Q K q L M sites E r hr hs S hS
  rw [movingFirstStepBulkKernel, ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero), ite_eq_left hS,
    movingPlanarTupleTaylor_singleEdge_tsum_of_summable Q K q L M E site U h]

end TiltedIsing.Impl.RG
