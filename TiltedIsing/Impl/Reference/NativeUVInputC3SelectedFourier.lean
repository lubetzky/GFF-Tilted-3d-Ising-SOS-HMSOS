-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3FourierBand
public import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedLogAssembly
import Mathlib.Tactic

/-! # Reading the actual Appendix C.3 band on finite Fourier probes -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Position covariance indexed by all bare slots, before choosing the
retained set. Each contracted entry reads its own chirality and site. -/
@[expose] noncomputable def nativeUVC3BareAllOccurrenceCovariance {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ)
    (χ : Fin q → Bool) (x : ReferenceUVBarePositions r q) :
    Matrix (ReferenceUVBareSlot r q) (ReferenceUVBareSlot r q) ℂ :=
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  nativeUVC3OccurrenceCovariance L hL h M c c p p

/-- The selected C.3 logarithmic integrand with arbitrary surviving
Fourier probes, before integrating or pinning the bare positions. -/
noncomputable def nativeUVC3BareSelectedLogDensity
    {r q d : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) : ℂ :=
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  (monomialBasis d).coord u (gaussianCovarianceJointCumulant
    (nativeUVC3OccurrenceCovariance L hL h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x))
    (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))

/-- The actual selected log reads the corresponding term of the
complete bare cumulant with its exact Wick sign and covariance. -/
theorem nativeUVC3BareSelectedLog_eq_roleCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x =
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (nativeUVC3BareAllOccurrenceCovariance L hL M h χ x)
          ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
            (firstTreeRoleVectors (referenceUV_bareRole s.val) id id (E x)))) := by
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  let C := nativeUVC3BareAllOccurrenceCovariance L hL M h χ x
  let K := nativeUVC3OccurrenceCovariance L hL h M A.blackChirality
    A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  let role := referenceUV_bareRole s.val
  let hs := (Finset.mem_filter.mp s.property).2.1
  let e := firstTreeBalancedRoleEnum role hs
  let p := firstTreeRoleCount role .fastBlack
  let t := firstTreeRoleCount role .external
  let b : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.castAdd p i))
  let w : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.natAdd p i))
  let z : Fin t → GeneratorSpace d := fun i => E x (e (Fin.natAdd (p+p) i))
  change nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x =
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
        (firstTreeRoleVectors role id id (E x))))
  rw [firstTreeBalancedChoice_cumulant C _ role hs id id (E x)]
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant K
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id z))) =
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (A.occurrences.insertion (gaussianPhysicalSourceVectors b w z)))
  rw [A.occurrences.physical_tree_expansion id id z K A.evenWords,
    A.occurrences.physical_tree_expansion b w z C A.evenWords]
  simp only [Matrix.submatrix_id_id]
  rfl

/-- The complete bare cumulant coefficient on the actual torus position
covariance is assembled from the retained logarithmic integrands.
In each term the retained sources and fermions use the original sites. -/
theorem nativeUVC3BareCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (nativeUVC3BareAllOccurrenceCovariance L hL M h χ x)
        (a.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
          (fun i => (0,E x i))))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x := by
  dsimp only
  rw [referenceUV_bareCumulant_coord_eq_retainedSelections, ← Finset.sum_attach]
  change (∑ s ∈ (referenceUV_bareSelections r q u.card).attach, _) = _
  have he : (referenceUV_bareSelections r q u.card).attach =
      (Finset.univ : Finset {s // s ∈ referenceUV_bareSelections r q u.card}) := by
    ext
    simp
  rw [he]
  exact Finset.sum_congr rfl fun s _ =>
    (nativeUVC3BareSelectedLog_eq_roleCumulant L hL v χ M h u E s j x).symm

/-- The same pointwise sum of spatial selected logs is read by a single
Fourier cumulant on the ambient carrier. The surviving vectors can
include shell phases and independent external test probes. -/
theorem nativeUVC3BareFourierCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
      (x (referenceUV_bareSite (slot i)))
    let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bareChirality χ (slot i))
      (-x (referenceUV_bareSite (slot i)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E x i))
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-nativeUVC3BandCovariance L hL h M M)
        (a.insertion (G ∘ F))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3BareSelectedLogDensity L hL v χ M h u E s j x := by
  dsimp only
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  let B := fun i => referenceUV_positionProbe L hL M (c i) (p i)
  let W := fun i => referenceUV_positionProbe L hL M (c i) (-p i)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id + (fun i => (0,E x i))
  let C := -nativeUVC3BandCovariance L hL h M M
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) = _
  have hcomp : a.insertion (G ∘ F) = fun i => ExteriorAlgebra.map G (a.insertion F i) :=
    funext fun i => (a.insertion_map_linear G F i).symm
  rw [hcomp, referenceUV_covarianceCumulant_linear C B W]
  have hC : (Matrix.of (fun i k => ∑ s, ∑ t, B i s * C s t * W k t)) =
      nativeUVC3BareAllOccurrenceCovariance L hL M h χ x :=
    (nativeUVC3OccurrenceCovariance_eq_pullback L hL M h c c p p).symm
  rw [hC]
  exact nativeUVC3BareCumulant_coord_eq_selectedLogs L hL v χ M h u E j x

end TiltedIsing.Impl.Reference
