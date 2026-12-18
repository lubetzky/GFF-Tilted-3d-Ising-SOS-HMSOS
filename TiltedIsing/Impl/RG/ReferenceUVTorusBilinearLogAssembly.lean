-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusBilinearCoefficients
public import TiltedIsing.Impl.RG.ReferenceUVTorusBarePointwiseChoices
public import TiltedIsing.Impl.RG.FirstTreesActualChoices
public import TiltedIsing.Impl.RG.FirstTreesBalancedChoices
import TiltedIsing.Impl.RG.ReferenceUVTorusSelectedLogAssembly
import Mathlib.Tactic

/-! # Signed Fourier cumulant of a two-chirality insertion

The two slots of each bilinear enter the position covariance independently.
The ordered exterior-coordinate functional is evaluated on the same
selected terms as the spatial expansion.
-/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Position covariance indexed by all bare slots, before choosing the
retained set. Each contracted entry reads its own chirality and site. -/
@[expose] noncomputable def referenceUV_bilinearAllOccurrenceCovariance {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (χ : ReferenceUVBilinearChiralities q) (x : ReferenceUVBarePositions r q) :
    Matrix (ReferenceUVBareSlot r q) (ReferenceUVBareSlot r q) ℂ :=
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bilinearChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  referenceUV_torusOccurrenceCovariance L hL M h n c c p p

/-- Assign the original slot probes to the retained slots of the
actual selected logarithmic integrand. -/
@[expose] noncomputable def referenceUV_bilinearSelectedCoefficient_withProbes
    {r q d : ℕ} (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (u : Finset (Fin (2*d))) (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q) :
    ReferenceUVSelectedCoefficient (ReferenceUVBarePositions r q)
      (ℝ × ℝ) (Fin u.card ⊕ Fin q) (Fin (r+q)) :=
  let hs := (Finset.mem_filter.mp s.property).2
  let e := firstTreeBalancedRoleEnum (referenceUV_bareRole s.val) hs.1
  let k := firstTreeRoleCount (referenceUV_bareRole s.val) .fastBlack
  { referenceUV_bilinearSelectedCoefficient L v χ s j with
    probeSize := d
    retainedProbes := fun x i => E x (e (Fin.natAdd (k+k) i))
    monomial := u }

set_option backward.isDefEq.respectTransparency false in
/-- The actual selected log reads the corresponding term of the
complete bilinear cumulant with its exact Wick sign and covariance. -/
theorem referenceUV_bilinearSelectedLog_eq_roleCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    (referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j).logDensity L hL M h n x =
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (referenceUV_bilinearAllOccurrenceCovariance L hL M h n χ x)
          ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
            (firstTreeRoleVectors (referenceUV_bareRole s.val) id id (E x)))) := by
  let A := referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j
  let C := referenceUV_bilinearAllOccurrenceCovariance L hL M h n χ x
  let K := referenceUV_torusOccurrenceCovariance L hL M h n A.blackChirality
    A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  let role := referenceUV_bareRole s.val
  let hs := (Finset.mem_filter.mp s.property).2.1
  let e := firstTreeBalancedRoleEnum role hs
  let p := firstTreeRoleCount role .fastBlack
  let t := firstTreeRoleCount role .external
  let b : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.castAdd p i))
  let w : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.natAdd p i))
  let z : Fin t → GeneratorSpace d := fun i => E x (e (Fin.natAdd (p+p) i))
  have hK : C.submatrix b w = K := rfl
  change A.logDensity L hL M h n x =
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
        (firstTreeRoleVectors role id id (E x))))
  rw [firstTreeBalancedChoice_cumulant C _ role hs id id (E x)]
  unfold ReferenceUVSelectedCoefficient.logDensity
  dsimp only
  rw [referenceUV_gaussianPartitionSeries_log_coeff]
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant K
      (A.occurrences.insertion (gaussianPhysicalSourceVectors id id z))) =
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant C
      (A.occurrences.insertion (gaussianPhysicalSourceVectors b w z)))
  rw [A.occurrences.physical_tree_expansion id id z K A.evenWords,
    A.occurrences.physical_tree_expansion b w z C A.evenWords]
  simp only [Matrix.submatrix_id_id, hK]

/-- The complete bilinear cumulant coefficient on the actual torus position
covariance is assembled from the retained logarithmic integrands.
In each term the retained sources and fermions use the original sites. -/
theorem referenceUV_bilinearCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (referenceUV_bilinearAllOccurrenceCovariance L hL M h n χ x)
        (a.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
          (fun i => (0,E x i))))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        (referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j).logDensity L hL M h n x := by
  dsimp only
  rw [referenceUV_bareCumulant_coord_eq_retainedSelections, ← Finset.sum_attach]
  change (∑ s ∈ (referenceUV_bareSelections r q u.card).attach, _) = _
  have he : (referenceUV_bareSelections r q u.card).attach =
      (Finset.univ : Finset {s // s ∈ referenceUV_bareSelections r q u.card}) := by
    ext
    simp
  rw [he]
  exact Finset.sum_congr rfl fun s _ =>
    (referenceUV_bilinearSelectedLog_eq_roleCumulant L hL v χ M h n u E s j x).symm

set_option backward.isDefEq.respectTransparency false in
/-- The same pointwise sum of spatial selected logs is read by a single
Fourier cumulant on the ambient carrier. The surviving vectors can
include shell phases and independent external test probes. -/
theorem referenceUV_bilinearFourierCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : ReferenceUVBilinearChiralities q)
    (M : ℕ) (h : ℤ) (n : ℕ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    let B := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
      (x (referenceUV_bareSite (slot i)))
    let W := fun i => referenceUV_positionProbe L hL M (referenceUV_bilinearChirality χ (slot i))
      (-x (referenceUV_bareSite (slot i)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E x i))
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
        (a.insertion (G ∘ F))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        (referenceUV_bilinearSelectedCoefficient_withProbes L v χ u E s j).logDensity L hL M h n x := by
  dsimp only
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bilinearChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  let B := fun i => referenceUV_positionProbe L hL M (c i) (p i)
  let W := fun i => referenceUV_positionProbe L hL M (c i) (-p i)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id + (fun i => (0,E x i))
  let C := -referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) = _
  have hcomp : a.insertion (G ∘ F) = fun i => ExteriorAlgebra.map G (a.insertion F i) :=
    funext fun i => (a.insertion_map_linear G F i).symm
  rw [hcomp, referenceUV_covarianceCumulant_linear C B W]
  have hC : (Matrix.of (fun i k => ∑ s, ∑ t, B i s * C s t * W k t)) =
      referenceUV_bilinearAllOccurrenceCovariance L hL M h n χ x :=
    (referenceUV_torusOccurrenceCovariance_eq_pullback L hL M h n c c p p).symm
  rw [hC]
  exact referenceUV_bilinearCumulant_coord_eq_selectedLogs L hL v χ M h n u E j x

end TiltedIsing.Impl.RG
