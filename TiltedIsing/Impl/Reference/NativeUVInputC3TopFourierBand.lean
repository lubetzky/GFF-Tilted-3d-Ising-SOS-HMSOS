-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3CompactStatement
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopBubble
import TiltedIsing.Impl.Reference.NativeUVInputC3SelectedFourier
import Mathlib.Tactic

/-! # Fourier probes for the transported Appendix C.3 band -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- A same-chirality Gaussian contraction of two position probes is
exactly the spatial band, with the displacement of the two lifts. -/
theorem nativeUVC3TopPositionProbe_contract (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceUV_positionProbe L hL (M+1) ω x i *
      nativeUVC3TopBandCovariance L hL t h M i j *
        referenceUV_positionProbe L hL (M+1) ω (-y) j) =
      nativeUVC3TopSpatialBand L hL t h M ω (x-y) := by
  classical
  let K := nativeUVC3TopBandCovariance L hL t h M
  let b := referenceUV_positionProbe L hL (M+1) ω x
  let w := referenceUV_positionProbe L hL (M+1) ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, nativeUVC3TopBandCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp_rw [show referenceUV_positionProbe L hL (M+1) ω x = b from rfl,
    show referenceUV_positionProbe L hL (M+1) ω (-y) = w from rfl]
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceDensityTorusFieldModeEquiv L hL (M+1))
    (fun i => b i * K i i * w i), Fintype.sum_prod_type]
  have hp (k : ReferenceDensityRetainedMode L hL (M+1)) :
    referenceDensityTorusRawFourierPhase L k.1 x +
        referenceDensityTorusRawFourierPhase L k.1 (-y) =
      referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hentry (χ : Bool) (k : ReferenceDensityRetainedMode L hL (M+1)) :
      let i := referenceDensityTorusFieldModeEquiv L hL (M+1) (χ, k)
      b i * K i i * w i =
        if χ = ω then ((L : ℂ)^4)⁻¹ *
          (Complex.exp (referenceDensityTorusRawFourierPhase L k.1 (x-y)) * K i i)
        else 0 := by
    dsimp [b,w,referenceUV_positionProbe,referenceDensityTorusDecode]
    simp only [Equiv.symm_apply_apply]
    split_ifs with hc
    · rw [← hp, Complex.exp_add, show ((L : ℂ)^4)⁻¹ = (((L : ℂ)^2)⁻¹)^2 by
        field_simp [Complex.ofReal_ne_zero.mpr hL.ne']]
      ring
    · simp
  have hvol (z d : ℂ) :
      ((L : ℂ)^4)⁻¹ * (z * ((L : ℂ)^2 * d)) = ((L : ℂ)^2)⁻¹ * (d*z) := by
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne'] <;> ring
  simp_rw [hentry, Fintype.sum_bool]
  cases ω <;>
    simp [K, nativeUVC3TopBandCovariance, referenceDensityTorusDecode, hvol,
      nativeUVC3TopSpatialBand, Finset.mul_sum]

/-- Pulling the common-carrier Fourier covariance back along independent
black and white position probes gives the signed spatial covariance. -/
theorem nativeUVC3TopOccurrenceCovariance_eq_pullback
    (L : ℝ) (hL : 0 < L) (t : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    nativeUVC3TopOccurrenceCovariance L hL t h M χ χ' x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL (M+1) (χ i) (x i) a *
          (-nativeUVC3TopBandCovariance L hL t h M) a b *
          referenceUV_positionProbe L hL (M+1) (χ' j) (-y j) b) := by
  classical
  ext i j
  simp only [nativeUVC3TopOccurrenceCovariance, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq]
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (nativeUVC3TopPositionProbe_contract L hL t M h (χ i) (x i) (y j))).symm
  · symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      by_cases ha : (referenceDensityTorusDecode L hL (M+1) a).1 = χ i
      · have hb : (referenceDensityTorusDecode L hL (M+1) a).1 ≠ χ' j := ha ▸ heq
        simp [referenceUV_positionProbe, hb]
      · simp [referenceUV_positionProbe, ha]
    · simp [nativeUVC3TopBandCovariance, Matrix.diagonal_apply_ne _ hab]

/-- Position covariance indexed by all bare slots, before choosing the
retained set. Each contracted entry reads its own chirality and site. -/
@[expose] noncomputable def nativeUVC3TopBareAllOccurrenceCovariance {r q : ℕ}
    (L : ℝ) (hL : 0 < L) (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ)
    (χ : Fin q → Bool) (x : ReferenceUVBarePositions r q) :
    Matrix (ReferenceUVBareSlot r q) (ReferenceUVBareSlot r q) ℂ :=
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  nativeUVC3TopOccurrenceCovariance L hL top h M c c p p

/-- The selected C.3 logarithmic integrand with arbitrary surviving
Fourier probes, before integrating or pinning the bare positions. -/
noncomputable def nativeUVC3TopBareSelectedLogDensity
    {r q d : ℕ} (L : ℝ) (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) : ℂ :=
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  (monomialBasis d).coord u (gaussianCovarianceJointCumulant
    (nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality A.whiteChirality
      (A.blackPosition x) (A.whitePosition x))
    (A.occurrences.insertion (gaussianPhysicalSourceVectors id id (A.retainedProbes x))))

/-- The actual selected log reads the corresponding term of the
complete bare cumulant with its exact Wick sign and covariance. -/
theorem nativeUVC3TopBareSelectedLog_eq_roleCumulant
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (s : {s // s ∈ referenceUV_bareSelections r q u.card}) (j : Fin u.card ⊕ Fin q)
    (x : ReferenceUVBarePositions r q) :
    nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x =
      (monomialBasis d).coord u
        (gaussianCovarianceJointCumulant (nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x)
          ((jetKernelOneStepInputFamily (referenceUV_bareDegree r q)).insertion
            (firstTreeRoleVectors (referenceUV_bareRole s.val) id id (E x)))) := by
  let A := referenceUV_bareSelectedCoefficient_withProbes L v χ u E s j
  let C := nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x
  let K := nativeUVC3TopOccurrenceCovariance L hL top h M A.blackChirality
    A.whiteChirality (A.blackPosition x) (A.whitePosition x)
  let role := referenceUV_bareRole s.val
  let hs := (Finset.mem_filter.mp s.property).2.1
  let e := firstTreeBalancedRoleEnum role hs
  let p := firstTreeRoleCount role .fastBlack
  let t := firstTreeRoleCount role .external
  let b : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.castAdd p i))
  let w : Fin p → ReferenceUVBareSlot r q := fun i => e (Fin.castAdd t (Fin.natAdd p i))
  let z : Fin t → GeneratorSpace d := fun i => E x (e (Fin.natAdd (p+p) i))
  change nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x =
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
theorem nativeUVC3TopBareCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    (monomialBasis d).coord u (gaussianCovarianceJointCumulant
      (nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x)
        (a.insertion (firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
          (fun i => (0,E x i))))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x := by
  dsimp only
  rw [referenceUV_bareCumulant_coord_eq_retainedSelections, ← Finset.sum_attach]
  change (∑ s ∈ (referenceUV_bareSelections r q u.card).attach, _) = _
  have he : (referenceUV_bareSelections r q u.card).attach =
      (Finset.univ : Finset {s // s ∈ referenceUV_bareSelections r q u.card}) := by
    ext
    simp
  rw [he]
  exact Finset.sum_congr rfl fun s _ =>
    (nativeUVC3TopBareSelectedLog_eq_roleCumulant L hL v χ top M h u E s j x).symm

/-- The same pointwise sum of spatial selected logs is read by a single
Fourier cumulant on the ambient carrier. The surviving vectors can
include shell phases and independent external test probes. -/
theorem nativeUVC3TopBareFourierCumulant_coord_eq_selectedLogs
    {r q d : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (top : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (u : Finset (Fin (2*d)))
    (E : ReferenceUVBarePositions r q → ReferenceUVBareSlot r q → GeneratorSpace d)
    (j : Fin u.card ⊕ Fin q) (x : ReferenceUVBarePositions r q) :
    let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
    let B := fun i => referenceUV_positionProbe L hL (M+1) (referenceUV_bareChirality χ (slot i))
      (x (referenceUV_bareSite (slot i)))
    let W := fun i => referenceUV_positionProbe L hL (M+1) (referenceUV_bareChirality χ (slot i))
      (-x (referenceUV_bareSite (slot i)))
    let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
    let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
    let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id +
      (fun i => (0,E x i))
    (monomialBasis d).coord u
      (gaussianCovarianceJointCumulant (-nativeUVC3TopBandCovariance L hL top h M)
        (a.insertion (G ∘ F))) =
      ∑ s : {s // s ∈ referenceUV_bareSelections r q u.card},
        nativeUVC3TopBareSelectedLogDensity L hL v χ top M h u E s j x := by
  dsimp only
  let slot := (jetKernelOneStepInputEnum (referenceUV_bareDegree r q)).symm
  let c := referenceUV_bareChirality χ ∘ slot
  let p := x ∘ referenceUV_bareSite ∘ slot
  let B := fun i => referenceUV_positionProbe L hL (M+1) (c i) (p i)
  let W := fun i => referenceUV_positionProbe L hL (M+1) (c i) (-p i)
  let G := (firstStepGaussianLinearGeneratorMap B W).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let a := jetKernelOneStepInputFamily (referenceUV_bareDegree r q)
  let F := firstTreeOriginalFastVectors (referenceUV_bareSlotBlack r q) id id + (fun i => (0,E x i))
  let C := -nativeUVC3TopBandCovariance L hL top h M
  change (monomialBasis d).coord u (gaussianCovarianceJointCumulant C (a.insertion (G ∘ F))) = _
  have hcomp : a.insertion (G ∘ F) = fun i => ExteriorAlgebra.map G (a.insertion F i) :=
    funext fun i => (a.insertion_map_linear G F i).symm
  rw [hcomp, referenceUV_covarianceCumulant_linear C B W]
  have hC : (Matrix.of (fun i k => ∑ s, ∑ t, B i s * C s t * W k t)) =
      nativeUVC3TopBareAllOccurrenceCovariance L hL top M h χ x :=
    (nativeUVC3TopOccurrenceCovariance_eq_pullback L hL top M h c c p p).symm
  rw [hC]
  exact nativeUVC3TopBareCumulant_coord_eq_selectedLogs L hL v χ top M h u E j x

/-- At zero coupling the same-chirality connected two-density
coefficient is the spatial bubble used in the weighted estimates. -/
theorem nativeUVC3TopConnectedPositionDensity_eq_signedBubble (L : ℝ) (hL : 0 < L)
    (t : NativeUVC3TopDilation) (M : ℕ) (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    let E := gaussianCovarianceFunctional (-nativeUVC3TopBandCovariance L hL t h M)
    let X := referenceUV_positionDensity L hL (M+1) ω x
    let Y := referenceUV_positionDensity L hL (M+1) ω y
    E (X*Y) - E X * E Y = nativeUVC3TopBubble L hL t h M ω (x-y) := by
  dsimp only
  let K := nativeUVC3TopBandCovariance L hL t h M
  let A := referenceUV_positionProbe L hL (M+1) ω
  let E := gaussianCovarianceFunctional (-K)
  let X := referenceUV_positionDensity L hL (M+1) ω x
  let Y := referenceUV_positionDensity L hL (M+1) ω y
  let H := nativeUVC3TopSpatialBand L hL t h M ω
  have hK (z z' : ℝ × ℝ) : (∑ i, ∑ j, A z i * (-K) i j * A (-z') j) =
      -H (z-z') := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (nativeUVC3TopPositionProbe_contract L hL t M h ω z z')
  have hsingle (z : ℝ × ℝ) : E (referenceUV_positionDensity L hL (M+1) ω z) = -H (z-z) := by
    have hW := referenceUV_wick_densityProbes (-K) (fun _ : Fin 1 => A z) (fun _ : Fin 1 => A (-z))
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, hK, E, referenceUV_positionDensity] using hW
  have htwo : E (X*Y) = (-H (x-x))*(-H (y-y))-(-H (x-y))*(-H (y-x)) := by
    have hW := referenceUV_wick_densityProbes (-K) (![A x, A y]) (![A (-x), A (-y)])
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hK, E, X, Y, referenceUV_positionDensity] using hW
  change E (X*Y)-E X*E Y = _
  rw [htwo, hsingle x, hsingle y, nativeUVC3TopBubble, neg_sub]
  ring

end TiltedIsing.Impl.Reference
