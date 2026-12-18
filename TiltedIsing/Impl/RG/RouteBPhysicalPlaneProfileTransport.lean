-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTestedPeriodOrders
import all TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
import TiltedIsing.Impl.RG.UVRemovedReferenceTorusInitialMarkAction
import all TiltedIsing.Impl.RG.WardTerminalProfilePoisson
import all TiltedIsing.Impl.Reference.SelectedCenteredProjectedTorusLimit
import TiltedIsing.Impl.Reference.PlaneLineSpectrum

/-! # Physical-coordinate normalization of the marked plane test -/

public section

open MeasureTheory
open scoped ENNReal SchwartzMap FourierTransform RealInnerProductSpace

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters WardMerger

private theorem routeB_integral_comp_matrix_inv_sq
    (M : Matrix (Fin 2) (Fin 2) ℝ) (s : ℝ) (hs : 0 < s) (hdet : M.det = (s^2)⁻¹)
    (H : (ℝ × ℝ) → ℂ) :
    (∫ x, H (referenceLatticeMatrixApply M x)) = (s : ℂ)^2 * ∫ x, H x := by
  let B := Module.Basis.finTwoProd ℝ
  let A := Matrix.toLin B B M
  have hA : (A : (ℝ × ℝ) → ℝ × ℝ) = referenceLatticeMatrixApply M := by
    funext x
    have hM : !![M 0 0, M 0 1; M 1 0, M 1 1] = M := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;> rfl
    change Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M x = _
    rw [← hM, Matrix.toLin_finTwoProd_apply]
    rfl
  have hDet : LinearMap.det A = (s^2)⁻¹ := by
    rw [← LinearMap.det_toMatrix B]
    simpa only [A, LinearMap.toMatrix_toLin] using hdet
  have hUnit : IsUnit (LinearMap.det A) := by
    rw [hDet]
    exact isUnit_iff_ne_zero.mpr (by positivity)
  let E : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearMap.equivOfIsUnitDet hUnit).toContinuousLinearEquiv
  have hE : (E : (ℝ × ℝ) → ℝ × ℝ) = A := by
    funext x
    exact LinearMap.equivOfIsUnitDet_apply hUnit x
  have hMeasure : Measure.map E volume = ENNReal.ofReal (s^2) • volume := by
    rw [hE, Measure.map_linearMap_addHaar_eq_smul_addHaar _ (by rw [hDet]; positivity),
      hDet, inv_inv, abs_of_nonneg (sq_nonneg s)]
  have h := (integral_map_equiv (μ := volume) E.toHomeomorph.toMeasurableEquiv H).symm
  change (∫ x, H (E x)) = ∫ x, H x ∂Measure.map E volume at h
  rw [← hA, ← hE, h, hMeasure, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg s),
    Complex.real_smul, Complex.ofReal_pow]

private theorem routeB_scaledSpectralChart_symm_point
    (D : AdaptedInfraredCutoffData) (x : ℝ × ℝ) :
    (scaledSpectralChart D).symm (referencePairCoordinates.symm x) =
      referencePairCoordinates.symm
        (referenceLatticeMatrixApply (latticeDispMatrix (packet7C3Parameters D)
          (packet7InitialRadius D / 2)).transpose x) := by
  change (packet7InitialRadius D / 2)⁻¹ •
    planePoint ((packet7C3Parameters D).chartInv x) = _
  apply WithLp.ofLp_injective
  funext i
  fin_cases i <;> simp [referencePairCoordinates, planePoint, chartInv, latticeDispMatrix,
    referenceLatticeMatrixApply] <;> ring

private theorem routeB_physical_apply_matrix (D : AdaptedInfraredCutoffData) (x : ℝ × ℝ) :
    physical D x = referencePairCoordinates.symm
      (referenceLatticeMatrixApply (latticeDispMatrix (packet7C3Parameters D)
        (packet7InitialRadius D / 2)) x) := by
  rw [latticeDispMatrix_apply]
  rfl

private theorem routeB_planeProfile_to_physical
    (D : AdaptedInfraredCutoffData) (J : 𝓢(ReferenceSamplingPlane, ℂ)) (x : ℝ × ℝ) :
    ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * planeProfile D J (referencePairCoordinates.symm x) =
      J (physical D x) := by
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  let M := latticeDispMatrix P s
  have hs : 0 < s := packet7InitialRadius_half_pos D
  let E := scaledSpectralChart D
  have hPhys : physical D x = referencePairCoordinates.symm (referenceLatticeMatrixApply M x) :=
    routeB_physical_apply_matrix D x
  have hSpec (q : ℝ × ℝ) :
      E.symm (referencePairCoordinates.symm q) =
        referencePairCoordinates.symm (referenceLatticeMatrixApply M.transpose q) :=
    routeB_scaledSpectralChart_symm_point D q
  have hInner (q : ℝ × ℝ) :
      ⟪E.symm (referencePairCoordinates.symm q), referencePairCoordinates.symm x⟫ =
        ⟪referencePairCoordinates.symm q, physical D x⟫ := by
    rw [hSpec, hPhys]
    simp [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, referencePairCoordinates,
      referenceLatticeMatrixApply, mul_add, add_mul] <;> ring
  let F (p : ReferenceSamplingPlane) :=
    𝐞 ⟪p, referencePairCoordinates.symm x⟫ • (𝓕 J) (E p)
  have hChange : (∫ q : ReferenceSamplingPlane, F (E.symm q)) =
      (s : ℂ)^2 * ∫ p : ReferenceSamplingPlane, F p := by
    have hMP := measurePreserving_referencePairCoordinates.symm
      referencePairCoordinates.toHomeomorph.toMeasurableEquiv
    rw [← hMP.integral_comp' (fun q : ReferenceSamplingPlane => F (E.symm q)),
      ← hMP.integral_comp' F]
    change (∫ q : ℝ × ℝ, F (E.symm (referencePairCoordinates.symm q))) =
      (s : ℂ)^2 * ∫ p : ℝ × ℝ, F (referencePairCoordinates.symm p)
    calc
      _ = ∫ q : ℝ × ℝ, F (referencePairCoordinates.symm (referenceLatticeMatrixApply M.transpose q)) :=
        integral_congr_ae (ae_of_all _ fun q => congrArg F (hSpec q))
      _ = _ := routeB_integral_comp_matrix_inv_sq M.transpose s hs
        (by rw [Matrix.det_transpose]; exact latticeDispMatrix_det P hs.ne')
        (fun q => F (referencePairCoordinates.symm q))
  have hPhase (q : ReferenceSamplingPlane) :
      F (E.symm q) = 𝐞 ⟪q, physical D x⟫ • (𝓕 J) q := by
    have hq := hInner (referencePairCoordinates q)
    rw [referencePairCoordinates.symm_apply_apply] at hq
    simp only [F, E.apply_symm_apply, hq]
  have hLeft : planeProfile D J (referencePairCoordinates.symm x) = ∫ p, F p := by
    unfold planeProfile
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    rfl
  have hRight : J (physical D x) = ∫ q, F (E.symm q) := by
    simp_rw [hPhase]
    rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  rw [hLeft,hRight,hChange]

/-- Converting each periodic-profile limit into physical coordinates leaves
one common area factor for the translation integral, at every source arity. -/
theorem routeB_markedPlaneTest_eq_physicalProfileProduct
    (D : AdaptedInfraredCutoffData) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (χ : Fin m → Bool) (x : Pos 0 m) :
    packet9MarkedPlaneTest D anchor J χ x =
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
        ∫ z : Plane, ∏ i, J i (χ i) (z + physical D (x (.inr i))) := by
  let s := packet7InitialRadius D / 2
  let P := packet7C3Parameters D
  let M := latticeDispMatrix P s
  let G (z : Plane) := ∏ i, J i (χ i) (z + physical D (x (.inr i)))
  have hs : 0 < s := packet7InitialRadius_half_pos D
  have hTranslate : (∫ z : Plane, G (z - physical D (x (.inr anchor)))) = ∫ z : Plane, G z := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := (volume : Measure Plane)) G (-(physical D (x (.inr anchor))))
  unfold packet9MarkedPlaneTest
  simp_rw [routeB_planeProfile_to_physical, map_add, map_sub]
  have hEq (y : ℝ × ℝ) :
      (∏ i, J i (χ i) (physical D y + (physical D (x (.inr i)) - physical D (x (.inr anchor))))) =
        G (physical D y - physical D (x (.inr anchor))) := by
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    abel
  simp_rw [hEq]
  let H (z : Plane) := G (z - physical D (x (.inr anchor)))
  have hX (y : ℝ × ℝ) : physical D y =
      referencePairCoordinates.symm (referenceLatticeMatrixApply M y) := routeB_physical_apply_matrix D y
  change (∫ y, H (physical D y)) = (s : ℂ)^2 * ∫ z, G z
  calc
    _ = (s : ℂ)^2 * ∫ y, H (referencePairCoordinates.symm y) := by
      simp_rw [hX]
      exact routeB_integral_comp_matrix_inv_sq M s hs (latticeDispMatrix_det P hs.ne')
        (fun y => H (referencePairCoordinates.symm y))
    _ = _ := by
      have h := (measurePreserving_referencePairCoordinates.symm
        referencePairCoordinates.toHomeomorph.toMeasurableEquiv).integral_comp' H
      change (∫ y : ℝ × ℝ, H (referencePairCoordinates.symm y)) = ∫ z : Plane, H z at h
      rw [h]
      exact congrArg (fun t : ℂ => (s : ℂ)^2 * t) hTranslate

/-- At a fixed logarithmic order the limiting physical histories can
be tested directly in physical coordinates, with one common area factor. -/
theorem routeB_markedPlaneOrder_eq_physicalHistorySum
    (D : AdaptedInfraredCutoffData) (g : ℝ) {m : ℕ} (anchor : Fin m)
    (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (j n : ℕ) (Y : SelectedPlaneWords) :
    let Fibre := {o : Packet9MarkedOccurrence m // o.2.2.1.r + 1 = n}
    let read (o : Fibre) := if o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1 then
      ∫ᵛ x, (∫ z : Plane, ∏ i, J i (o.val.1 i) (z + physical D (x (.inr i))))
        ∂[ContinuousLinearMap.mul ℝ ℂ; packet9MarkedPlaneOccurrence D g anchor j Y o.val]
      else 0
    routeBMarkedTestedPlaneOrder D g anchor J j Y n =
      ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 * ∑' o : Fibre, read o := by
  intro Fibre read
  unfold routeBMarkedTestedPlaneOrder
  rw [← tsum_mul_left]
  apply tsum_congr
  intro o
  by_cases h : o.val.2.1 = packet9MarkedChiralityColour ∘ o.val.1
  · simp only [h, read, ite_true, routeB_markedPlaneTest_eq_physicalProfileProduct,
      referenceTorus_vectorIntegral_const_mul]
  · simp only [h, read, ite_false, VectorMeasure.integral_zero, mul_zero]

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
