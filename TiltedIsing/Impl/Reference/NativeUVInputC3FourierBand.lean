-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3Statement
public import TiltedIsing.Impl.RG.ReferenceUVPositionWick
import Mathlib.Tactic

/-! # Fourier pullback of the Appendix C.3 occurrence covariance -/

@[expose] public section

open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- The canonical scale cutoff is the multiplier of the GMT20 separated-point input on the same
antiperiodic grid, for any oriented dispersion. -/
theorem nativeUVC3ScaleCutoff_eq_uvCutoff (G : AdaptedInfraredCutoffData)
    (L : ℝ) (h : ℤ) (n : ℤ × ℤ) :
    nativeUVC3ScaleCutoff L h n = (packet7C3Parameters G).uvCutoff L h n := by
  rw [GMT20Parameters.uvCutoff_eq]
  rfl

/-- A same-chirality Gaussian contraction of two position probes is
exactly the spatial band, with the displacement of the two lifts. -/
theorem nativeUVC3PositionProbe_contract (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceUV_positionProbe L hL M ω x i *
      nativeUVC3BandCovariance L hL h M M i j *
        referenceUV_positionProbe L hL M ω (-y) j) =
      nativeUVC3SpatialBand L hL h M ω (x-y) := by
  classical
  let K := nativeUVC3BandCovariance L hL h M M
  let b := referenceUV_positionProbe L hL M ω x
  let w := referenceUV_positionProbe L hL M ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, nativeUVC3BandCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp_rw [show referenceUV_positionProbe L hL M ω x = b from rfl,
    show referenceUV_positionProbe L hL M ω (-y) = w from rfl]
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [← Equiv.sum_comp (referenceDensityTorusFieldModeEquiv L hL M)
    (fun i => b i * K i i * w i), Fintype.sum_prod_type]
  have hp (k : ReferenceDensityRetainedMode L hL M) :
    referenceDensityTorusRawFourierPhase L k.1 x +
        referenceDensityTorusRawFourierPhase L k.1 (-y) =
      referenceDensityTorusRawFourierPhase L k.1 (x-y) := by
    unfold referenceDensityTorusRawFourierPhase
    simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_sub, Prod.snd_sub]
    push_cast
    ring
  have hentry (χ : Bool) (k : ReferenceDensityRetainedMode L hL M) :
      let i := referenceDensityTorusFieldModeEquiv L hL M (χ, k)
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
    simp [K, nativeUVC3BandCovariance, referenceDensityTorusDecode, hvol,
      nativeUVC3SpatialBand, Finset.mul_sum]

/-- Pulling the common-carrier Fourier covariance back along independent
black and white position probes gives the signed spatial covariance. -/
theorem nativeUVC3OccurrenceCovariance_eq_pullback
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) {q : ℕ}
    (χ χ' : Fin q → Bool) (x y : Fin q → ℝ × ℝ) :
    nativeUVC3OccurrenceCovariance L hL h M χ χ' x y =
      Matrix.of (fun i j => ∑ a, ∑ b,
        referenceUV_positionProbe L hL M (χ i) (x i) a *
          (-nativeUVC3BandCovariance L hL h M M) a b *
          referenceUV_positionProbe L hL M (χ' j) (-y j) b) := by
  classical
  ext i j
  simp only [nativeUVC3OccurrenceCovariance, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq]
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact (congrArg Neg.neg (nativeUVC3PositionProbe_contract L hL M h (χ i) (x i) (y j))).symm
  · symm
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hab : a = b
    · subst b
      by_cases ha : (referenceDensityTorusDecode L hL M a).1 = χ i
      · have hb : (referenceDensityTorusDecode L hL M a).1 ≠ χ' j := ha ▸ heq
        simp [referenceUV_positionProbe, hb]
      · simp [referenceUV_positionProbe, ha]
    · simp [nativeUVC3BandCovariance, Matrix.diagonal_apply_ne _ hab]

/-- At zero coupling the same-chirality connected two-density
coefficient is the spatial bubble used in the weighted estimates. -/
theorem nativeUVC3ConnectedPositionDensity_eq_signedBubble (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (ω : Bool) (x y : ℝ × ℝ) :
    let E := gaussianCovarianceFunctional (-nativeUVC3BandCovariance L hL h M M)
    let X := referenceUV_positionDensity L hL M ω x
    let Y := referenceUV_positionDensity L hL M ω y
    let H := nativeUVC3SpatialBand L hL h M ω
    E (X*Y) - E X * E Y = -(H (x-y) * H (y-x)) := by
  dsimp only
  let K := nativeUVC3BandCovariance L hL h M M
  let A := referenceUV_positionProbe L hL M ω
  let E := gaussianCovarianceFunctional (-K)
  let X := referenceUV_positionDensity L hL M ω x
  let Y := referenceUV_positionDensity L hL M ω y
  let H := nativeUVC3SpatialBand L hL h M ω
  have hK (z z' : ℝ × ℝ) : (∑ i, ∑ j, A z i * (-K) i j * A (-z') j) =
      -H (z-z') := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (nativeUVC3PositionProbe_contract L hL M h ω z z')
  have hsingle (z : ℝ × ℝ) : E (referenceUV_positionDensity L hL M ω z) = -H (z-z) := by
    have hW := referenceUV_wick_densityProbes (-K) (fun _ : Fin 1 => A z) (fun _ : Fin 1 => A (-z))
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_one, Matrix.of_apply, hK, E, referenceUV_positionDensity] using hW
  have htwo : E (X*Y) = (-H (x-x))*(-H (y-y))-(-H (x-y))*(-H (y-x)) := by
    have hW := referenceUV_wick_densityProbes (-K) (![A x, A y]) (![A (-x), A (-y)])
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hK, E, X, Y, referenceUV_positionDensity] using hW
  change E (X*Y)-E X*E Y = _
  rw [htwo, hsingle x, hsingle y]
  ring

end TiltedIsing.Impl.Reference
