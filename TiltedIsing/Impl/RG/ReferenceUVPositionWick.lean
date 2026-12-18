-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVSpatialBandIdentification
public import TiltedIsing.Impl.RG.ReferenceUVLinearWick
import Mathlib.Tactic

/-! # The zero-coupling bubble as a connected density coefficient

The calculation keeps the (L^{-2}) attached to each
position field and uses the normalized band inside the Gaussian
functional. The connected subtraction occurs before taking a norm.
-/

public section
open scoped BigOperators
namespace TiltedIsing.Impl.RG

open Grassmann

/-- Coefficients of a position field on the normalized Fourier
generator space. The white density factor uses the opposite lift. -/
@[expose] noncomputable def referenceUV_positionProbe (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ)
    (i : Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL M))) : ℂ :=
  let a := referenceDensityTorusDecode L hL M i
  if a.1 = ω then ((L : ℂ)^2)⁻¹ *
    Complex.exp (referenceDensityTorusRawFourierPhase L a.2.1 x) else 0

/-- A same-chirality Gaussian contraction of two position probes is
exactly the spatial band, with the displacement of the two lifts. -/
theorem referenceUV_positionProbe_contract (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (x y : ℝ × ℝ) :
    (∑ i, ∑ j, referenceUV_positionProbe L hL M ω x i *
      referenceUV_bandCovariance L hL h (h+(n : ℤ)) M i j *
        referenceUV_positionProbe L hL M ω (-y) j) =
      referenceUV_spatialBand L hL M h n ω (x-y) := by
  classical
  let K := referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let b := referenceUV_positionProbe L hL M ω x
  let w := referenceUV_positionProbe L hL M ω (-y)
  have hdiag (i) : (∑ j, b i * K i j * w j) = b i * K i i * w i := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [K, referenceUV_bandCovariance, Matrix.diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  simp_rw [show referenceUV_positionProbe L hL M ω x = b from rfl,
    show referenceUV_positionProbe L hL M ω (-y) = w from rfl]
  change (∑ i, ∑ j, b i * K i j * w j) = _
  simp_rw [hdiag]
  rw [referenceUV_spatialBand_eq_normalized_modeCovariance L hL M h n ω]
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
  simp_rw [hentry, Finset.mul_sum]
  cases ω <;> simp [K]

/-- The density made from one pair of physical position probes. -/
@[expose] noncomputable def referenceUV_positionDensity (L : ℝ) (hL : 0 < L)
    (M : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL M)) :=
  ExteriorAlgebra.ι ℂ (referenceUV_colourLinear blackVector (referenceUV_positionProbe L hL M ω x)) *
    ExteriorAlgebra.ι ℂ (referenceUV_colourLinear whiteVector (referenceUV_positionProbe L hL M ω (-x)))

/-- At zero coupling the same-chirality connected two-density
coefficient is the spatial bubble used in the weighted estimates. -/
theorem referenceUV_connected_positionDensity_eq_spatialBubble (L : ℝ) (hL : 0 < L)
    (M : ℕ) (h : ℤ) (n : ℕ) (ω : Bool) (x y : ℝ × ℝ) :
    let E := gaussianCovarianceFunctional (-referenceUV_bandCovariance L hL h (h+(n : ℤ)) M)
    let X := referenceUV_positionDensity L hL M ω x
    let Y := referenceUV_positionDensity L hL M ω y
    E (X*Y) - E X * E Y = referenceUV_spatialBubble L hL M h n ω (x-y) := by
  dsimp only
  let K := referenceUV_bandCovariance L hL h (h+(n : ℤ)) M
  let A := referenceUV_positionProbe L hL M ω
  let E := gaussianCovarianceFunctional (-K)
  let X := referenceUV_positionDensity L hL M ω x
  let Y := referenceUV_positionDensity L hL M ω y
  let H := referenceUV_spatialBand L hL M h n ω
  have hK (z z' : ℝ × ℝ) : (∑ i, ∑ j, A z i * (-K) i j * A (-z') j) =
      -H (z-z') := by
    simp only [Matrix.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (referenceUV_positionProbe_contract L hL M h n ω z z')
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
  change _ = -(H (x-y)*H (-(x-y)))
  rw [neg_sub]
  ring

end TiltedIsing.Impl.RG
