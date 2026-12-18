-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeSeparatedPairReadout
public import TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianCarrier
import all TiltedIsing.Impl.RG.ReferenceLatticeHarmonicFullDeterminant
import all TiltedIsing.Impl.RG.ReferenceLatticeWardGaussianDeterminants
import Mathlib.Tactic

/-! # Quadratic Grassmann readout at a finite auxiliary-field sample -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann

/-- A quadratic tilt changes the Berezin kernel while retaining the original
normalizing determinant. The tilted kernel can be singular. -/
theorem referenceLatticeGaussianExpectation_quadraticTilt
    {n : ℕ} (K A : Matrix (Fin n) (Fin n) ℂ) (hK : K.det ≠ 0) (Y : Algebra n) :
    gaussianExpectation K hK (IsNilpotent.exp (bilinearForm n A) * Y) =
      berezin n (Y * bilinearExp n (A + K)) / K.det := by
  have he : IsNilpotent.exp (bilinearForm n A) = bilinearExp n A :=
    isNilpotent_exp_eq_finiteExp _ (bilinearForm_pow_eq_zero A)
  have hc : Commute (bilinearExp n A) Y :=
    finiteExp_commute _ _ _ (bilinearForm_commute A Y)
  rw [gaussianExpectation, he, hc.eq, mul_assoc, referenceLattice_bilinearExp_add]

/-- The actual sampled auxiliary field tilts the finite Grassmann kernel by
the sum of its chiral source matrices. The two marked position bilinears
stay in the Berezin numerator, including at a singular tilted kernel. -/
theorem referenceLatticeWardSample_positionPair_eq_berezin
    (D : ReferenceLatticeCarrierDatum) (V : ℝ) (s : ℤ × ℤ → ℝ) (α : ℂ)
    (z : ReferenceLatticeWardGaussianCoordinate D → ℝ)
    (q : ℤ × ℤ → ℝ × ℝ) (ω ν ω' ν' : Bool) (x y : ℝ × ℝ) :
    let n := Fintype.card (ReferenceLatticeCarrierFieldMode D)
    let K := referenceLatticeCarrierFullKernel D
    let A := ∑ i, (z i : ℂ) • referenceLatticeWardAuxiliaryMatrix D V s α i
    let Y := referenceLatticeUVPositionBilinear D q ω ν x *
      referenceLatticeUVPositionBilinear D q ω' ν' y
    gaussianExpectation K (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (IsNilpotent.exp (referenceLatticeWardSampleInsertion D V s α z) * Y) =
      berezin n (Y * bilinearExp n (A + K)) / K.det := by
  intro n K A Y
  have hA : referenceLatticeWardSampleInsertion D V s α z = bilinearForm n A := by
    let L := referenceLatticeWardBilinearMap n
    change (∑ i, (z i : ℂ) • L (referenceLatticeWardAuxiliaryMatrix D V s α i)) =
      L (∑ i, (z i : ℂ) • referenceLatticeWardAuxiliaryMatrix D V s α i)
    simp only [map_sum, map_smul]
  rw [hA]
  exact referenceLatticeGaussianExpectation_quadraticTilt K A _ Y

private theorem inverse_chiral_zero {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ)
    (χ : Fin n → Bool) (hK : IsUnit K.det)
    (hχ : ∀ i j, χ i ≠ χ j → K i j = 0) (i j : Fin n) (hij : χ i ≠ χ j) :
    K⁻¹ i j = 0 := by
  let μ k : ℂ := if χ k then 1 else -1
  let E := Matrix.diagonal μ
  have heq : E * K = K * E := by
    ext a b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : χ a = χ b
    · rw [show μ a = μ b by simp only [μ, h], mul_comm]
    · rw [hχ a b h, mul_zero, zero_mul]
  have hi : E * K⁻¹ = K⁻¹ * E := by
    calc
      _ = K⁻¹ * (K * E) * K⁻¹ := by
        rw [← Matrix.mul_assoc K⁻¹ K E, Matrix.nonsing_inv_mul _ hK, Matrix.one_mul]
      _ = _ := by
        rw [← heq, Matrix.mul_assoc, Matrix.mul_assoc E K K⁻¹, Matrix.mul_nonsing_inv _ hK,
          Matrix.mul_one]
  have h := congrArg (fun F : Matrix (Fin n) (Fin n) ℂ => F i j) hi
  dsimp only [E] at h
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
  have hn : μ i - μ j ≠ 0 := by
    cases ha : χ i <;> cases hb : χ j <;> simp_all [μ] <;> norm_num
  apply (mul_eq_zero.mp (show (μ i - μ j) * K⁻¹ i j = 0 by
    rw [sub_mul, h, mul_comm (μ j), sub_self])).resolve_left hn

/-- At an invertible auxiliary sample the opposite-mass numerator is the
product of the two cross-position chiral contractions times the determinant
ratio. The minus sign is the Grassmann exchange of the two marks. -/
theorem referenceLatticeWardSample_positionMass_eq_cross
    (D : ReferenceLatticeCarrierDatum) (V : ℝ) (s : ℤ × ℤ → ℝ) (α : ℂ)
    (z : ReferenceLatticeWardGaussianCoordinate D → ℝ)
    (q : ℤ × ℤ → ℝ × ℝ) (ω : Bool) (x y : ℝ × ℝ) :
    let K := referenceLatticeCarrierFullKernel D
    let A := ∑ i, (z i : ℂ) • referenceLatticeWardAuxiliaryMatrix D V s α i
    let T := A + K
    let P := referenceLatticeUVPositionProbe D q
    let G a u v := ∑ i, ∑ j, P a u i * T⁻¹.transpose i j * P a (-v) j
    let Y := referenceLatticeUVPositionBilinear D q ω (!ω) x *
      referenceLatticeUVPositionBilinear D q (!ω) ω y
    T.det ≠ 0 →
    gaussianExpectation K (referenceLatticeCarrierFullKernelDet_ne_zero D)
      (IsNilpotent.exp (referenceLatticeWardSampleInsertion D V s α z) * Y) =
      T.det * (-(G ω x y * G (!ω) y x)) / K.det := by
  intro K A T P G Y hT
  have hTχ (i j) (hij : (referenceLatticeCarrierDecode D i).1 ≠
      (referenceLatticeCarrierDecode D j).1) : T i j = 0 := by
    have hA : A i j = 0 := by
      dsimp only [A]
      rw [referenceLatticeWardAuxiliaryCoefficient_matrix]
      simp only [referenceLatticeCarrierChiralSourceMatrix, ite_eq_right hij]
    have hK : K i j = 0 := by
      dsimp only [K, referenceLatticeCarrierFullKernel, referenceLatticeCarrierFullCovariance]
      rw [Matrix.inv_diagonal, Matrix.diagonal_apply_ne _ (fun h => hij (congrArg
        (fun i => (referenceLatticeCarrierDecode D i).1) h))]
    change A i j + K i j = 0
    rw [hA, hK, add_zero]
  have hmix (a b u v) (hab : a ≠ b) :
      (∑ i, ∑ j, P a u i * T⁻¹.transpose i j * P b (-v) j) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    unfold P referenceLatticeUVPositionProbe
    dsimp only
    split_ifs with hi hj
    · have hij : (referenceLatticeCarrierDecode D j).1 ≠ (referenceLatticeCarrierDecode D i).1 := by
        rw [hi, hj]
        exact hab.symm
      rw [Matrix.transpose_apply, inverse_chiral_zero T
        (fun i => (referenceLatticeCarrierDecode D i).1) (isUnit_iff_ne_zero.mpr hT) hTχ j i hij,
        mul_zero, zero_mul]
    all_goals simp
  rw [referenceLatticeWardSample_positionPair_eq_berezin, berezin_rewriting T hT Y]
  have hW := referenceUV_wick_densityProbes T⁻¹.transpose (![P ω x, P (!ω) y])
    (![P (!ω) (-x), P ω (-y)])
  have hω : ω ≠ !ω := by cases ω <;> decide
  have hp : gaussianCovarianceFunctional T⁻¹.transpose Y = -(G ω x y * G (!ω) y x) := by
    simpa only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_succ, hmix ω (!ω) x x hω, hmix (!ω) ω y y hω.symm,
      zero_mul, zero_sub, Y, G, P, referenceLatticeUVPositionBilinear] using hW
  rw [gaussianCovarianceFunctional_eq_gaussianExpectation T hT,
    gaussianExpectationLinearMap_apply] at hp
  rw [hp]

end TiltedIsing.Impl.RG
