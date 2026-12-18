-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityPositionCumulant
public import TiltedIsing.Impl.RG.ReferenceDensityOrderedMeasureReadout
public import TiltedIsing.Impl.RG.ReferenceDensityTestedVertexCumulant
import Mathlib.Tactic

/-! # Continuous, translation-invariant scalar cumulants on the square quotient -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- The unweighted density word at a bare torus vertex, in the
interaction/source order and chirality convention of the UV readout. -/
@[expose] noncomputable def referenceDensityQuotientWord
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin m → Bool)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) (i : Fin (r+m)) :
    Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) :=
  if hi : i.val < r then
    referenceDensitySpatialDensity L hL N false (z (referenceUV_barePair ⟨i.val, hi⟩ 0)) *
      referenceDensitySpatialDensity L hL N true (z (referenceUV_barePair ⟨i.val, hi⟩ 1))
  else referenceDensitySpatialDensity L hL N
    (χ ⟨i.val-r, by have := i.isLt; omega⟩)
    (z (referenceUV_bareSource ⟨i.val-r, by have := i.isLt; omega⟩))

/-- The interaction word in the first part of the bare enumeration. -/
theorem referenceDensityQuotientWord_interaction
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin m → Bool)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) (i : Fin r) :
    referenceDensityQuotientWord L hL N χ z (i.castAdd m) =
      referenceDensitySpatialDensity L hL N false (z (referenceUV_barePair i 0)) *
        referenceDensitySpatialDensity L hL N true (z (referenceUV_barePair i 1)) := by
  have hi : (i.castAdd m).val < r := i.isLt
  simp only [referenceDensityQuotientWord, dite_eq_left hi]
  rfl

/-- The single source word in the last part of the bare enumeration. -/
theorem referenceDensityQuotientWord_source
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin m → Bool)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) (j : Fin m) :
    referenceDensityQuotientWord L hL N χ z (j.natAdd r) =
      referenceDensitySpatialDensity L hL N (χ j) (z (referenceUV_bareSource j)) := by
  have hi : ¬ (j.natAdd r).val < r := by
    change ¬ r+j.val < r
    omega
  simp only [referenceDensityQuotientWord, dite_eq_right hi]
  have he : (⟨(j.natAdd r).val-r, by have := j.isLt; change r+j.val-r < m; omega⟩ : Fin m) = j := by
    ext
    change r+j.val-r = j.val
    omega
  rw [he]

/-- The exact physical scalar cumulant on torus positions. -/
@[expose] noncomputable def referenceDensityQuotientCumulant
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (n : ℕ) (χ : Fin m → Bool)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) : ℂ :=
  firstSourceCumulantMultilinear
    (gaussianCovarianceFunctional (referenceUV_bandCovariance L hL h (h+(n : ℤ)) N))
    (referenceDensityQuotientWord L hL N χ z)

private theorem quotientWord_read_continuous
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : Fin m → Bool) (i : Fin (r+m))
    (read : Algebra (Fintype.card (ReferenceDensityTorusFieldMode L hL N)) →ₗ[ℂ] ℂ) :
    Continuous (fun z : Fin (2*r+m) → ReferenceUVSquareTorus L =>
      read (referenceDensityQuotientWord L hL N χ z i)) := by
  unfold referenceDensityQuotientWord
  by_cases hi : i.val < r
  · simp only [dite_eq_left hi, referenceDensitySpatialDensity, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
    exact continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ =>
      ((referenceDensityTorusCharacter_continuous L p).comp
        (continuous_apply (referenceUV_barePair (q := m) (⟨i.val, hi⟩ : Fin r) 1))).mul
      (((referenceDensityTorusCharacter_continuous L q).comp
        (continuous_apply (referenceUV_barePair (q := m) (⟨i.val, hi⟩ : Fin r) 0))).mul continuous_const)
  · simp only [dite_eq_right hi, referenceDensitySpatialDensity, map_sum, map_smul, smul_eq_mul]
    let k : Fin m := ⟨i.val-r, by have := i.isLt; omega⟩
    exact continuous_finsetSum _ fun p _ =>
      ((referenceDensityTorusCharacter_continuous L p).comp
        (continuous_apply (referenceUV_bareSource (r := r) k))).mul continuous_const

/-- The position cumulant is continuous on the entire compact torus
configuration space, including every collision diagonal. -/
theorem referenceDensityQuotientCumulant_continuous
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (n : ℕ) (χ : Fin m → Bool) :
    Continuous (referenceDensityQuotientCumulant (r := r) L hL N h n χ) :=
  referenceDensityCumulant_continuous_of_coordinates (monomialBasis _) _
    (referenceDensityQuotientWord L hL N χ)
    (fun i j => quotientWord_read_continuous L hL N χ i ((monomialBasis _).coord j))

/-- Quotienting the positions gives the complete signed Fourier
cumulant at every configuration of lifted sites. -/
theorem referenceDensityQuotientCumulant_onLift
    {r m : ℕ} (L : ℝ) (hL : 0 < L) (N : ℕ) (h : ℤ) (n : ℕ) (χ : Fin m → Bool)
    (x : ReferenceUVBarePositions r m) :
    referenceDensityQuotientCumulant L hL N h n χ
        (fun i => referenceUV_toSquareTorus L (x i)) =
      (-1 : ℂ)^m * referenceUV_bareFourierCumulantCoord L hL χ N h n
        (∅ : Finset (Fin (2*0))) (fun _ _ => 0) x := by
  rw [← referenceDensityPositionCumulant_eq_signedReadout L hL N h n χ x]
  unfold referenceDensityQuotientCumulant
  congr 1
  funext i
  unfold referenceDensityQuotientWord referenceDensitySpatialBareWord
  split_ifs <;>
    simp only [referenceDensitySpatialDensity_onLift, referenceDensityTorusDensity_eq_referenceUVPositionDensity]

/-- Translation invariance holds on the square quotient. -/
theorem referenceDensityQuotientCumulant_translate
    {r m : ℕ} [Nonempty (Fin (r+m))] (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (N : ℕ) (h : ℤ) (n : ℕ) (χ : Fin m → Bool) (j : Fin m)
    (z : Fin (2*r+m) → ReferenceUVSquareTorus L) (t : ReferenceUVSquareTorus L) :
    referenceDensityQuotientCumulant L hL N h n χ (fun i => z i + t) =
      referenceDensityQuotientCumulant L hL N h n χ z := by
  let x := fun i => referenceUV_squareCellLift L (z i)
  let a := referenceUV_squareCellLift L t
  have hx : (fun i => referenceUV_toSquareTorus L (x i)) = z :=
    funext fun i => referenceUV_squareCellLift_quotient L (z i)
  have het : (fun i => referenceUV_toSquareTorus L (x i + a)) = (fun i => z i + t) := by
    funext i
    change referenceUV_toSquareTorus L (x i) + referenceUV_toSquareTorus L a = _
    rw [congrFun hx i, show referenceUV_toSquareTorus L a = t from
      referenceUV_squareCellLift_quotient L t]
  rw [← het, ← hx, referenceDensityQuotientCumulant_onLift,
    referenceDensityQuotientCumulant_onLift,
    referenceDensityBareFourierCumulant_translate L hL χ N h n j]

end TiltedIsing.Impl.RG
