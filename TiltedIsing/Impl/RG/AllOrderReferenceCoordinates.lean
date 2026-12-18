-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AllOrderReferenceCutoffIdentification
public import TiltedIsing.Impl.RG.InfraredAdaptedCutoffCovariance
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# Internal reference coordinates and cutoff

The conventions are internal definitions.
`referenceCoordinateMatrix` is the determinant-one matrix M; its inverse is A/√Δ.
No theorem about a published reference model is assumed here.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Matrix

/-- The matrix A/√Δ in the standard coordinates of §5.4.1 [`sec:infrared-scales`]. -/
noncomputable def referenceInverseCoordinateMatrix (C : AdaptedCutoffConvention) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(C.A (1, 0)).1 / Real.sqrt C.delta, (C.A (0, 1)).1 / Real.sqrt C.delta;
     (C.A (1, 0)).2 / Real.sqrt C.delta, (C.A (0, 1)).2 / Real.sqrt C.delta]

/-- The determinant-one reference coordinate matrix M = √Δ A⁻¹ (§5.4.1 [`sec:infrared-scales`]).
The adjugate formula avoids making any additional choice of coordinates. -/
noncomputable def referenceCoordinateMatrix (C : AdaptedCutoffConvention) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(C.A (0, 1)).2 / Real.sqrt C.delta, -(C.A (0, 1)).1 / Real.sqrt C.delta;
     -(C.A (1, 0)).2 / Real.sqrt C.delta, (C.A (1, 0)).1 / Real.sqrt C.delta]

/-- Determinant normalization in the internal convention (§5.4.1 [`sec:infrared-scales`]). -/
theorem referenceCoordinateMatrix_det (C : AdaptedCutoffConvention) :
    (referenceCoordinateMatrix C).det = 1 := by
  have hs : Real.sqrt C.delta ≠ 0 := ne_of_gt (Real.sqrt_pos.2 C.delta_pos)
  have hsq := Real.sq_sqrt C.delta_pos.le
  rw [referenceCoordinateMatrix, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp
  nlinarith [C.delta_eq]

/-- The displayed adjugate is the inverse of the normalized dispersion matrix. -/
theorem referenceCoordinateMatrix_mul_inverse (C : AdaptedCutoffConvention) :
    referenceCoordinateMatrix C * referenceInverseCoordinateMatrix C = 1 := by
  have hs : Real.sqrt C.delta ≠ 0 := ne_of_gt (Real.sqrt_pos.2 C.delta_pos)
  have hsq := Real.sq_sqrt C.delta_pos.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [referenceCoordinateMatrix, referenceInverseCoordinateMatrix,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
    field_simp <;> nlinarith [C.delta_eq]

/-- Eq. (4.1)'s coordinate convention, now an internal matrix identity. -/
theorem referenceCoordinateMatrix_inv (C : AdaptedCutoffConvention) :
    (referenceCoordinateMatrix C)⁻¹ = referenceInverseCoordinateMatrix C :=
  Matrix.inv_eq_right_inv (referenceCoordinateMatrix_mul_inverse C)

private theorem coordinates_apply (C : AdaptedCutoffConvention) (q : ℝ × ℝ) :
    C.A q = q.1 • C.A (1, 0) + q.2 • C.A (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The reference inverse matrix acts by Aq/√Δ (§5.4.1 [`sec:infrared-scales`]). -/
theorem referenceCoordinateMatrix_inv_mulVec (C : AdaptedCutoffConvention) (q : ℝ × ℝ) :
    (referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2] =
      ![(C.A q).1 / Real.sqrt C.delta, (C.A q).2 / Real.sqrt C.delta] := by
  rw [referenceCoordinateMatrix_inv, coordinates_apply C q]
  ext i
  fin_cases i <;> simp [referenceInverseCoordinateMatrix, Matrix.mulVec, Fin.sum_univ_two]
  <;> ring

/-- The Euclidean reference radius is genuinely the radius in M⁻¹ coordinates. -/
theorem referenceCoordinateMatrix_radius (C : AdaptedCutoffConvention) (q : ℝ × ℝ) :
    momentumNorm (((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 0,
      ((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 1) =
      adaptedReferenceRadius C q := by
  rw [referenceCoordinateMatrix_inv_mulVec]
  exact momentumNorm_div _ _ (Real.sqrt_pos.2 C.delta_pos)

/-- The physical shell data supplies the internal reference convention after choosing the
positive orientation of A (§5.4.1 [`sec:infrared-scales`]). -/
noncomputable def AdaptedInfraredCutoffData.cutoffConvention (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) : AdaptedCutoffConvention where
  A := D.A.toContinuousLinearMap
  delta := (D.A (1, 0)).1 * (D.A (0, 1)).2 - (D.A (0, 1)).1 * (D.A (1, 0)).2
  delta_eq := rfl
  delta_pos := hdet
  A_bijective := D.A.bijective
  s0 := D.shell.dStar
  chi := D.shell.chi
  chi_gevreyTwo := D.shell.chi_gevreyTwo
  chi_even := D.shell.chi_even
  chi_radial := D.shell.chi_radial
  chi_antitone := D.shell.chi_antitone
  chi_one := D.shell.chi_one
  chi_zero := D.shell.chi_zero

/-- Internal cutoff identification with the repository's actual adapted infrared cutoff.
The dyadic index is h = −j; the scalar profile is exactly χ(√Δ r/s₀), not an
assumed identity with an external model (§5.4.1 [`sec:infrared-scales`]). -/
theorem allOrderReferenceSampling_internalCutoffIdentification
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) :
    let C := D.cutoffConvention hdet
    (referenceCoordinateMatrix C).det = 1 ∧
    (∀ q, momentumNorm (((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 0,
      ((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 1) =
      momentumNorm (D.A q) / Real.sqrt C.delta) ∧
    (∀ r, 0 ≤ r → r ≤ adaptedCutoffOuterRadius C / 2 →
      adaptedReferenceProfile C r = 1) ∧
    (∀ r, adaptedCutoffOuterRadius C ≤ r → adaptedReferenceProfile C r = 0) ∧
    (∀ j q, adaptedReferenceCutoff C j q = adaptedInfraredCutoff D j q) := by
  dsimp only
  refine ⟨referenceCoordinateMatrix_det _, referenceCoordinateMatrix_radius _, ?_,
    (fun r h => adaptedReferenceProfile_eq_zero_of_outerRadius_le _ h), ?_⟩
  · intro r hr h
    apply adaptedReferenceProfile_eq_one_of_le_innerRadius _ hr
    rwa [adaptedCutoffOuterRadius_eq_two_mul_innerRadius, mul_div_cancel_left₀ _
      (by norm_num : (2 : ℝ) ≠ 0)] at h
  · intro j q
    rw [allOrderReferenceSampling_cutoffIdentification]
    simp only [adaptedDispersionCutoff, AdaptedInfraredCutoffData.cutoffConvention,
      adaptedInfraredCutoff, map_smul, infraredScale]
    congr 1
    ext <;> simp [div_eq_mul_inv, mul_comm]

end TiltedIsing.Impl.RG

/-!
## `lem:all-order-reference-sampling#cutoff-identification`

```lean
theorem allOrderReferenceSampling_internalCutoffIdentification
    (D : AdaptedInfraredCutoffData)
    (hdet : 0 < (D.A (1, 0)).1 * (D.A (0, 1)).2 -
      (D.A (0, 1)).1 * (D.A (1, 0)).2) :
    let C := D.cutoffConvention hdet
    (referenceCoordinateMatrix C).det = 1 ∧
    (∀ q, momentumNorm (((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 0,
      ((referenceCoordinateMatrix C)⁻¹ *ᵥ ![q.1, q.2]) 1) =
      momentumNorm (D.A q) / Real.sqrt C.delta) ∧
    (∀ r, 0 ≤ r → r ≤ adaptedCutoffOuterRadius C / 2 →
      adaptedReferenceProfile C r = 1) ∧
    (∀ r, adaptedCutoffOuterRadius C ≤ r → adaptedReferenceProfile C r = 0) ∧
    (∀ j q, adaptedReferenceCutoff C j q = adaptedInfraredCutoff D j q)
```

* Paired real dispersions and invertible linear coordinates: `D`, with its reflection,
  opposite-zero, and `linear_plus_coordinates` fields.
* Positive orientation after exchanging flavor labels (§5.4.1 [`sec:infrared-scales`]): `hdet`.
* Eq. (4.1) convention: first two conjuncts; `referenceCoordinateMatrix_inv_mulVec`
  additionally gives the coordinate identity, before taking norms.
* Eq. (6.6) scalar profile convention: `adaptedReferenceProfile C`; its body is
  `C.chi (Real.sqrt C.delta * r / C.s0.1, 0)`.
* Transition radii `c₀/2,c₀`: third and fourth conjuncts.
* Every scale `j`, with `h=-j`: final conjunct, where `adaptedReferenceCutoff` uses `2^j`.
* Equality with the repository's actual cutoff: final conjunct, `adaptedInfraredCutoff D`.
* The consumed coordinate/profile conventions of
  `external-GMT20-eq4-1`, `external-GMT20-eq6-6`, and `external-GMT20-sec6-1` are replaced
  here by internal definitions and identities. This does not assert any published
  model's analytic theorem, and imports no such external theorem.
-/
