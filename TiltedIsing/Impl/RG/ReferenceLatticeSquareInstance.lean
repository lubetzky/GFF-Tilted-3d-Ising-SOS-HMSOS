-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeTorusSetup
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic

/-!
# The square torus as the instance `B = L • 1`

The square model of `ReferenceDensityTorusSetup.lean` is the instance `B = L • 1`
of the general-lattice model of `ReferenceLatticeTorusSetup.lean`. This file proves it in two
layers.

* The square development is literally an instance of the generic carrier: every square object is,
 by `rfl`, the corresponding object of `ReferenceLatticeCarrier.lean` at the square datum
 `referenceLatticeSquareDatum L hL N` (`…_eq_carrier`).
* At `B = L • 1` the general-lattice datum EQUALS the square datum
 (`referenceLatticeDatum_smul_one_eq`): the momenta `2π(L•1)^{-T}(k+½) = 2π(k+½)/L`, the
 cutoff, the retained modes, the volume `|det(L•1)| = L²`, the multipliers and the phases agree.
 Hence every object agrees (`…_smul_one_eq`); objects whose type depends on the retained-mode set
 agree as `HEq`, since their types are equal (`ReferenceLatticeRetainedMode_smul_one_eq`), and the
 scalar-valued objects (momenta, cutoff, partition functionals) agree as `Eq`.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Grassmann
open Classical
open scoped BigOperators

/-! ### The square datum -/

/-- The carrier datum of the square torus model of `ReferenceDensityTorusSetup.lean`. -/
noncomputable def referenceLatticeSquareDatum (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ReferenceLatticeCarrierDatum where
  modes := referenceDensityRetainedModeSet L N
  modes_finite := referenceDensityRetainedModeSet_finite L hL N
  volume := (L : ℂ) ^ 2
  densityNorm := ((L : ℂ) ^ 4)⁻¹
  multiplier := referenceDensityPropagatorMultiplier L hL N
  phase := referenceDensityTorusDifferencePhase L
  volume_ne_zero := pow_ne_zero 2 (by exact_mod_cast hL.ne')
  multiplier_ne_zero := referenceDensityPropagatorMultiplier_ne_zero L hL N
  densityNorm_eq := by ring

theorem referenceDensityRetainedMode_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    ReferenceDensityRetainedMode L hL N =
      ReferenceLatticeCarrierMode (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityModeEnumeration_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityModeEnumeration L hL N =
      referenceLatticeCarrierEnumeration (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusCovarianceMatrix_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) :
    referenceDensityTorusCovarianceMatrix L hL N ω =
      referenceLatticeCarrierCovarianceMatrix (referenceLatticeSquareDatum L hL N) ω := rfl

theorem referenceDensityOrthonormalTorusCovarianceMatrix_eq_carrier (L : ℝ) (hL : 0 < L)
    (N : ℕ) (ω : Bool) :
    referenceDensityOrthonormalTorusCovarianceMatrix L hL N ω =
      referenceLatticeCarrierOrthonormalCovarianceMatrix (referenceLatticeSquareDatum L hL N) ω :=
  rfl

theorem referenceDensityTorusMultiplicationMatrix_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ)
    (aHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusMultiplicationMatrix L hL N aHat =
      referenceLatticeCarrierMultiplicationMatrix (referenceLatticeSquareDatum L hL N) aHat := rfl

theorem referenceDensityTorusChiralPartition_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ)
    (ω : Bool) (aHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusChiralPartition L hL N ω aHat =
      referenceLatticeCarrierChiralPartition (referenceLatticeSquareDatum L hL N) ω aHat := rfl

theorem referenceDensityTorusFieldModeEquiv_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityTorusFieldModeEquiv L hL N =
      referenceLatticeCarrierFieldModeEquiv (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusDecode_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityTorusDecode L hL N =
      referenceLatticeCarrierDecode (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusDensityMatrix_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityTorusDensityMatrix L hL N ω p =
      referenceLatticeCarrierDensityMatrix (referenceLatticeSquareDatum L hL N) ω p := rfl

theorem referenceDensityTorusDensityFourier_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (p : ℤ × ℤ) :
    referenceDensityTorusDensityFourier L hL N ω p =
      referenceLatticeCarrierDensityFourier (referenceLatticeSquareDatum L hL N) ω p := rfl

theorem referenceDensityTorusDensity_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (x : ℝ × ℝ) :
    referenceDensityTorusDensity L hL N ω x =
      referenceLatticeCarrierDensity (referenceLatticeSquareDatum L hL N) ω x := rfl

theorem referenceDensityTorusSourceInsertion_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ)
    (J : ReferenceDensityTorusSource) :
    referenceDensityTorusSourceInsertion L hL N J =
      referenceLatticeCarrierSourceInsertion (referenceLatticeSquareDatum L hL N) J := rfl

theorem referenceDensityTorusDifferenceSet_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityTorusDifferenceSet L hL N =
      referenceLatticeCarrierDifferenceSet (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusInteraction_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    referenceDensityTorusInteraction L hL N g vHat =
      referenceLatticeCarrierInteraction (referenceLatticeSquareDatum L hL N) g vHat := rfl

theorem referenceDensityTorusInsertion_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceDensityTorusInsertion L hL N g vHat J =
      referenceLatticeCarrierInsertion (referenceLatticeSquareDatum L hL N) g vHat J := rfl

theorem referenceDensityTorusFullCovariance_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityTorusFullCovariance L hL N =
      referenceLatticeCarrierFullCovariance (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusFullKernel_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) :
    referenceDensityTorusFullKernel L hL N =
      referenceLatticeCarrierFullKernel (referenceLatticeSquareDatum L hL N) := rfl

theorem referenceDensityTorusPartition_eq_carrier (L : ℝ) (hL : 0 < L) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceDensityTorusPartition L hL N g vHat J =
      referenceLatticeCarrierPartition (referenceLatticeSquareDatum L hL N) g vHat J := rfl

/-! ### The primitives at `B = L • 1` -/

/-- `L • 1` is invertible for `L ≠ 0`. -/
theorem referenceLattice_smul_one_det_ne_zero {L : ℝ} (hL : L ≠ 0) :
    (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
  exact pow_ne_zero 2 hL

/-- `(L • 1)^{-T} = L⁻¹ • 1`. -/
theorem referenceLattice_smul_one_inv_transpose {L : ℝ} (hL : L ≠ 0) :
    ((L • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹).transpose = L⁻¹ • 1 := by
  have hinv : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ = L⁻¹ • 1 :=
    Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, inv_mul_cancel₀ hL, one_smul, one_mul])
  rw [hinv, Matrix.transpose_smul, Matrix.transpose_one]

theorem referenceLatticeModeMomentum_smul_one_eq {L : ℝ} (hL : L ≠ 0) (k : ℤ × ℤ) :
    referenceLatticeModeMomentum (L • 1) k = referenceDensityPhysicalModeMomentum L k := by
  rw [referenceLatticeModeMomentum, referenceLattice_smul_one_inv_transpose hL,
    referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_one, smul_smul,
    referenceDensityPhysicalModeMomentum, div_eq_mul_inv]

theorem referenceLatticeTorusMomentum_smul_one_eq {L : ℝ} (hL : L ≠ 0) (k : ℤ × ℤ) :
    referenceLatticeTorusMomentum (L • 1) k = referenceDensityTorusMomentum L k := by
  rw [referenceLatticeTorusMomentum, referenceLatticeModeMomentum_smul_one_eq hL]
  rfl

theorem referenceLatticeCutoffMultiplier_smul_one_eq {L : ℝ} (hL : L ≠ 0) (N : ℕ) :
    referenceLatticeCutoffMultiplier referenceLatticeHoneycombProfile (L • 1) N =
      referenceDensityCutoffMultiplier L N := by
  funext k
  rw [referenceLatticeCutoffMultiplier, referenceLatticeModeMomentum_smul_one_eq hL]
  rfl

theorem referenceLatticeRetainedModeSet_smul_one_eq {L : ℝ} (hL : L ≠ 0) (N : ℕ) :
    referenceLatticeRetainedModeSet referenceLatticeHoneycombProfile (L • 1) N =
      referenceDensityRetainedModeSet L N := by
  simp only [referenceLatticeRetainedModeSet, referenceDensityRetainedModeSet,
    referenceLatticeCutoffMultiplier_smul_one_eq hL]

theorem referenceLatticeVolume_smul_one_eq (L : ℝ) :
    referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = L ^ 2 := by
  rw [referenceLatticeVolume, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    abs_of_nonneg (sq_nonneg L)]

theorem referenceLatticePeriodicMomentum_smul_one_eq {L : ℝ} (hL : L ≠ 0) (p : ℤ × ℤ) :
    referenceLatticePeriodicMomentum (L • 1) p =
      (2 * Real.pi / L * (p.1 : ℝ), 2 * Real.pi / L * (p.2 : ℝ)) := by
  rw [referenceLatticePeriodicMomentum, referenceLattice_smul_one_inv_transpose hL,
    referenceLatticeMatrixApply_smul_matrix, referenceLatticeMatrixApply_one, smul_smul]
  ext <;> simp [div_eq_mul_inv, mul_assoc]

theorem referenceLatticeDifferencePhase_smul_one_eq {L : ℝ} (hL : L ≠ 0) :
    referenceLatticeDifferencePhase (L • 1) = referenceDensityTorusDifferencePhase L := by
  funext x p
  rw [referenceLatticeDifferencePhase, referenceLatticePeriodicMomentum_smul_one_eq hL]
  rfl

theorem referenceLatticePropagatorMultiplier_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) (k : ℤ × ℤ)
    (h : k ∈ referenceLatticeRetainedModeSet referenceLatticeHoneycombProfile (L • 1) N)
    (h' : k ∈ referenceDensityRetainedModeSet L N) :
    referenceLatticePropagatorMultiplier referenceLatticeHoneycombProfile (L • 1) hB N ω ⟨k, h⟩ =
      referenceDensityPropagatorMultiplier L hL N ω ⟨k, h'⟩ := by
  simp only [referenceLatticePropagatorMultiplier, referenceDensityPropagatorMultiplier,
    referenceLatticeCutoffMultiplier_smul_one_eq hL.ne',
    referenceLatticeTorusMomentum_smul_one_eq hL.ne']

/-! ### The master identification -/

/-! ### The square model is the instance `B = L • 1` 

"generalizes the reference model to general period lattices … with the square model as
the instance `B = L·1`".

```lean
theorem referenceLatticeDatum_smul_one_eq {L: ℝ} (hL: 0 < L)
 (hB: (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N: ℕ):
 referenceLatticeDatum referenceLatticeHoneycombProfile (L • 1) hB N =
 referenceLatticeSquareDatum L hL N
```

* Quantifiers: `∀ L > 0, ∀ hB, ∀ N`; no constants.
* `hB` is a proof argument only (any proof; `referenceLattice_smul_one_det_ne_zero` supplies one).
* With the `rfl` lemmas `…_eq_carrier`, every object of `ReferenceDensityTorusSetup.lean` is the
 carrier object at `referenceLatticeSquareDatum`; hence each `…_smul_one_eq` below.
-/

/-- **The square model is the instance `B = L • 1`.** The general-lattice carrier datum at
`B = L • 1` equals the square datum. -/
theorem referenceLatticeDatum_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeDatum referenceLatticeHoneycombProfile (L • 1) hB N =
      referenceLatticeSquareDatum L hL N := by
  have hvol : ((referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : ℝ) : ℂ) =
      (L : ℂ) ^ 2 := by
    rw [referenceLatticeVolume_smul_one_eq]
    push_cast
    rfl
  apply referenceLatticeCarrierDatum_ext
  · exact referenceLatticeRetainedModeSet_smul_one_eq hL.ne' N
  · exact hvol
  · change (((referenceLatticeVolume (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)) : ℝ) : ℂ) ^ 2)⁻¹ =
      ((L : ℂ) ^ 4)⁻¹
    rw [hvol]
    ring
  · intro ω k h h'
    exact referenceLatticePropagatorMultiplier_smul_one_eq hL hB N ω k h h'
  · exact referenceLatticeDifferencePhase_smul_one_eq hL.ne'

/-! ### Every object at `B = L • 1` -/

theorem ReferenceLatticeRetainedMode_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    ReferenceLatticeRetainedMode referenceLatticeHoneycombProfile (L • 1) hB N =
      ReferenceDensityRetainedMode L hL N :=
  congrArg ReferenceLatticeCarrierMode (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeGrassmannAlgebra_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeGrassmannAlgebra referenceLatticeHoneycombProfile (L • 1) hB N =
      referenceDensityGrassmannAlgebra L hL N :=
  congrArg referenceLatticeCarrierAlgebra (referenceLatticeDatum_smul_one_eq hL hB N)

theorem ReferenceLatticeTorusFieldMode_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    ReferenceLatticeTorusFieldMode referenceLatticeHoneycombProfile (L • 1) hB N =
      ReferenceDensityTorusFieldMode L hL N :=
  congrArg ReferenceLatticeCarrierFieldMode (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeModeEnumeration_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeModeEnumeration referenceLatticeHoneycombProfile (L • 1) hB N)
      (referenceDensityModeEnumeration L hL N) :=
  congr_arg_heq referenceLatticeCarrierEnumeration (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeFourierMatrix_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (a : ℤ × ℤ → ℤ × ℤ → ℂ) :
    HEq (referenceLatticeFourierMatrix (χ := referenceLatticeHoneycombProfile) (B := L • 1)
      (hB := hB) (N := N) (fun i j => a i.1 j.1))
      (referenceDensityFourierMatrix (L := L) (hL := hL) (N := N) (fun i j => a i.1 j.1)) :=
  congr_arg_heq
    (fun D => referenceLatticeCarrierFourierMatrix (D := D) (fun i j => a i.1 j.1))
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusCovarianceMatrix_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) :
    HEq (referenceLatticeTorusCovarianceMatrix referenceLatticeHoneycombProfile (L • 1) hB N ω)
      (referenceDensityTorusCovarianceMatrix L hL N ω) :=
  congr_arg_heq (fun D => referenceLatticeCarrierCovarianceMatrix D ω)
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeOrthonormalTorusCovarianceMatrix_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) :
    HEq (referenceLatticeOrthonormalTorusCovarianceMatrix
        referenceLatticeHoneycombProfile (L • 1) hB N ω)
      
      (referenceDensityOrthonormalTorusCovarianceMatrix L hL N ω) :=
  congr_arg_heq (fun D => referenceLatticeCarrierOrthonormalCovarianceMatrix D ω)
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusMultiplicationMatrix_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (aHat : (ℤ × ℤ) → ℂ) :
    HEq (referenceLatticeTorusMultiplicationMatrix
        referenceLatticeHoneycombProfile (L • 1) hB N aHat)
      
      (referenceDensityTorusMultiplicationMatrix L hL N aHat) :=
  congr_arg_heq (fun D => referenceLatticeCarrierMultiplicationMatrix D aHat)
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusChiralPartition_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool)
    (aHat : (ℤ × ℤ) → ℂ) :
    referenceLatticeTorusChiralPartition referenceLatticeHoneycombProfile (L • 1) hB N ω aHat =
      referenceDensityTorusChiralPartition L hL N ω aHat := by
  have h := congrArg (fun D => referenceLatticeCarrierChiralPartition D ω aHat)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusFieldModeEquiv_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeTorusFieldModeEquiv referenceLatticeHoneycombProfile (L • 1) hB N)
      (referenceDensityTorusFieldModeEquiv L hL N) :=
  congr_arg_heq referenceLatticeCarrierFieldModeEquiv (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusDecode_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeTorusDecode referenceLatticeHoneycombProfile (L • 1) hB N)
      (referenceDensityTorusDecode L hL N) :=
  congr_arg_heq referenceLatticeCarrierDecode (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusDensityMatrix_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    HEq (referenceLatticeTorusDensityMatrix referenceLatticeHoneycombProfile (L • 1) hB N ω p)
      (referenceDensityTorusDensityMatrix L hL N ω p) :=
  congr_arg_heq (fun D => referenceLatticeCarrierDensityMatrix D ω p)
    (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusDensityFourier_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    HEq (referenceLatticeTorusDensityFourier referenceLatticeHoneycombProfile (L • 1) hB N ω p)
      (referenceDensityTorusDensityFourier L hL N ω p) := by
  have h := congr_arg_heq (fun D => referenceLatticeCarrierDensityFourier D ω p)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusDensity_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (ω : Bool) (x : ℝ × ℝ) :
    HEq (referenceLatticeTorusDensity referenceLatticeHoneycombProfile (L • 1) hB N ω x)
      (referenceDensityTorusDensity L hL N ω x) := by
  have h := congr_arg_heq (fun D => referenceLatticeCarrierDensity D ω x)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusSourceInsertion_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ)
    (J : ReferenceDensityTorusSource) :
    HEq (referenceLatticeTorusSourceInsertion referenceLatticeHoneycombProfile (L • 1) hB N J)
      (referenceDensityTorusSourceInsertion L hL N J) := by
  have h := congr_arg_heq (fun D => referenceLatticeCarrierSourceInsertion D J)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusDifferenceSet_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    referenceLatticeTorusDifferenceSet referenceLatticeHoneycombProfile (L • 1) hB N =
      referenceDensityTorusDifferenceSet L hL N :=
  congrArg referenceLatticeCarrierDifferenceSet (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusInteraction_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) :
    HEq (referenceLatticeTorusInteraction referenceLatticeHoneycombProfile (L • 1) hB N g vHat)
      (referenceDensityTorusInteraction L hL N g vHat) := by
  have h := congr_arg_heq (fun D => referenceLatticeCarrierInteraction D g vHat)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusInsertion_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    HEq (referenceLatticeTorusInsertion referenceLatticeHoneycombProfile (L • 1) hB N g vHat J)
      (referenceDensityTorusInsertion L hL N g vHat J) := by
  have h := congr_arg_heq (fun D => referenceLatticeCarrierInsertion D g vHat J)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusFullCovariance_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeTorusFullCovariance referenceLatticeHoneycombProfile (L • 1) hB N)
      (referenceDensityTorusFullCovariance L hL N) :=
  congr_arg_heq referenceLatticeCarrierFullCovariance (referenceLatticeDatum_smul_one_eq hL hB N)

theorem referenceLatticeTorusFullKernel_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) :
    HEq (referenceLatticeTorusFullKernel referenceLatticeHoneycombProfile (L • 1) hB N)
      (referenceDensityTorusFullKernel L hL N) := by
  have h := congr_arg_heq referenceLatticeCarrierFullKernel
    (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

theorem referenceLatticeTorusPartition_smul_one_eq {L : ℝ} (hL : 0 < L)
    (hB : (L • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0) (N : ℕ) (g : ℂ)
    (vHat : (ℤ × ℤ) → ℂ) (J : ReferenceDensityTorusSource) :
    referenceLatticeTorusPartition referenceLatticeHoneycombProfile (L • 1) hB N g vHat J =
      referenceDensityTorusPartition L hL N g vHat J := by
  have h := congrArg (fun D => referenceLatticeCarrierPartition D g vHat J)
      (referenceLatticeDatum_smul_one_eq hL hB N)
  exact h

end TiltedIsing.Impl.RG
