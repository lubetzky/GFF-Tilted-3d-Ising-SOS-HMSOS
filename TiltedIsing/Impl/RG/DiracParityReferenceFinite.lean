-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TruncatedExpectationOccurrence
public import TiltedIsing.Impl.RG.DiracParityKernelCoefficients
public import TiltedIsing.Impl.RG.DiracParityBulkGraphs
import Mathlib.Tactic

/-! # Reflection of the actual finite reference interaction

The covariance is constructed from the actual finite sum
of linear infrared shells and the physical site/chirality labels.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann Dimers

/-- The formal logarithmic coefficient is the actual equal-input Berezin
cumulant divided by its factorial. This identifies the two source
coefficient conventions without a new combinatorial definition. -/
theorem diracConnectedCoefficient_eq_cumulant {n d : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (V : GaussianExternalAlgebra n d) (order : ℕ) :
    diracConnectedCoefficient C V order = (Nat.factorial order : ℂ)⁻¹ •
      gaussianCovarianceJointCumulant C (fun _ : Fin order => V) := by
  have hm (S : Finset (Fin order)) : gaussianJointMoment (windowGaussianKernel C.transpose)
      (windowGaussianKernel_det_ne_zero C.transpose)
      (fun _ : Fin order => gaussianOccurrenceLift V) S = externalCovarianceFunctional C (V ^ S.card) := by
    rw [gaussianOccurrenceLift_jointMoment]
    simp
  simp only [diracConnectedCoefficient, gaussianCovarianceJointCumulant, gaussianJointCumulant,
    Fintype.card_fin, hm]

/-- The source finite covariance, diagonal in chirality, in an arbitrary
finite enumeration of the physical site/chirality pairs. -/
@[expose] noncomputable def diracFiniteReferenceCovariance
    {Site : Type*} {n : ℕ} (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (position : Site → ℤ × ℤ) (E : (Site × Fin 2) ≃ Fin n) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if (E.symm i).2 = (E.symm j).2 then diracReferencePropagator D J (E.symm i).2
    (position (E.symm i).1 - position (E.symm j).1) else 0

/-- Actual finite relabeling induced by site reflection. -/
@[expose] def diracFiniteReferenceReflection {Site : Type*} {n : ℕ}
    (E : (Site × Fin 2) ≃ Fin n) (reflect : Equiv.Perm Site) : Fin n → Fin n :=
  fun i => E (reflect (E.symm i).1, (E.symm i).2)

/-- Reflection preserves the actual source Gaussian expectation and every
connected logarithmic coefficient, with the actual ordered `2m`-field parity.
No oddness hypothesis is imposed on a replacement covariance. -/
theorem diracReferenceFinite_reflection
    {Site : Type*} [Fintype Site] {n : ℕ}
    (D : InfraredShellData) (J : Fin 2 → Finset ℕ)
    (position : Site → ℤ × ℤ) (E : (Site × Fin 2) ≃ Fin n)
    (reflect : Equiv.Perm Site) (hposition : ∀ x, position (reflect x) = -position x) :
    let C := diracFiniteReferenceCovariance D J position E
    let r := diracFiniteReferenceReflection E reflect
    (∀ F : Algebra n, gaussianCovarianceFunctional C
      (ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r) F) = gaussianCovarianceFunctional C F) ∧
    (∀ order, ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r)
      (diracConnectedCoefficient C (diracShiftedInteraction (fun x flavor => E (x, flavor))) order) =
        diracConnectedCoefficient C (diracShiftedInteraction (fun x flavor => E (x, flavor))) order) ∧
    (∀ order m s, s.card = 2 * m →
      (monomialBasis n).repr (ExteriorAlgebra.map (gaussianGeneratorMap r r)
        (diracConnectedCoefficient C (diracShiftedInteraction (fun x flavor => E (x, flavor))) order)) s =
        (-1 : ℂ) ^ m * (monomialBasis n).repr
          (diracConnectedCoefficient C (diracShiftedInteraction (fun x flavor => E (x, flavor))) order) s) := by
  intro C r
  have hr (i : Fin n) : position (E.symm (r i)).1 = -position (E.symm i).1 := by
    simp only [r, diracFiniteReferenceReflection, E.symm_apply_apply, hposition]
  have hl (i : Fin n) : (E.symm (r i)).2 = (E.symm i).2 := by
    simp only [r, diracFiniteReferenceReflection, E.symm_apply_apply]
  have hodd : ∀ i j, C (r i) (r j) = -C i j :=
    diracParity_covariance_reflection (fun i => position (E.symm i).1) (fun i => (E.symm i).2)
      r hr hl (diracReferencePropagator D J) (diracReferencePropagator_odd D J)
  have hindex (x : Site) (flavor : Fin 2) : r (E (x, flavor)) = E (reflect x, flavor) := by
    simp only [r, diracFiniteReferenceReflection, E.symm_apply_apply]
  exact ⟨diracParity_gaussian_reflection C r hodd,
    diracParity_finite_connected_quartic C (fun x flavor => E (x, flavor)) r reflect hindex hodd,
    fun order m s hs => diracParity_finite_connected_ordered_kernel C
      (fun x flavor => E (x, flavor)) r reflect hindex hodd order m s hs⟩

end TiltedIsing.Impl.RG
