-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopSigns
public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopTableEvaluation
import Mathlib.Tactic

/-! # One-plaquette kinetic table in permutation coordinates

The first two slots of a permutation are the retained ordered pair.
The remaining two are the ordered fast pair. Averaging their two
orders independently reproduces the signed displacement table.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private def kineticExternalDisplacement (σ : Equiv.Perm (Fin 4)) : Position :=
  plaquetteOffset (σ 0) - plaquetteOffset (σ 1)

private def kineticFastDisplacement (σ : Equiv.Perm (Fin 4)) : Position :=
  plaquetteOffset (σ 2) - plaquetteOffset (σ 3)

private def kineticPermutationCount (σ : Equiv.Perm (Fin 4)) : ℤ :=
  if (kineticFastDisplacement σ).1 % 2 = (kineticFastDisplacement σ).2 % 2 then 0
  else (Equiv.Perm.sign σ : ℤ) * (kineticExternalDisplacement σ).1 *
    (kineticFastDisplacement σ).1

private theorem kineticPermutationCount_sum :
    (∑ σ : Equiv.Perm (Fin 4), kineticPermutationCount σ) = 8 := by decide

private theorem kineticPermutation_cases (σ : Equiv.Perm (Fin 4)) :
    (kineticExternalDisplacement σ).1 = 0 ∨
      (kineticFastDisplacement σ).1 % 2 = (kineticFastDisplacement σ).2 % 2 ∨
      kineticFastDisplacement σ = e₁ ∨ kineticFastDisplacement σ = -e₁ := by
  let P (σ : Equiv.Perm (Fin 4)) :=
    (kineticExternalDisplacement σ).1 = 0 ∨
      (kineticFastDisplacement σ).1 % 2 = (kineticFastDisplacement σ).2 % 2 ∨
      kineticFastDisplacement σ = e₁ ∨ kineticFastDisplacement σ = -e₁
  exact (show ∀ σ, P σ by decide) σ

private theorem topPhysicalLine_zero_of_same_parity (d : Position)
    (h : d.1 % 2 = d.2 % 2) :
    planeTopPhysicalLine d = 0 := by
  rw [planeTopPhysicalLine_eq_chiral_pair]
  split_ifs <;> first | rfl | omega

private theorem kineticPermutation_term (σ : Equiv.Perm (Fin 4)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((kineticExternalDisplacement σ).1 : ℂ) *
      planeTopPhysicalLine (kineticFastDisplacement σ) =
      (kineticPermutationCount σ : ℂ) * planeTopPhysicalLine e₁ := by
  unfold kineticPermutationCount
  rcases kineticPermutation_cases σ with h | h | h | h
  · simp [h]
  · simp [h, topPhysicalLine_zero_of_same_parity _ h]
  · have hpar : e₁.1 % 2 ≠ e₁.2 % 2 := by decide
    rw [h, ite_eq_right hpar]
    simp [e₁]
  · have hpar : (-e₁).1 % 2 ≠ (-e₁).2 % 2 := by decide
    rw [h, ite_eq_right hpar, planeTopPhysicalLine_neg]
    norm_num [e₁]

/-- The finite kinetic table equals the signed permutation expression
with both two-slot factorials accounted for. -/
theorem topKineticSignTable_eq_permutation_average :
    (1 / (2 * 2) : ℂ) * (∑ σ : Equiv.Perm (Fin 4),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        (((plaquetteOffset (σ 0) - plaquetteOffset (σ 1)).1 : ℤ) : ℂ) *
        planeTopPhysicalLine (plaquetteOffset (σ 2) - plaquetteOffset (σ 3))) =
      (topKineticSignTable.map (fun dc =>
        (dc.2 : ℂ) * planeTopPhysicalLine dc.1)).sum := by
  change (1 / (2 * 2) : ℂ) * (∑ σ : Equiv.Perm (Fin 4),
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((kineticExternalDisplacement σ).1 : ℂ) *
      planeTopPhysicalLine (kineticFastDisplacement σ)) = _
  simp_rw [kineticPermutation_term]
  rw [← Finset.sum_mul, ← Int.cast_sum, kineticPermutationCount_sum,
    topKineticSignTable_eq]
  have h : planeTopPhysicalLine (-1, 0) = -planeTopPhysicalLine e₁ :=
    planeTopPhysicalLine_neg e₁
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Int.cast_neg, Int.cast_one, neg_one_mul, add_zero, h, neg_neg]
  ring

end TiltedIsing.Impl.Reference.GMT17Native
