-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFOrder
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation
import Mathlib.Tactic

/-! # Vacuum and post-integration subtraction at fixed order

Lemma 5.36 [`lem:finite-size-source-kernels`]. The finite BBF polynomial contains
both the vacuum and surviving fields. Vacuum removal and the prescribed
local correction can be performed coefficientwise before any summation
over perturbative orders.
-/

public section
open Classical
namespace TiltedIsing.Impl.RG
open Grassmann

/-- A choice with a retained field has zero vacuum coefficient. -/
theorem finiteVolumeBBFChoicePolynomial_vacuum_eq_zero
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (role : Fin N → FirstTreeFieldRole)
    (h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack)
    (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d)
    (hf : firstTreeRoleCount role .external ≠ 0) :
    grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w e) = 0 := by
  rw [grassmannScalarPart_eq_augmentation]
  change (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ)
    (finiteVolumeBBFChoicePolynomial C a role h b w e) = 0
  dsimp only [finiteVolumeBBFChoicePolynomial]
  rw [map_smul, ExteriorAlgebra.ιMulti_apply, map_list_prod]
  simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
    ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const, List.prod_replicate]
  rw [zero_pow hf, smul_zero]

/-- The vacuum is the sum of precisely the terms with an empty surviving
word. Unbalanced fast selections still have zero weight. -/
theorem finiteVolumeBBFWordPolynomial_vacuum_eq_sum
    {r N m d : ℕ} (C : Matrix (Fin m) (Fin m) ℂ)
    (a : GaussianOccurrenceFamily (Fin (r + 1)) N)
    (black : Fin N → Bool) (b w : Fin N → Fin m) (e : Fin N → GeneratorSpace d) :
    grassmannScalarPart d (finiteVolumeBBFWordPolynomial C a black b w e) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole black S) .external = 0),
        let role := firstTreeChoiceRole black S
        if h : firstTreeRoleCount role .fastWhite = firstTreeRoleCount role .fastBlack then
          grassmannScalarPart d (finiteVolumeBBFChoicePolynomial C a role h b w e)
        else 0 := by
  rw [finiteVolumeBBFWordPolynomial, map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  dsimp only
  by_cases hb : firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack
  · simp only [dite_eq_left hb]
    by_cases hf : firstTreeRoleCount (firstTreeChoiceRole black S) .external = 0
    · rw [ite_eq_left hf]
    · rw [ite_eq_right hf]
      exact finiteVolumeBBFChoicePolynomial_vacuum_eq_zero C a _ hb b w e hf
  · simp only [dite_eq_right hb, map_zero, ite_self]

/-- Replacing the local correction by its sum commutes with every
linear finite shell readout. Each input index contains its own
vacuum coefficient and local polynomial, in the same normalization
as the connected contribution. -/
theorem finiteVolumeBBF_sum_subtraction
    {ι E : Type*} [Fintype ι] [AddCommGroup E] [Module ℂ E] {d : ℕ}
    (read : Algebra d →ₗ[ℂ] E) (term loc : ι → Algebra d) :
    read ((∑ i, term i) - (∑ i, grassmannScalarPart d (term i)) • 1 - ∑ i, loc i) =
      ∑ i, read (term i - grassmannScalarPart d (term i) • 1 - loc i) := by
  rw [Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, map_sum]

end TiltedIsing.Impl.RG
