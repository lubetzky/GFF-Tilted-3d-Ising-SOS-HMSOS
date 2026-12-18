-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeBareAction
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! # Bare ordered coefficient of the massless GMT17 plaquette

The zero-momentum projection of a translated plaquette replaces its four
unphased fields by the four ordered constant generators. The phases of
(2.22) remain in the coefficient. This gives the −32 in (6.50). -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TwoBlock
open scoped BigOperators

/-- The four constant fields in the order of (6.22), (6.33). -/
noncomputable def constantSiteVector (x : Position) : TwoBlock.Gen 1 :=
  fun γ => fermiPrefactor γ * fermiPhase γ x

/-- The zero-momentum bare vertex associated with a single plaquette.
The two orientations have the common ordering of (2.52). -/
noncomputable def constantPlaquetteVertex (v : ℝ) (x : Position) : TwoBlock.Alg 1 :=
  (2 * plaquetteActivity v) •
    ExteriorAlgebra.ιMulti ℂ 4 (fun i => constantSiteVector (x + plaquetteOffset i))

/-- Ordered coefficient of the massless bare plaquette on the plane. -/
noncomputable def bareQuarticReadout (v : ℝ) : ℂ :=
  (TwoBlock.basis 1).coord Finset.univ (constantPlaquetteVertex v 0)

theorem fermiPhase_add (γ : Fin 4) (x y : Position) :
    fermiPhase γ (x + y) = fermiPhase γ x * fermiPhase γ y := by
  unfold fermiPhase positionCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

theorem fermiPhase_product (x : Position) : ∏ γ : Fin 4, fermiPhase γ x = 1 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one, fermiPhase, fermiPoint,
    positionCharacter, Matrix.cons_val_zero, Matrix.cons_val_succ]
  rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  convert Complex.exp_int_mul_two_pi_mul_I (x.1 + x.2) using 1
  push_cast
  ring

private theorem bare_corner_matrix :
    (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j) =
      !![1, -Complex.I, Complex.I, 1;
          1, Complex.I, -Complex.I, 1;
          1, -Complex.I, -Complex.I, -1;
          1, Complex.I, Complex.I, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [constantSiteVector, plaquetteOffset, e₁, e₂, fermiPrefactor, fermiPhase, fermiPoint,
      positionCharacter, ← Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_two_pi_mul_I]
  rw [show ((Real.pi : ℂ) + Real.pi) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by ring,
    Complex.exp_two_pi_mul_I]

private theorem bare_corner_det :
    (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j).det = -16 := by
  rw [bare_corner_matrix, Matrix.det_succ_row_zero]
  norm_num [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, Fin.predAbove]
  all_goals ring_nf
  all_goals rw [Complex.I_sq]; norm_num

private theorem bare_plaquette_det (x : Position) :
    (Matrix.of fun i j : Fin 4 => constantSiteVector (x + plaquetteOffset i) j).det = -16 := by
  have h : (Matrix.of fun i j : Fin 4 => constantSiteVector (x + plaquetteOffset i) j) =
      Matrix.of (fun i j => fermiPhase j x *
        (Matrix.of fun i j : Fin 4 => constantSiteVector (plaquetteOffset i) j) i j) := by
    ext i j
    simp only [Matrix.of_apply, constantSiteVector, fermiPhase_add]
    ring
  rw [h, Matrix.det_mul_row, fermiPhase_product, one_mul, bare_corner_det]

private theorem four_field_coord (w : Fin 4 → TwoBlock.Gen 1) :
    (TwoBlock.basis 1).coord Finset.univ (ExteriorAlgebra.ιMulti ℂ 4 w) =
      (Matrix.of fun i j => w i j).det := by
  let E := Pi.basisFun ℂ (Fin 4)
  let F := ((TwoBlock.basis 1).coord Finset.univ).compAlternatingMap
    (ExteriorAlgebra.ιMulti ℂ 4 (M := TwoBlock.Gen 1))
  have hset : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by
    ext i
    fin_cases i <;> simp
  have hF : F E = 1 := by
    dsimp [F]
    rw [hset]
    have hword : ExteriorAlgebra.ιMulti ℂ 4 (⇑E) =
        TwoBlock.basis 1 {0, 1, 2, 3} := by
      rw [TwoBlock.basis_quad (by decide : (0 : Fin 4) < 1)
        (by decide : (1 : Fin 4) < 2) (by decide : (2 : Fin 4) < 3)]
      simp [ExteriorAlgebra.ιMulti_apply, Matrix.vecTail, E, TwoBlock.gen, mul_assoc]
    rw [hword, Module.Basis.coord_apply, Module.Basis.repr_self]
    simp
  have hd := F.eq_smul_basis_det E
  rw [hF, one_smul] at hd
  have htrans : E.toMatrix w = (Matrix.of fun i j => w i j).transpose := by
    ext i j
    simp [E, Module.Basis.toMatrix_apply]
  calc
    _ = F w := rfl
    _ = E.det w := by rw [hd]
    _ = _ := by rw [Module.Basis.det_apply, htrans, Matrix.det_transpose]

/-- The ordered bare coefficient, including both orientations, is v at
every plaquette and hence at the rooted readout. -/
theorem constantPlaquetteVertex_coord (v : ℝ) (x : Position) :
    (TwoBlock.basis 1).coord Finset.univ (constantPlaquetteVertex v x) = (v : ℂ) := by
  rw [constantPlaquetteVertex, map_smul, smul_eq_mul, four_field_coord, bare_plaquette_det,
    plaquetteActivity]
  ring

theorem bareQuarticReadout_eq (v : ℝ) : bareQuarticReadout v = (v : ℂ) :=
  constantPlaquetteVertex_coord v 0

theorem bareQuarticReadout_of_parameter (coupling : ℝ) :
    bareQuarticReadout (bareCoordinate coupling) = -32 * ((Real.exp coupling : ℂ) - 1) := by
  rw [bareQuarticReadout_eq, bareCoordinate]
  push_cast
  ring

end TiltedIsing.Impl.Reference.GMT17Native
