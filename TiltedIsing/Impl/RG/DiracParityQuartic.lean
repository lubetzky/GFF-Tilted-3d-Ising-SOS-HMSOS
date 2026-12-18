-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DiracParityConnected
import Mathlib.Tactic

/-! # Reflection of the source's shifted quartic interaction

The fields below are the actual sums of integrated and external
generators, so the quartic interaction is `V(ψ+ξ)`.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- The black field `ψ_b(i)+ξ_b(i)` in the joint exterior algebra. -/
@[expose] noncomputable def diracShiftedBlack {n : ℕ} (i : Fin n) :
    GaussianExternalAlgebra n n :=
  ExteriorAlgebra.ι ℂ (blackVector i, blackVector i)

/-- The white field `ψ_w(i)+ξ_w(i)` in the joint exterior algebra. -/
@[expose] noncomputable def diracShiftedWhite {n : ℕ} (i : Fin n) :
    GaussianExternalAlgebra n n :=
  ExteriorAlgebra.ι ℂ (whiteVector i, whiteVector i)

theorem diracShiftedBlack_reflection {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r r) (diracShiftedBlack i) =
      Complex.I • diracShiftedBlack (r i) := by
  have hh : diracJointGeneratorMap Complex.I r r (blackVector i, blackVector i) =
      Complex.I • (blackVector (r i), blackVector (r i)) := by
    simp [diracJointGeneratorMap, diracScalarGeneratorMap]
  simp only [diracShiftedBlack, ExteriorAlgebra.map_apply_ι, hh, map_smul]

theorem diracShiftedWhite_reflection {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r r) (diracShiftedWhite i) =
      Complex.I • diracShiftedWhite (r i) := by
  have hh : diracJointGeneratorMap Complex.I r r (whiteVector i, whiteVector i) =
      Complex.I • (whiteVector (r i), whiteVector (r i)) := by
    simp [diracJointGeneratorMap, diracScalarGeneratorMap]
  simp only [diracShiftedWhite, ExteriorAlgebra.map_apply_ι, hh, map_smul]

/-- The source quartic, in its prescribed black/white/flavor order. -/
@[expose] noncomputable def diracShiftedQuartic {n : ℕ} (plus minus : Fin n) :
    GaussianExternalAlgebra n n :=
  diracShiftedBlack plus * diracShiftedWhite plus *
    diracShiftedBlack minus * diracShiftedWhite minus

theorem diracShiftedQuartic_reflection {n : ℕ} (r : Fin n → Fin n) (i j : Fin n) :
    ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r r) (diracShiftedQuartic i j) =
      diracShiftedQuartic (r i) (r j) := by
  simp only [diracShiftedQuartic, map_mul, diracShiftedBlack_reflection,
    diracShiftedWhite_reflection, smul_mul_smul_comm]
  have hh : (Complex.I * Complex.I * Complex.I * Complex.I : ℂ) = 1 := by norm_num
  rw [hh, one_smul]

/-- The finite-volume quartic interaction without its formal scalar
coupling. `index x 0` and `index x 1` are the two Fermi flavors at `x`.
-/
@[expose] noncomputable def diracShiftedInteraction {n : ℕ} {Site : Type*} [Fintype Site]
    (index : Site → Fin 2 → Fin n) : GaussianExternalAlgebra n n :=
  ∑ x, diracShiftedQuartic (index x 0) (index x 1)

/-- Reflection permutes the finite spatial sum of the actual quartic
vertices, with the source factor `i⁴=1` derived above. -/
theorem diracShiftedInteraction_reflection {n : ℕ} {Site : Type*} [Fintype Site]
    (index : Site → Fin 2 → Fin n) (r : Fin n → Fin n) (reflect : Equiv.Perm Site)
    (hindex : ∀ x flavor, r (index x flavor) = index (reflect x) flavor) :
    ExteriorAlgebra.map (diracJointGeneratorMap Complex.I r r)
      (diracShiftedInteraction index) = diracShiftedInteraction index := by
  simp only [diracShiftedInteraction, map_sum, diracShiftedQuartic_reflection, hindex]
  exact Equiv.sum_comp reflect (fun x => diracShiftedQuartic (index x 0) (index x 1))

/-- Finite-volume, all-order reflection invariance for the actual source
quartic interaction. Every coefficient uses the actual Berezin moments.
-/
theorem diracParity_finite_connected_quartic {n : ℕ} {Site : Type*} [Fintype Site]
    (C : Matrix (Fin n) (Fin n) ℂ) (index : Site → Fin 2 → Fin n)
    (r : Fin n → Fin n) (reflect : Equiv.Perm Site)
    (hindex : ∀ x flavor, r (index x flavor) = index (reflect x) flavor)
    (hodd : ∀ i j, C (r i) (r j) = -C i j) (order : ℕ) :
    ExteriorAlgebra.map (diracScalarGeneratorMap Complex.I r r)
      (diracConnectedCoefficient C (diracShiftedInteraction index) order) =
      diracConnectedCoefficient C (diracShiftedInteraction index) order :=
  diracParity_connected_reflection C r r hodd _
    (diracShiftedInteraction_reflection index r reflect hindex) order

end TiltedIsing.Impl.RG
