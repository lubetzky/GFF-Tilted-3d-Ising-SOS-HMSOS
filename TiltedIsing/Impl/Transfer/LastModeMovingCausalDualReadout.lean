-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveBareReadout
public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumHistory
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletDualShell
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletActiveBareReadout
import Mathlib.Tactic

/-! # Signed colour transposition through the stopped history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

private theorem scaledRestriction_comp_dual {d m : ℕ} (e : Fin m → Fin d) (t : ℂ) :
    (t • lastModeGridRestriction e).comp (firstBulkDualGeneratorMap d) =
      (firstBulkDualGeneratorMap m).comp (t • lastModeGridRestriction e) := by
  rw [LinearMap.smul_comp, LinearMap.comp_smul, ultravioletRestriction_comp_dual]

private theorem diagonalShellMoment_dual {d m : ℕ}
    (g : Fin d → ℂ) (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (hψ : ψ.comp (firstBulkDualGeneratorMap d) = (firstBulkDualGeneratorMap m).comp ψ)
    (X : Algebra d) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ
        (ExteriorAlgebra.map (firstBulkDualGeneratorMap d) X) =
      ExteriorAlgebra.map (firstBulkDualGeneratorMap m)
        (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X) := by
  have h := lastMode_externalMoment_dual (Matrix.diagonal g)
    (ExteriorAlgebra.map (LinearMap.id.prod ψ) X)
  rw [Matrix.diagonal_transpose] at h
  unfold finiteVolumeShellMoment
  rw [← h, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 3
  apply LinearMap.ext
  intro w
  exact Prod.ext rfl (LinearMap.congr_fun hψ w)

/-- The signed dual used in the ultraviolet chart commutes with every
diagonal stopped shell, its diagonal kinetic subtraction, and the final
two-mode restriction. This preserves the entire unnormalized selected
polynomial, including its scalar coefficient (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedShellHistory_dual {d m : ℕ}
    (g a : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (v : Fin d → ℂ) (e : Fin m → Fin d) (scale : ℂ) (X : Algebra d) (J : ℕ) :
    let dual (n : ℕ) := ExteriorAlgebra.map (firstBulkDualGeneratorMap n)
    let C j := Matrix.diagonal (g j)
    let A j := bilinearForm d (Matrix.diagonal (a j))
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let ψ := scale • lastModeGridRestriction e
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A (dual d X) J) =
      dual m (finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J)) := by
  classical
  intro dual C A f ψ
  have hA (j : ℕ) : dual d (A j) = A j := by
    have he : A j = ∑ i, a j i • pair i i := by
      simp [A, bilinearForm, Matrix.diagonal_apply, ite_smul]
    simp only [he, dual, map_sum, map_smul, firstBulkDualGeneratorMap_pair]
  have hprefix (j : ℕ) :
      witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A (dual d X) j =
        dual d (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X j) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hExp : dual d (IsNilpotent.exp (A j)) = IsNilpotent.exp (A j) := by
        rw [IsNilpotent.map_exp (by exact ⟨_, bilinearForm_pow_eq_zero _⟩) (dual d), hA]
      rw [witnessUnnormalizedShellHistory, witnessUnnormalizedShellHistory, ih, ← hExp, ← map_mul]
      conv_rhs => rw [hExp]
      apply diagonalShellMoment_dual
      change (t j • LinearMap.id).comp (firstBulkDualGeneratorMap d) =
        (firstBulkDualGeneratorMap d).comp (t j • LinearMap.id)
      rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]
  rw [hprefix J]
  exact diagonalShellMoment_dual v ψ (scaledRestriction_comp_dual e scale) _

end TiltedIsing.Impl.Transfer
