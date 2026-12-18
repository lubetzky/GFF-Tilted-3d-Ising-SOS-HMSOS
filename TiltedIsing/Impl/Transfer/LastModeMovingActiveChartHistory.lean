-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessLastModeVacuumHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import Mathlib.Tactic

/-! # Active-field equality for the stopped moving shell history -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann

/-- A stopped moving shell history depends only on the exponent
restricted to the remaining active fields at each step. The equality
preserves both selected modes and the unnormalized vacuum coefficient.
The first shell can be the bare annulus, with zero correction and
rescaling one (the proof of Proposition 5.37 [`prop:last-mode-source-formula`]). -/
theorem lastMode_selectedShellHistory_eq_of_activeChartReadouts {d n : ℕ}
    (S : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (v : Fin d → ℂ) (ψ : GeneratorSpace d →ₗ[ℂ] GeneratorSpace n)
    (A B : ℕ → Algebra d) (X Y : Algebra d) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0)
    (hv : ∀ i, i ∉ S J → v i = 0)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection (S J)) = ψ)
    (hA : ∀ j < J, IsNilpotent (A j)) (hB : ∀ j < J, IsNilpotent (B j))
    (hcorrection : ∀ j < J, ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j)) (A j) =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j)) (B j))
    (hstart : ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S 0)) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S 0)) Y) :
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X J) =
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ
        (witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B Y J) := by
  intro C f
  let P j := ExteriorAlgebra.map (finiteVolumeActiveModeProjection (S j))
  let U := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f A X
  let V := witnessUnnormalizedShellHistory C (fun _ => LinearMap.id) f B Y
  have hprefix (j : ℕ) (hj : j ≤ J) : P j (U j) = P j (V j) := by
    induction j with
    | zero => exact hstart
    | succ j ih =>
      have hj' := Nat.lt_of_succ_le hj
      change P (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
          (U j * IsNilpotent.exp (A j))) =
        P (j + 1) (finiteVolumeShellMoment (C j) LinearMap.id (f j)
          (V j * IsNilpotent.exp (B j)))
      dsimp only [P, C, f]
      rw [projectedShellMoment_eq_of_subset _ _ (hS j hj') _ (hg j hj'),
        projectedShellMoment_eq_of_subset _ _ (hS j hj') _ (hg j hj'),
        map_mul, map_mul, IsNilpotent.map_exp (hA j hj'), IsNilpotent.map_exp (hB j hj'),
        hcorrection j hj', ih hj'.le]
  have hterminal (Z : Algebra d) :
      finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ Z =
        finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (P J Z) := by
    let p := finiteVolumeActiveModeProjection (S J)
    change _ = finiteVolumeShellMoment _ _ _ (ExteriorAlgebra.map p Z)
    rw [← finiteVolumeShellMoment_diagonal_project_noise (S J) v hv,
      ← finiteVolumeShellMoment_diagonal_project_noise (S J) v hv ψ (ExteriorAlgebra.map p Z),
      ← finiteVolumeShellMoment_restrict, hψ]
    have hp : p.comp p = p := finiteVolumeActiveModeProjection_comp (S J) (S J) (fun _ h => h)
    rw [hp]
  change finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (U J) =
    finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ (V J)
  exact (hterminal (U J)).trans
    ((congrArg (finiteVolumeShellMoment (Matrix.diagonal v) LinearMap.id ψ)
      (hprefix J le_rfl)).trans (hterminal (V J)).symm)

end TiltedIsing.Impl.Transfer
