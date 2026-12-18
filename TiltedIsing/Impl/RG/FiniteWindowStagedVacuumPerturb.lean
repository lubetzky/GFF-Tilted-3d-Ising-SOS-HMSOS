-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumZeroFree
import TiltedIsing.Impl.RG.FiniteWindowStagedVacuumDisc

/-! # Stability of the finite Gaussian vacuum under a direction perturbation -/

public section

open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The finite Gaussian vacuum polynomial is zero-free on a disc
strictly larger than the unit disc, uniformly for small amplitudes of a fixed
direction. The vacuum-log summability is required only at the base point. -/
theorem stagedGaussianVacuum_exists_largerDisc_of_vacuumLog
    {m : ℕ} (C : Fin m → ℂ) (X Y : Alg m) (hX : scalarPart X = 0)
    (hEven : parityMap _ (splitAlg X) = splitAlg X)
    (hVacuum : Summable (fun n => ‖scalarPart (stepLogCoefficient C X n)‖)) :
    ∃ R ρ : ℝ, 1 < R ∧ 0 < ρ ∧
      ∀ z s : ℂ, ‖z‖ ≤ R → ‖s‖ < ρ →
        scalarPart (partialWick C (expTrunc (z • (X + s • Y)))) ≠ 0 := by
  let Z (p : ℂ × ℂ) := scalarPart (partialWick C (expTrunc (p.1 • (X + p.2 • Y))))
  have hZ : Continuous Z := by
    let _ : FiniteDimensional ℂ (Alg m) := Module.Finite.of_basis (basis m)
    let _ : NormedRing (Alg m) := firstSourceFiniteAlgebraNormedRing (Alg m)
    let _ : NormedAlgebra ℂ (Alg m) := firstSourceFiniteAlgebraNormedAlgebra (Alg m)
    let normedAdd : IsTopologicalAddGroup (Alg m) :=
      SeminormedAddCommGroup.toIsTopologicalAddGroup
    let ringTopology : IsTopologicalRing (Alg m) :=
      @NonUnitalSeminormedRing.toIsTopologicalRing (Alg m) inferInstance
    let boundedScalar : IsBoundedSMul ℂ (Alg m) :=
      IsBoundedSMul.of_norm_smul_le (firstSourceFiniteAlgebraNormedAlgebra (Alg m)).norm_smul_le
    let scalarTopology : ContinuousSMul ℂ (Alg m) := IsBoundedSMul.continuousSMul
    have hW : Continuous (partialWick C) := (partialWick C).continuous_of_finiteDimensional
    have hS : Continuous (scalarPart (m := m)) := (scalarPart (m := m)).continuous_of_finiteDimensional
    apply hS.comp (hW.comp ?_)
    unfold expTrunc
    fun_prop
  refine stagedVacuum_exists_larger_zeroFreeDisc_of_unitDisc Z hZ ?_
  intro z hz
  simpa only [Z, zero_smul, add_zero] using
    stagedVacuum_ne_zero_on_unitDisc_of_vacuumLog C hX hEven hVacuum hz

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
