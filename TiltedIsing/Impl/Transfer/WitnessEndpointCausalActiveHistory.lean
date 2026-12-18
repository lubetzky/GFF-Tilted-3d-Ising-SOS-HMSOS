-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.WitnessEndpointActualScalarHistory
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingCorrectionGate
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-! # Transport of the actual marked causal history to the active fields -/

public section

namespace TiltedIsing.Impl.Transfer

open Grassmann RG

/-- Restriction to the remaining active modes commutes with the actual
normalized unmarked step and the scalar-free marked step. The marked
numerator uses the same projected denominator as the unmarked history.
The subtracted vacuum is exactly the full shell's scalar increment
(the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_activeCausalStep_of_supportedCovariance {d : ℕ}
    (S T : Finset (Fin d)) (hTS : T ⊆ S) (g : Fin d → ℂ)
    (hg : ∀ i, i ∉ S → g i = 0) (t : ℂ) (X Q : Algebra d) :
    let p := finiteVolumeActiveModeProjection S
    let r := finiteVolumeActiveModeProjection T
    let P := ExteriorAlgebra.map p
    let R := ExteriorAlgebra.map r
    let C := Matrix.diagonal g
    let F := finiteVolumeShellMoment C LinearMap.id (t • LinearMap.id)
    let G := finiteVolumeShellMoment C LinearMap.id (t • r)
    IsUnit (F X) →
    R ((grassmannScalarPart d (F X))⁻¹ • F X) =
      (grassmannScalarPart d (G (P X)))⁻¹ • G (P X) ∧
    R (Ring.inverse (F X) * F (Q * X)) =
      Ring.inverse (G (P X)) * G (P Q * P X) ∧
    grassmannScalarPart d (Ring.inverse (F X) * F (Q * X)) =
      grassmannScalarPart d (Ring.inverse (G (P X)) * G (P Q * P X)) := by
  intro p r P R C F G hunit
  have hmap (Y : Algebra d) : R (F Y) = G (P Y) :=
    projectedShellMoment_eq_of_subset S T hTS g hg t Y
  have hscalar (Y : Algebra d) : grassmannScalarPart d (R Y) = grassmannScalarPart d Y :=
    grassmannScalarPart_exteriorMap r Y
  have hquot : R (Ring.inverse (F X) * F (Q * X)) =
      Ring.inverse (G (P X)) * G (P Q * P X) := by
    rw [map_mul, hunit.map_ringInverse R, hmap X, hmap (Q * X), map_mul]
  refine ⟨?_, hquot, ?_⟩
  · rw [map_smul, ← hscalar (F X), hmap X]
  · rw [← hquot, hscalar]

/-- The activated marked trajectory at each scale is the projection of
the actual scalar-free trajectory. Its outgoing scalar and retained
part can therefore be estimated using active representatives of both
inputs to the shell, with the unmarked and marked inputs from the
same history (the proof of Lemma 5.47 [`lem:one-insertion-rg`]). -/
theorem witnessEndpoint_causalHistory_activeRecursion_of_units {d : ℕ}
    (S : ℕ → Finset (Fin d)) (g : ℕ → Fin d → ℂ) (t : ℕ → ℂ)
    (A : ℕ → Algebra d) (Z₀ Q₀ : Algebra d) (J : ℕ)
    (hS : ∀ j < J, S (j + 1) ⊆ S j)
    (hg : ∀ j < J, ∀ i, i ∉ S j → g j i = 0) :
    let p j := finiteVolumeActiveModeProjection (S j)
    let E j := ExteriorAlgebra.map (p j)
    let C j := Matrix.diagonal (g j)
    let f (j : ℕ) : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t j • LinearMap.id
    let Z := finiteVolumeNormalizedPartitionHistory C (fun _ => LinearMap.id) f A Z₀
    let R := witnessEndpointScalarFreeHistory C (fun _ => LinearMap.id) f A Z₀ Q₀
    let F j := finiteVolumeShellMoment (C j) LinearMap.id (f j)
    let G j := finiteVolumeShellMoment (C j) LinearMap.id (t j • p (j + 1))
    let X j := Z j * IsNilpotent.exp (A j)
    let step j := Ring.inverse (G j (E j (X j))) * G j (E j (R j) * E j (X j))
    (∀ j < J, IsUnit (F j (X j))) →
    (∀ j < J,
      E (j + 1) (Z (j + 1)) =
        (grassmannScalarPart d (G j (E j (X j))))⁻¹ • G j (E j (X j)) ∧
      E (j + 1) (R (j + 1)) = step j - grassmannScalarPart d (step j) • 1) ∧
    grassmannScalarPart d (witnessEndpointShellHistory C (fun _ => LinearMap.id) f A Z₀ Q₀ J) =
      grassmannScalarPart d Q₀ + ∑ j ∈ Finset.range J, grassmannScalarPart d (step j) := by
  intro p E C f Z R F G X step hunit
  let full j := Ring.inverse (F j (X j)) * F j (R j * X j)
  have hstep (j : ℕ) (hj : j < J) := witnessEndpoint_activeCausalStep_of_supportedCovariance
    (S j) (S (j + 1)) (hS j hj) (g j) (hg j hj) (t j) (X j) (R j) (hunit j hj)
  have hfull (j : ℕ) :
      witnessEndpointGaussianStep (C j)
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j)))
        (ExteriorAlgebra.map ((LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d).prod (f j))
          (X j)) (R j) = full j := by
    simp only [full, witnessEndpointGaussianStep, F, finiteVolumeShellMoment, ← map_mul]
  have hs (Y : Algebra d) : (monomialBasis d).coord ∅ Y = grassmannScalarPart d Y := rfl
  constructor
  · intro j hj
    obtain ⟨hz, hq, hv⟩ := hstep j hj
    refine ⟨hz, ?_⟩
    dsimp only [R] at ⊢
    rw [witnessEndpointScalarFreeHistory]
    change E (j + 1) (_ - (monomialBasis d).coord ∅ _ • 1) = _
    rw [hfull j, hs, map_sub, map_smul, map_one]
    exact congrArg₂ (fun u v => u - v • (1 : Algebra d)) hq hv
  · obtain ⟨hread, hzero⟩ := witnessEndpoint_actualHistory_eq_scalarShells_of_units
      C (fun _ => LinearMap.id) f A Z₀ Q₀ J hunit
    change grassmannScalarPart d (R J) = 0 at hzero
    have hone (z : ℂ) : grassmannScalarPart d (z • 1) = z := by
      rw [grassmannScalarPart_eq_augmentation]
      simp
    rw [hread, map_add, hzero, zero_add, hone]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [hs, hfull j]
    exact (hstep j (Finset.mem_range.mp hj)).2.2

end TiltedIsing.Impl.Transfer
