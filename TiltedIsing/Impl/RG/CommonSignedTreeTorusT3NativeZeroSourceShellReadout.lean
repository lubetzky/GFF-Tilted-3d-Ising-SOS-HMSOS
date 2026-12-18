-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingSelectedAbsorption
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes
import all TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import all TiltedIsing.Impl.RG.DiracParityFullQuartic
import TiltedIsing.Impl.RG.DiracParityCovarianceChange

/-! # The signed slow readout across a regular contraction -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

private theorem nativeShellMoment_after_projection {n d : ℕ}
    (I : Finset (Fin n)) (g : Fin n → ℂ) (hg : ∀ i, i ∉ I → g i = 0)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hψ : ψ.comp (finiteVolumeActiveModeProjection I) = ψ) (X : Algebra n) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection I) X) =
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ X := by
  let P := finiteVolumeActiveModeProjection I
  have h : (LinearMap.id.prod ψ).comp P = P.prod ψ := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (LinearMap.congr_fun hψ x)
  rw [finiteVolumeShellMoment, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h]
  exact finiteVolumeShellMoment_diagonal_project_noise I g hg ψ X

private theorem nativeSelectedMoment_rescale {n d : ℕ}
    (B C : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (W : Algebra n)
    (hsplit : B = t ^ 2 • C) :
    ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
      (finiteVolumeShellMoment B LinearMap.id ψ W) =
    finiteVolumeShellMoment C LinearMap.id ψ
      (ExteriorAlgebra.map (diracScalarGeneratorMap t id id) W) := by
  let I : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n := LinearMap.id
  let f : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d := t • LinearMap.id
  let e := diracScalarGeneratorMap (n := n) t id id
  have he : e = t • I := by
    unfold e
    rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  have hf : diracScalarGeneratorMap (n := d) t id id = f := by
    rw [diracScalarGeneratorMap, gaussianGeneratorMap_id]
  have hcomp : (diracJointGeneratorMap (n := n) (d := d) t id id).comp (I.prod ψ) =
      (I.prod ψ).comp e := by
    rw [diracJointGeneratorMap, show diracScalarGeneratorMap (n := n) t id id = t • I from he,
      hf, he]
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (map_smul ψ t x).symm
  rw [hsplit, finiteVolumeShellMoment, finiteVolumeShellMoment,
    ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← hcomp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  simpa only [hf] using (externalCovarianceFunctional_scalar_change
    (t ^ 2 • C) C t rfl
      (ExteriorAlgebra.map (I.prod ψ) W)).symm

/-- The signed regular transition on an integrated and a spectator block.
Absorb the diagonal kinetic term into the slow covariance, split it
using the actual shell covariance, and apply the same outgoing field
change to the spectators. The only scalar is the determinant quotient
on the active integrated modes. The spectator quadratic stays a
polynomial, including at zero eigenvalues. See the proof of Proposition 5.37 [`prop:last-mode-source-formula`]. -/
theorem physicalT3_selectedMoment_regularStep_of_split {n d : ℕ}
    (discarded outgoing : Finset (Fin n))
    (χ μ ν jet g : Fin n → ℂ) (C : Matrix (Fin n) (Fin n) ℂ) (t : ℂ)
    (ψ : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (X : Algebra n)
    (hχ : ∀ i, i ∉ discarded → χ i = 0)
    (hμ : ∀ i, χ i ≠ 0 → μ i ≠ 0) (hν : ∀ i, χ i ≠ 0 → ν i ≠ 0)
    (hjet : ∀ i, μ i - ν i = χ i * jet i)
    (hzero : ∀ i ∈ discarded, χ i = 0 → jet i = 0)
    (hψ : ∀ i ∈ discarded, ψ (blackVector i) = 0 ∧ ψ (whiteVector i) = 0)
    (hg : ∀ i, i ∉ outgoing → g i = 0)
    (hproj : ψ.comp (finiteVolumeActiveModeProjection outgoing) = ψ)
    (hsplit : Matrix.diagonal (fun i => χ i / ν i) = t ^ 2 • (C + Matrix.diagonal g)) :
    let P := finiteVolumeActiveModeProjection outgoing
    let K := bilinearForm n (Matrix.diagonal jet)
    let R := ExteriorAlgebra.map (diracScalarGeneratorMap t id id) (X * IsNilpotent.exp K)
    let Y := finiteVolumeShellMoment C LinearMap.id P R
    ExteriorAlgebra.map (t • LinearMap.id : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d)
        (finiteVolumeShellMoment (Matrix.diagonal fun i => χ i / μ i) LinearMap.id ψ X *
          IsNilpotent.exp (ExteriorAlgebra.map ψ K)) =
      (∏ i, if χ i = 0 then 1 else ν i / μ i) •
        finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ Y := by
  classical
  intro P K R Y
  rw [lastMode_selectedMoment_absorption_of_nonzero discarded χ μ ν jet hχ hμ hν hjet hzero ψ hψ X,
    map_smul]
  congr 1
  rw [nativeSelectedMoment_rescale _ _ t ψ _ hsplit, lastMode_selectedMoment_add_covariance]
  change _ = finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id ψ
    (finiteVolumeShellMoment C LinearMap.id P R)
  have hPmap : finiteVolumeShellMoment C LinearMap.id P R =
      ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id LinearMap.id R) := by
    simpa only [LinearMap.comp_id] using
      (lastMode_selectedMoment_map_retained C LinearMap.id P R).symm
  rw [hPmap, nativeShellMoment_after_projection outgoing g hg ψ hproj]

end TiltedIsing.Impl.RG.Packet3
