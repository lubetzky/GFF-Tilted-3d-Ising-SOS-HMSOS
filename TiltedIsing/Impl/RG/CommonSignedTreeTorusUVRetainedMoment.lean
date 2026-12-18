-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterEndpoint
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini

/-! # Effective physical UV integration with the retained fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

private theorem shellMoment_after_projection {n d : ℕ}
    (I : Finset (Fin n)) (g : Fin n → ℂ) (hg : ∀ i, i ∉ I → g i = 0)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d)
    (hP : P.comp (finiteVolumeActiveModeProjection I) = P) (X : Algebra n) :
    finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P
      (ExteriorAlgebra.map (finiteVolumeActiveModeProjection I) X) =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P X := by
  let Q := finiteVolumeActiveModeProjection I
  have h : (LinearMap.id.prod P).comp Q = Q.prod P := by
    apply LinearMap.ext
    intro x
    exact Prod.ext rfl (LinearMap.congr_fun hP x)
  rw [finiteVolumeShellMoment, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, h]
  exact finiteVolumeShellMoment_diagonal_project_noise I g hg P X

/-- Splitting off the first shell from the UV correction keeps the
entire retained polynomial. The intermediate native projection drops
only modes that occur in neither the following covariance nor the
outgoing field map. §5.4.1 [`sec:infrared-scales`]; Lemma 5.27 [`lem:moving-first-integration`]. -/
theorem physicalTorusFirstShellMoment_eq_combinedCorrection {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) (X : Algebra G.modes) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
    let H := physicalTorusGridMatrix G A 0 (fun _ => (v, 0))
    physicalTorusFirstShellMoment G A v
      (finiteVolumeShellMoment C LinearMap.id (G.projection D 0) X) =
      finiteVolumeShellMoment (C + H) LinearMap.id (G.projection D 1) X := by
  intro A D C H
  let g i := H i i
  have hH : H = Matrix.diagonal g := by
    dsimp only [H, g]
    rw [physicalTorusGridMatrix_eq_grid]
    simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
    (G.flavorTwist D) ∘ G.grid
  let I := coefficientRgRetainedCutoffModes D 0 q
  have hg : ∀ i, i ∉ I → g i = 0 :=
    physicalTorusFirstShell_supported_on_nativeModes G A v
  have hP : (G.projection D 1).comp (finiteVolumeActiveModeProjection I) = G.projection D 1 :=
    finiteVolumeActiveModeProjection_comp _ _ (coefficientRgRetainedCutoffModes_succ_subset D 0 q)
  have hmap : (LinearMap.id : GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes).prod
      (G.projection D 0) = (LinearMap.id.prodMap (G.projection D 0)).comp
        (LinearMap.id.prod LinearMap.id) := rfl
  have hs : finiteVolumeShellMoment C LinearMap.id (G.projection D 0) X =
      ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
        (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
    unfold finiteVolumeShellMoment
    rw [hmap, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    exact externalCovarianceFunctional_naturality_of_invariant C LinearMap.id
      (G.projection D 0) (by simp) _
  change finiteVolumeShellMoment H LinearMap.id (G.projection D 1)
    (finiteVolumeShellMoment C LinearMap.id (G.projection D 0) X) = _
  rw [hs, hH, shellMoment_after_projection I g hg _ hP, ← lastMode_selectedMoment_add_covariance]

/-- On the actual shifted grid the normalized outer connected UV
action with its quadratic compensation gives the first regular shell
with the same outer vacuum prefactor. Every retained coordinate is
an identity in the original exterior algebra. -/
theorem physicalTorusFirstShellMoment_eq_outerConnected_of_vacuum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    let Z := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X
    let z := grassmannScalarPart G.modes Z
    let V := finiteVolumeConnectedInteraction (z⁻¹ • Z)
    let J := physicalTorusOuterUVCompensatingForm G S O
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let Γ := torusFirstStepModePeriodLattice T
    let C := finiteVolumeBBFGridCovariance Γ (G.flavorTwist O) G.grid (fun w q =>
      ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff A 1 q : ℝ) : ℂ) /
        localDispersion O.shell w q)
    z ≠ 0 →
      physicalTorusFirstShellMoment G A v
          (physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X) =
        z • finiteVolumeShellMoment C LinearMap.id (G.projection D 1) (IsNilpotent.exp (V + J)) := by
  intro Z z V J A D Γ C hz
  rw [(physicalTorusUVPolynomial_eq_outerConnected_of_vacuum F β ξ hT G S O cut r out E X hz).2]
  change finiteVolumeShellMoment _ LinearMap.id _
    (z • finiteVolumeShellMoment _ LinearMap.id _ (IsNilpotent.exp (V + J))) = _
  simp only [finiteVolumeShellMoment, map_smul]
  congr 1
  exact (physicalTorusFirstShellMoment_eq_combinedCorrection G O v (IsNilpotent.exp (V + J))).trans
    (congrArg (fun K => finiteVolumeShellMoment K LinearMap.id (G.projection D 1)
      (IsNilpotent.exp (V + J))) (physicalTorusCorrection_add_firstShell G O v))

end TiltedIsing.Impl.RG.Packet3

