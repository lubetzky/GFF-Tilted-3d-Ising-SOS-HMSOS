-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVRetainedMoment
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVReassembly
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowClauses
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFConnectedHistory
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFResummation

/-! # The retained coordinates of the physical first shell -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Topology

/-- The connected physical first-shell output is the projection of the
vacuum-normalized outer contraction with the compensating quadratic.
The outer scalar cancels in the original field units. The identity
holds on the full exterior algebra, including the two- and four-field
coordinates. -/
theorem physicalTorusFirstShellConnected_eq_projectedOuter_of_vacuum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E) :
    let aug := grassmannScalarPart G.modes
    let Z := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r G.sites E X
    let z := aug Z
    let V := finiteVolumeConnectedInteraction (z⁻¹ • Z)
    let J := physicalTorusOuterUVCompensatingForm G S O
    let A := movingNativeChart O
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
    let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) G.grid (fun w q =>
        ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff A 1 q : ℝ) : ℂ) /
          localDispersion O.shell w q)
    let Y := finiteVolumeShellMoment C LinearMap.id LinearMap.id (IsNilpotent.exp (V + J))
    let M := physicalTorusFirstShellMoment G A v
      (physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E X)
    z ≠ 0 →
    finiteVolumeConnectedInteraction ((aug M)⁻¹ • M) =
      P (finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y)) := by
  intro aug Z z V J A P C Y M hz
  have hM : M = z • P Y := by
    have h := physicalTorusFirstShellMoment_eq_outerConnected_of_vacuum
      F β ξ hT G S O cut r G.sites v E X hz
    exact h.trans (congrArg (z • ·) (shellMoment_project_survivors C
      (G.projection (physicalNativeShellChart A) 1) (IsNilpotent.exp (V + J))))
  have haug : aug M = z * aug Y := by
    rw [hM,map_smul]
    rw [show aug (P Y) = aug Y from grassmannScalarPart_exteriorMap _ _]
    rfl
  rw [haug,hM,smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  rw [← map_smul, finiteVolumeConnectedInteraction_map]

/-- For each retained Fourier coordinate the difference from the sampled
bulk output has the same repeated Taylor readout as the actual projected
defect of `advance`. This uses the source germ of the physical UV vacuum
and retains the outgoing projection on both sides. -/
theorem physicalTorusFirstShell_repeatedCoordinate_eq_projectedDefect_of_uvVacuum
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p)
    (v : ℕ → JetFlowLocalVector) (R : PosWord → Raw)
    (l : ℕ → CoefficientRgEdge → Fin 2 → Fin 2 → ℂ)
    {E : Finset CoefficientRgEdge} (Z : CoefficientRgFiniteSource E → Algebra G.modes)
    (hZ : ∀ᶠ X in 𝓝 0, GrassmannEven (Z X) ∧ grassmannScalarPart G.modes (Z X) ≠ 0)
    (e : E) (I : Finset (Fin (2*G.modes))) :
    let D := physicalKernelChart A false
    let F := physicalKernelGrid G A
    let state := D.generated V v 0
    let U := D.sourceInput state R (l 0)
    let aug := grassmannScalarPart G.modes
    let P := ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) 1)
    let B X := F.bulk 1 (D.step state.1 state.2) +
      F.sourceValue 2 1 E X (orderedField (D.pair state.1) U)
    let incoming X := finiteVolumeConnectedInteraction ((aug (Z X))⁻¹ • Z X)
    let Q X := F.advance D 2 state (v 1) R (l 0) X (F.defects D 2 V v R l X (incoming X) 0)
    let M X := physicalTorusFirstShellMoment G A (v 0) (Z X)
    let C X := finiteVolumeConnectedInteraction ((aug (M X))⁻¹ • M X)
    let word : Fin 2 → E := fun _ => e
    let coord := (monomialBasis G.modes).coord I
    coefficientRgSourceTaylorReadout (fun X => coord (C X - P (B X))) word =
      coefficientRgSourceTaylorReadout (fun X => coord (P (Q X).2.1)) word := by
  intro D F state U aug P B incoming Q M C word coord
  have h : (fun X => coord (C X - P (B X))) =ᶠ[𝓝 0] fun X => coord (P (Q X).2.1) := by
    filter_upwards [hZ] with X hX
    have hC : P (B X + (Q X).2.1) = C X :=
      (physicalTorusRegularShell_of_uvVacuum G A V v R l X (Z X) hX.1 hX.2 2).1
    rw [← hC,map_add,add_sub_cancel_left]
  unfold coefficientRgSourceTaylorReadout
  rw [(h.iteratedFDeriv ℂ 2).eq_of_nhds]

private theorem vacuumNormalizedConnected_exp_mul {n : ℕ} (J Y : Algebra n)
    (hJ : IsNilpotent J) (hJeven : GrassmannEven J) (hY : GrassmannEven Y)
    (haug : grassmannScalarPart n Y ≠ 0) :
    let aug := grassmannScalarPart n
    finiteVolumeConnectedInteraction ((aug (IsNilpotent.exp J * Y))⁻¹ • (IsNilpotent.exp J * Y)) =
      J + finiteVolumeConnectedInteraction ((aug Y)⁻¹ • Y) := by
  let aug := grassmannScalarPart n
  let ν := aug Y
  let Z := ν⁻¹ • Y
  have hZ : aug Z = 1 := by
    change aug (ν⁻¹ • Y) = _
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ haug
  obtain ⟨hnil,hYe⟩ := finiteVolume_exp_connectedInteraction Z (hY.smul _) hZ
  let V := finiteVolumeConnectedInteraction Z
  let e : Algebra n →ₐ[ℂ] ℂ := ExteriorAlgebra.algebraMapInv
  have heq : aug = e.toLinearMap := grassmannScalarPart_eq_augmentation _
  have hJ₀ : e J = 0 := isNilpotent_iff_eq_zero.mp (hJ.map e)
  have haug' : aug (IsNilpotent.exp J * Y) = ν := by
    rw [heq]
    change e (IsNilpotent.exp J * Y) = ν
    rw [map_mul, IsNilpotent.map_exp hJ e, hJ₀, IsNilpotent.exp_zero, one_mul]
    exact congrFun (congrArg DFunLike.coe heq.symm) Y
  have hcomm : Commute J V := hJeven.commute V
  change finiteVolumeConnectedInteraction ((aug (IsNilpotent.exp J * Y))⁻¹ •
    (IsNilpotent.exp J * Y)) = J+V
  rw [haug', ← mul_smul_comm]
  change finiteVolumeConnectedInteraction (IsNilpotent.exp J * Z) = J+V
  rw [← hYe, ← IsNilpotent.exp_add_of_commute hcomm hJ hnil]
  exact finiteVolumeConnectedInteraction_nilpotentExp _ (hcomm.isNilpotent_add hJ hnil)

/-- The residual even quadratic left by absorption is independent of
the source. It therefore drops out of the repeated retained-coordinate
readout, on the same vacuum-normalized germ. -/
theorem physicalTorusField_repeatedLogReadout_exp_mul_of_vacuum {n : ℕ}
    {E : Finset CoefficientRgEdge} (Y : CoefficientRgFiniteSource E → Algebra n)
    (J : Algebra n) (hJ : IsNilpotent J) (hJeven : GrassmannEven J)
    (hY : ∀ᶠ X in 𝓝 0, GrassmannEven (Y X) ∧ grassmannScalarPart n (Y X) ≠ 0)
    (e : E) (I : Finset (Fin (2*n))) :
    let R X := IsNilpotent.exp J * Y X
    let aug := grassmannScalarPart n
    let coord := (monomialBasis n).coord I
    let word : Fin 2 → E := fun _ => e
    coefficientRgSourceTaylorReadout
      (fun X => coord (finiteVolumeConnectedInteraction ((aug (R X))⁻¹ • R X))) word =
    coefficientRgSourceTaylorReadout
      (fun X => coord (finiteVolumeConnectedInteraction ((aug (Y X))⁻¹ • Y X))) word := by
  intro R aug coord word
  let f X := coord (finiteVolumeConnectedInteraction ((aug (Y X))⁻¹ • Y X))
  have h : (fun X => coord (finiteVolumeConnectedInteraction ((aug (R X))⁻¹ • R X))) =ᶠ[𝓝 0]
      (fun X => coord J + f X) := by
    filter_upwards [hY] with X hX
    exact (congrArg coord (vacuumNormalizedConnected_exp_mul J (Y X) hJ hJeven hX.1 hX.2)).trans (map_add _ _ _)
  unfold coefficientRgSourceTaylorReadout
  rw [(h.iteratedFDeriv ℂ 2).eq_of_nhds]
  simp only [iteratedFDeriv_succ_eq_comp_right, fderiv_const_add]
  rfl

end TiltedIsing.Impl.RG.Packet3

