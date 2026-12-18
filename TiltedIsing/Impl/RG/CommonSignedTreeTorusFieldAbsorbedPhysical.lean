-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalFull
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteVacuum
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVRetainedMoment
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian

/-! # The absorbed first-shell action on the physical Fourier carrier -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

/-- The two physical cutoffs absorb the compensating jet on the entire
outgoing polynomial. The determinant factors and integrated covariance
are the ones for the physical vacuum. The surviving generators carry
the same modewise reciprocals before the outgoing projection. -/
theorem physicalTorusUVFields_eq_absorbed_of_jetFactors
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (j : Fin 2) (hj : ∀ i, physicalTorusUVJetFactor G S O j i ≠ 0) :
    let A := movingNativeChart O
    let D := physicalNativeShellChart A
    let P := G.projection D (if j = 0 then 0 else 1)
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    let jet i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let a i := if i ∈ I then jet i else 0
    let g := physicalTorusUVIntegratedDiagonal G O j
    let den := physicalTorusUVJetFactor G S O j
    let U := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    let Z := physicalTorusOuterUVPolynomial F β ξ hT G S O cut r out E X
    (if j = 0 then U else physicalTorusFirstShellMoment G A v U) =
      (∏ i, den i) • ExteriorAlgebra.map P
        (bilinearExp G.modes (Matrix.diagonal fun i => a i / den i) *
          finiteVolumeShellMoment (Matrix.diagonal fun i => g i / den i) LinearMap.id
            (physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹) Z) := by
  intro A D P q I jet a g den U Z
  let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
  let H := physicalTorusGridMatrix G A 0 (fun _ => (v, 0))
  let K := bilinearExp G.modes (Matrix.diagonal a)
  have hK : ExteriorAlgebra.map (G.projection O 0)
      (bilinearExp G.modes (Matrix.diagonal jet)) = K :=
    map_activeDiagonalExp I jet
  have hU : U = finiteVolumeShellMoment C LinearMap.id (G.projection D 0) (Z * K) := by
    rw [← hK]
    rfl
  have hC : (if j = 0 then C else C + H) = Matrix.diagonal g := by
    by_cases h : j = 0
    · subst j
      rfl
    · rw [ite_eq_right h, show C + H = _ from physicalTorusCorrection_add_firstShell G O v]
      apply congrArg Matrix.diagonal
      funext i
      simp only [g,physicalTorusUVIntegratedDiagonal,h,ite_false]
  have hm : (if j = 0 then U else physicalTorusFirstShellMoment G A v U) =
      finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P (Z * K) := by
    rw [← hC, hU]
    by_cases h : j = 0
    · simp only [h,P,ite_true]
    · simp only [h,P,ite_false]
      exact physicalTorusFirstShellMoment_eq_combinedCorrection G O v (Z * K)
  have hden (i : Fin G.modes) : 1 + g i * a i = den i := by
    by_cases hi : i ∈ I
    · simp only [a,hi,ite_true]
      rfl
    · have hz : g i = 0 := physicalTorusUVIntegratedDiagonal_supported G O j i hi
      change 1 + g i * a i = 1 + g i * jet i
      rw [hz,zero_mul,zero_mul]
  have habs := physicalTorusField_shellMoment_diagonal_absorb g a
    (fun i => hden i ▸ hj i) Z
  have hfun : (fun i => 1 + g i * a i) = den := funext hden
  let absorbed (d : Fin G.modes → ℂ) := (∏ i, d i) •
    (bilinearExp G.modes (Matrix.diagonal fun i => a i / d i) *
      finiteVolumeShellMoment (Matrix.diagonal fun i => g i / d i) LinearMap.id
        (physicalTorusFieldDiagonalScaling fun i => (d i)⁻¹) Z)
  change finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id LinearMap.id (Z * K) =
    absorbed (fun i => 1 + g i * a i) at habs
  rw [hfun] at habs
  rw [hm,shellMoment_project_survivors,habs]
  exact map_smul (ExteriorAlgebra.map P) _ _

end TiltedIsing.Impl.RG.Packet3

