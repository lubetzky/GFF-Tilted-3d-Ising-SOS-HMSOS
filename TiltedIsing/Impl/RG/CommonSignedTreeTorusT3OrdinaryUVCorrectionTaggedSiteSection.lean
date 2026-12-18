-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionTaggedQuarticSection
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldAbsorbedReadout
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldDiagonalModeProduct
import TiltedIsing.Impl.RG.DiracParityFlavorExchange
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeActiveModes

/-! # Physical torus site coordinates of the tagged quartic section -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)

private theorem scaling_commutes_activeProjection {m : ℕ} (a : Fin m → ℂ)
    (U : Finset (Fin m)) :
    (physicalTorusFieldDiagonalScaling a).comp (finiteVolumeActiveModeProjection U) =
      (finiteVolumeActiveModeProjection U).comp (physicalTorusFieldDiagonalScaling a) := by
  apply diracGenerator_linear_ext
  · intro i
    by_cases hi : i ∈ U <;>
      simp [physicalTorusFieldDiagonalScaling_black, hi]
  · intro i
    by_cases hi : i ∈ U <;>
      simp [physicalTorusFieldDiagonalScaling_white, hi]

private theorem reciprocalDiagonal {m : ℕ} (a : Fin m → ℂ) (ha : ∀ i, a i ≠ 0) :
    (Matrix.diagonal a)⁻¹ = Matrix.diagonal (fun i => (a i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  exact mul_inv_cancel₀ (ha i)

private theorem absorbedDiagonalSection {n m d : ℕ}
    (fast : Matrix (Fin n) (Fin n) ℂ) (c a : Fin m → ℂ) (z : ℂ)
    (B W : Fin n → Fin m → ℂ) (X : Algebra n)
    (outer : Finset (Fin m)) (retained : GeneratorSpace m →ₗ[ℂ] GeneratorSpace d)
    (den : Fin m → ℂ) (hdenEq : ∀ i, den i = 1 + c i * (z * a i))
    (hden : ∀ i, den i ≠ 0) :
    physicalT3AbsorbedSectionMoment fast (Matrix.diagonal c)
      (z • Matrix.diagonal a) B W (retained.comp (finiteVolumeActiveModeProjection outer)) X =
      finiteVolumeShellMoment
        (fast + Matrix.of (fun i k =>
          ∑ u, ∑ v, B i u * Matrix.diagonal (fun i => c i / den i) u v * W k v))
        LinearMap.id
        (retained.comp (((physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹).comp
          (finiteVolumeActiveModeProjection outer)).comp (firstStepGaussianLinearGeneratorMap B W))) X := by
  have hJ : z • Matrix.diagonal a = Matrix.diagonal (fun i => z * a i) := by
    rw [← Matrix.diagonal_smul]
    rfl
  have hdenL : 1 + (z • Matrix.diagonal a).transpose * Matrix.diagonal c =
      Matrix.diagonal den := by
    rw [hJ, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i => by
      rw [hdenEq, mul_comm (z * a i)])
  have hdenR : 1 + Matrix.diagonal c * (z • Matrix.diagonal a).transpose =
      Matrix.diagonal den := by
    rw [hJ, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one, Matrix.diagonal_add]
    exact congrArg Matrix.diagonal (funext fun i => (hdenEq i).symm)
  have hK : Matrix.diagonal c * (1 + (z • Matrix.diagonal a).transpose * Matrix.diagonal c)⁻¹ =
      Matrix.diagonal (fun i => c i / den i) := by
    rw [hdenL, reciprocalDiagonal den hden, Matrix.diagonal_mul_diagonal]
    simp only [div_eq_mul_inv]
  have hscale := reciprocalDiagonal den hden
  have hR : firstStepGaussianLinearGeneratorMap
        (fun i k => (Matrix.diagonal (fun i => (den i)⁻¹)) i k)
        (fun i k => (Matrix.diagonal (fun i => (den i)⁻¹)) i k) =
      physicalTorusFieldDiagonalScaling (fun i => (den i)⁻¹) := by
    simp only [physicalTorusFieldDiagonalScaling, Matrix.diagonal_apply]
  have hc : (finiteVolumeActiveModeProjection outer).comp
        (physicalTorusFieldDiagonalScaling (fun i => (den i)⁻¹)) =
      (physicalTorusFieldDiagonalScaling (fun i => (den i)⁻¹)).comp
        (finiteVolumeActiveModeProjection outer) :=
    (scaling_commutes_activeProjection _ _).symm
  unfold physicalT3AbsorbedSectionMoment
  dsimp only
  rw [hK, hdenR, hdenL, Matrix.diagonal_transpose, hscale, hR,
    LinearMap.comp_assoc _ _ retained, hc]
  simp only [LinearMap.comp_assoc]

/-- Multiplying the physical compensating jet by a tag leaves the covariance
correction and both emission factors in the same sampled mode units. This
gives the two inputs of the absorbed finite-section moment on the actual
torus patch. The projectors remain in their original physical order. -/
theorem physicalT3_taggedSiteSection_moment_eq_of_modeDenominators
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (j : Fin 2) (z : ℂ) (X : Algebra (Fintype.card Q[T])) :
    let c := physicalTorusUVIntegratedDiagonal G O j
    let a i := witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
      (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let A := movingNativeChart O
    let outer := G.projection O 0
    let retained := G.projection (physicalNativeShellChart A) (if j = 0 then 0 else 1)
    let lift := physicalTorusUVSiteLift cut G.twist r out
    let f := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid A.shell.p)
    let colour := torusFirstStepGeneratorColorEquiv G.modes
    let B i := (colour (f (lift (blackVector i)))).1
    let W i := (colour (f (lift (whiteVector i)))).2
    let fast := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let den i := 1 + c i * (z * a i)
    let site := fast + Matrix.of (fun i k =>
      ∑ u, ∑ v, B i u * Matrix.diagonal (fun i => c i / den i) u v * W k v)
    let receive := retained.comp
      (((physicalTorusFieldDiagonalScaling fun i => (den i)⁻¹).comp outer).comp (f.comp lift))
    (∀ i, den i ≠ 0) →
      physicalT3AbsorbedSectionMoment fast (Matrix.diagonal c)
        (z • Matrix.diagonal a) B W (retained.comp outer) X =
        finiteVolumeShellMoment site LinearMap.id receive X := by
  intro c a A outer retained lift f colour B W fast den site receive hden
  have hlift : firstStepGaussianLinearGeneratorMap B W = f.comp lift :=
    (physicalTorusUVSiteSlow_eq_colourMap G cut r out A.shell.p).symm
  have hsection :=
    absorbedDiagonalSection fast c a z B W X (coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid)) retained den (fun _ => rfl) hden
  rw [hlift] at hsection
  exact hsection

end TiltedIsing.Impl.RG.Packet3

