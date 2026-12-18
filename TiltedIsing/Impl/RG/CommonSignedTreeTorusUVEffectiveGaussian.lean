-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVGaussian
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVVacuum
import TiltedIsing.Impl.Transfer.LastModeMovingSpectatorFubini
import TiltedIsing.Impl.RG.CoefficientRgSampledMatchedCutoffModes
import TiltedIsing.Impl.RG.ReferenceUVExternalGaussianFubini
import Mathlib.Tactic

/-! # Effective Gaussian covariances of the two physical torus vacua -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51
open scoped Classical

private theorem shellMoment_project_survivors {n m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (X : Algebra n) :
    finiteVolumeShellMoment C LinearMap.id P X =
      ExteriorAlgebra.map P (finiteVolumeShellMoment C LinearMap.id LinearMap.id X) := by
  unfold finiteVolumeShellMoment
  have h : (LinearMap.id : GeneratorSpace n →ₗ[ℂ] _).prod P =
      (LinearMap.id.prodMap P).comp (LinearMap.id.prod LinearMap.id) := rfl
  rw [h, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact referenceUV_gaussianWithSurvivors_map C P _

private theorem scalarShellMoment_add {n : ℕ}
    (C₁ C₂ : Matrix (Fin n) (Fin n) ℂ) (X : Algebra n) :
    gaussianCovarianceFunctional C₂ (finiteVolumeShellMoment C₁ LinearMap.id LinearMap.id X) =
      gaussianCovarianceFunctional (C₁ + C₂) X := by
  have h := congrArg (grassmannScalarPart n)
    (lastMode_selectedMoment_add_covariance C₁ C₂ LinearMap.id X)
  simp only [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply] at h
  exact h.symm

/-- The vacuum of the second Gaussian contraction is unchanged by the
intermediate survivor projection when the second covariance is supported
on those survivors. The outgoing projection plays no role in the vacuum.
This permits combining the two diagonal covariances before taking the
vacuum coordinate, even when either has terminal zero rows. -/
theorem physicalTorusProjectedShells_scalar {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (g : Fin n → ℂ) (I : Finset (Fin n))
    (hg : ∀ i, i ∉ I → g i = 0)
    (P : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n) (X : Algebra n) :
    grassmannScalarPart n (finiteVolumeShellMoment (Matrix.diagonal g) LinearMap.id P
      (finiteVolumeShellMoment C LinearMap.id (finiteVolumeActiveModeProjection I) X)) =
        gaussianCovarianceFunctional (C + Matrix.diagonal g) X := by
  rw [physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply,
    shellMoment_project_survivors C (finiteVolumeActiveModeProjection I),
    finiteVolumeActiveModeProjection_diagonal I g hg, scalarShellMoment_add]

/-- On modes absent from the exact native low-pass the first native
shell multiplier vanishes, including boundary modes. -/
theorem physicalTorusFirstShell_supported_on_nativeModes {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (v : JetFlowLocalVector) :
    let D := physicalNativeShellChart A
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid
    let I := coefficientRgRetainedCutoffModes D 0 q
    ∀ i, i ∉ I → physicalTorusGridMatrix G A 0 (fun _ => (v, 0)) i i = 0 := by
  intro D q I i hi
  have h₀ : adaptedInfraredCutoff D 0 (q i) = 0 := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have h₁ : adaptedInfraredCutoff D 1 (q i) = 0 := by
    by_contra h
    exact hi (coefficientRgRetainedCutoffModes_succ_subset D 0 q
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  rw [physicalTorusGridMatrix_eq_grid]
  simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
  change criticalComplexShells D (physicalShellRatio (fun _ : Fin 1 => (v, 0))) false 0
    (G.grid i).1 (q i) = 0
  simp [criticalComplexShells, jetWickAdaptedRunningMultiplier, adaptedInfraredShellCutoff, h₀, h₁]

/-- Before quadratic absorption the two model vacua integrate the
outer-to-native covariance, or that covariance plus the first shell,
against the very same compensated outer polynomial. -/
theorem physicalTorusUVVacuumFunctionals_eq_gaussian
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (j : Fin 2)
    (X : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
    let P := G.projection O 0
    let J := Matrix.diagonal fun i =>
      witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let Y := ExteriorAlgebra.map (P.comp ((firstBulkDualGeneratorMap G.modes).comp φ))
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member G.twist) X)
    let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
      (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
    let H := physicalTorusGridMatrix G (movingNativeChart O) 0 (fun _ => (v, 0))
    physicalTorusUVVacuumFunctionals G S O cut r out v j X =
      gaussianCovarianceFunctional (if j = 0 then C else C + H)
        (Y * ExteriorAlgebra.map P (bilinearExp G.modes J)) := by
  intro D φ P J Y C H
  let Z := Y * ExteriorAlgebra.map P (bilinearExp G.modes J)
  let U := finiteVolumeShellMoment C LinearMap.id (G.projection D 0) Z
  have h : physicalTorusUVVacuumFunctionals G S O cut r out v j X =
      grassmannScalarPart G.modes
        (if j = 0 then U else physicalTorusFirstShellMoment G (movingNativeChart O) v U) := by
    by_cases hj : j = 0 <;>
      simp only [physicalTorusUVVacuumFunctionals, hj, ite_true, ite_false,
        LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.mulRight_apply,
        AlgHom.toLinearMap_apply] <;> rfl
  rw [h]
  split
  · rw [show U = finiteVolumeShellMoment C LinearMap.id (G.projection D 0) Z from rfl,
      physicalTorusShellMoment_scalar, ExteriorAlgebra.map_id, AlgHom.id_apply]
  · let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T)
        (G.flavorTwist D) ∘ G.grid
    let g i := H i i
    have hH : H = Matrix.diagonal g := by
      dsimp only [H, g]
      rw [physicalTorusGridMatrix_eq_grid]
      simp only [finiteVolumeBBFGridCovariance, Matrix.diagonal_apply_eq]
    change grassmannScalarPart G.modes (finiteVolumeShellMoment H LinearMap.id
      (G.projection D 1) U) = _
    rw [hH]
    exact physicalTorusProjectedShells_scalar C g (coefficientRgRetainedCutoffModes D 0 q)
      (physicalTorusFirstShell_supported_on_nativeModes G (movingNativeChart O) v)
      (G.projection D 1) Z

/-- The scalar covariance integrates down to native cutoff zero or one,
on the same shifted grid in both cases. -/
@[expose] noncomputable def physicalTorusUVIntegratedDiagonal
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) (i : Fin G.modes) : ℂ :=
  let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) (G.grid i)
  let k := if j = 0 then 0 else 1
  ((adaptedInfraredCutoff O 0 q - nativeAdaptedInfraredCutoff (movingNativeChart O) k q : ℝ) : ℂ) /
    localDispersion O.shell (G.grid i).1 q

private theorem physicalTorusUVIntegratedDiagonal_supported
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData) (j : Fin 2) :
    let q := finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid
    let I := coefficientRgRetainedCutoffModes O 0 q
    ∀ i, i ∉ I → physicalTorusUVIntegratedDiagonal G O j i = 0 := by
  intro q I i hi
  have ho : adaptedInfraredCutoff O 0 (q i) = 0 := by
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hn : nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (q i) = 0 := by
    by_contra h
    exact zero_ne_one (ho.symm.trans (movingNativeChart_outer_plateau O _ _ h))
  change ((adaptedInfraredCutoff O 0 (q i) -
    nativeAdaptedInfraredCutoff (movingNativeChart O) (if j = 0 then 0 else 1) (q i) : ℝ) : ℂ) /
    localDispersion O.shell (G.grid i).1 (q i) = 0
  rw [ho, hn, sub_self, Complex.ofReal_zero, zero_div]

private theorem map_activeDiagonalExp {n : ℕ} (I : Finset (Fin n)) (a : Fin n → ℂ) :
    ExteriorAlgebra.map (finiteVolumeActiveModeProjection I) (bilinearExp n (Matrix.diagonal a)) =
      bilinearExp n (Matrix.diagonal fun i => if i ∈ I then a i else 0) := by
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
  have h : P (bilinearForm n (Matrix.diagonal a)) =
      bilinearForm n (Matrix.diagonal fun i => if i ∈ I then a i else 0) := by
    simp only [bilinearForm, Matrix.diagonal_apply, ite_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro i _
    change a i • (ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
      (ExteriorAlgebra.ι ℂ (blackVector i) * ExteriorAlgebra.ι ℂ (whiteVector i))) = _
    by_cases hi : i ∈ I
    · simp only [map_mul, ExteriorAlgebra.map_apply_ι, finiteVolumeActiveModeProjection_black,
        finiteVolumeActiveModeProjection_white, hi, ite_true]
      rfl
    · simp [hi]
  simp only [bilinearExp, finiteExp, map_sum, map_smul, map_pow,
    show ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
      (bilinearForm n (Matrix.diagonal a)) = _ from h]

private theorem physicalTorusAbsorb_fullDiagonal_of_ne_zero {n : ℕ}
    (g a : Fin n → ℂ) (hg : ∀ i, 1 + g i * a i ≠ 0) (X : Algebra n) :
    gaussianCovarianceFunctional (Matrix.diagonal g) (X * bilinearExp n (Matrix.diagonal a)) =
      (∏ i, (1 + g i * a i)) *
        gaussianCovarianceFunctional (Matrix.diagonal fun i => g i / (1 + g i * a i)) X := by
  let I := Finset.univ.filter fun i => g i ≠ 0
  let P := ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
  let B := gaussianCovarianceFunctional (Matrix.diagonal g)
  let K := bilinearExp n (Matrix.diagonal a)
  have hI : ∀ i, i ∉ I → g i = 0 := by
    intro i hi
    by_contra h
    exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hz (Y : Algebra n) : B (P Y) = B Y :=
    finiteVolumeActiveModeProjection_diagonal I g hI Y
  let J := bilinearExp n (movingSlowJetKernel (fun i => if g i = 0 then 0 else a i))
  have hJ : P K = J := by
    rw [show P K = _ from map_activeDiagonalExp I a]
    congr 2
    funext i
    by_cases hi : g i = 0 <;> simp [I, hi]
  have hfix : P J = J := by
    change ExteriorAlgebra.map (finiteVolumeActiveModeProjection I)
      (bilinearExp n (Matrix.diagonal fun i => if g i = 0 then 0 else a i)) = _
    rw [map_activeDiagonalExp]
    congr 2
    funext i
    by_cases hi : g i = 0 <;> simp [I, hi]
  change B (X * K) = _
  rw [← hz (X * K), map_mul, hJ, ← hfix, ← map_mul, hz]
  exact physicalTorusDiagonalGaussian_absorb_of_ne_zero g a hg X

/-- Absorb the compensating jet for each of the two physical vacua.
The determinant is factored on the actual shifted grid. The remaining
normalized fast and slow Gaussian functional acts on the original
insertion, with the effective slow diagonal divided by the same
modewise factors. Terminal zero rows contribute a factor of one. -/
theorem physicalTorusUVVacuumFunctionals_eq_absorbed_of_ne_zero
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (j : Fin 2)
    (X : GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d) :
    let D := physicalNativeShellChart (movingNativeChart O)
    let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
      (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
    let a := fun i : Fin G.modes =>
      witnessMovingCompensatingJet (sourceFastSetup S.family S.member)
        (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
    let g := physicalTorusUVIntegratedDiagonal G O j
    let den i := 1 + g i * a i
    let Y := ExteriorAlgebra.map ((firstBulkDualGeneratorMap G.modes).comp φ)
      (externalCovarianceFunctional (witnessMovingPhysicalSiteCovariance T S.family S.member G.twist) X)
    (∀ i, den i ≠ 0) →
    physicalTorusUVVacuumFunctionals G S O cut r out v j X =
      (∏ i, den i) * gaussianCovarianceFunctional (Matrix.diagonal fun i => g i / den i) Y := by
  intro D φ a g den Y hg
  rw [physicalTorusUVVacuumFunctionals_eq_gaussian]
  let P := G.projection O 0
  let C := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
  let H := physicalTorusGridMatrix G (movingNativeChart O) 0 (fun _ => (v, 0))
  have hC : (if j = 0 then C else C + H) = Matrix.diagonal g := by
    by_cases hj : j = 0
    · subst j
      rfl
    · rw [ite_eq_right hj, show C + H = _ from physicalTorusCorrection_add_firstShell G O v]
      apply congrArg Matrix.diagonal
      funext i
      simp only [g, physicalTorusUVIntegratedDiagonal, hj, ite_false]
  change gaussianCovarianceFunctional (if j = 0 then C else C + H)
    (ExteriorAlgebra.map (P.comp ((firstBulkDualGeneratorMap G.modes).comp φ)) _ *
      ExteriorAlgebra.map P (bilinearExp G.modes (Matrix.diagonal a))) = _
  rw [hC, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, ← map_mul]
  change gaussianCovarianceFunctional (Matrix.diagonal g)
    (ExteriorAlgebra.map P (Y * bilinearExp G.modes (Matrix.diagonal a))) = _
  calc
    _ = gaussianCovarianceFunctional (Matrix.diagonal g)
        (Y * bilinearExp G.modes (Matrix.diagonal a)) :=
      finiteVolumeActiveModeProjection_diagonal _ g
        (physicalTorusUVIntegratedDiagonal_supported G O j) _
    _ = _ := physicalTorusAbsorb_fullDiagonal_of_ne_zero g a hg Y

/-- If the slow restriction of a lifted site field is expressed by its
two colour matrices, the absorbed functional is Gaussian on the site
algebra with the pulled-back slow covariance added to the moving fast
covariance. The formula preserves the order of the black and white
matrices. -/
theorem physicalTorusLiftedSiteVacuum_eq_add_covariance {n d m : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ) (K : Matrix (Fin m) (Fin m) ℂ)
    (E : GeneratorSpace n →ₗ[ℂ] GeneratorSpace d) (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace m)
    (B W : Fin n → Fin m → ℂ) (hF : F.comp E = firstStepGaussianLinearGeneratorMap B W)
    (X : Algebra n) :
    let Ksite := Matrix.of fun i j => ∑ a, ∑ b, B i a * K a b * W j b
    gaussianCovarianceFunctional K (ExteriorAlgebra.map F
      (externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod E) X))) =
      gaussianCovarianceFunctional (C + Ksite) X := by
  intro Ksite
  change gaussianCovarianceFunctional K (ExteriorAlgebra.map F
    (finiteVolumeShellMoment C LinearMap.id E X)) = _
  rw [shellMoment_project_survivors, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hF]
  have h := LinearMap.congr_fun (firstStepGaussianLinearFunctional_naturality K B W)
    (finiteVolumeShellMoment C LinearMap.id LinearMap.id X)
  rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at h
  rw [h]
  exact scalarShellMoment_add C Ksite X

/-- In one Fourier coordinate, the original fast multiplier plus the
absorbed correction equals the fast multiplier with the smaller
cutoff. Plateaux make the equality valid at a retained zero under the
totalized quotient convention. Here the outer and native cutoffs are
`χ` and `ν`, with bare symbol `μ` and compensating jet `a`. -/
theorem physicalTorusFast_add_absorbedCutoff_of_plateau
    (μ a χ ν : ℂ) (hcut : ν ≠ 0 → χ = 1)
    (hreg : μ - χ * a = 0 → χ = ν) :
    let D := μ - χ * a
    let g := (χ - ν) / D
    (1 - χ) / μ + g / (1 + g * a) = (1 - ν) / (μ - ν * a) := by
  intro D g
  have hnorm : g / (1 + g * a) = (χ - ν) / (μ - ν * a) := by
    by_cases hD : D = 0
    · have he : χ = ν := hreg hD
      simp [g, he]
    · have hden : 1 + g * a = (μ - ν * a) / D := by
        change 1 + (χ - ν) / D * a = _
        rw [div_mul_eq_mul_div, add_div' _ _ _ hD]
        congr 1
        dsimp only [D]
        ring
      rw [hden]
      exact div_div_div_cancel_right₀ hD _ _
  rw [hnorm]
  by_cases hν : ν = 0
  · simp only [hν, sub_zero, zero_mul]
    rw [← add_div, sub_add_cancel]
  · rw [hcut hν, sub_self, zero_div, zero_add]

end TiltedIsing.Impl.RG.Packet3
