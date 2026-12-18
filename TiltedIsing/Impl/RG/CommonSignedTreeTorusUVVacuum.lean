-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
public import TiltedIsing.Impl.RG.FirstSourcesAnalyticResummation
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Scalar resummation for the interacting UV and first-shell vacua -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped Topology FirstSourceGaussianBanach

noncomputable local instance vacuumJointTopologicalRing (n d : ℕ) :
    IsTopologicalRing (GaussianExternalAlgebra n d) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance

noncomputable local instance vacuumJointTopologicalAdd (n d : ℕ) :
    IsTopologicalAddGroup (GaussianExternalAlgebra n d) :=
  @IsTopologicalRing.isTopologicalAddGroup _ _ _
    (@NonUnitalSeminormedRing.toIsTopologicalRing (GaussianExternalAlgebra n d) inferInstance)

noncomputable local instance vacuumJointContinuousSMul (n d : ℕ) :
    ContinuousSMul ℂ (GaussianExternalAlgebra n d) :=
  (IsBoundedSMul.of_norm_smul_le
    (FirstSourceGaussianBanach.jointAlgebra n d).norm_smul_le).continuousSMul

/-- The two unnormalized model vacua as linear functionals of the
same spatial interaction exponential. The first component integrates
through the cutoff correction. The second also integrates shell zero.
In both cases the compensating quadratic is inserted before the cutoff
correction. -/
noncomputable def physicalTorusUVVacuumFunctionals
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (j : Fin 2) :
    GaussianExternalAlgebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) d →L[ℂ] ℂ :=
  let D := physicalNativeShellChart (movingNativeChart O)
  let P := sourceFastSetup S.family S.member
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
  let φ := lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out G.grid D.shell.p
  let project := G.projection O 0
  let J := Matrix.diagonal fun i =>
    witnessMovingCompensatingJet P (torusFirstStepActualModeMomentum G.twist (G.grid i).2⁻¹)
  let correction := finiteVolumeBBFGridCovariance (torusFirstStepModePeriodLattice T)
    (G.flavorTwist O) G.grid (movingNativeCorrectionSymbol O)
  let outer := LinearMap.mulRight ℂ (ExteriorAlgebra.map project (bilinearExp G.modes J)) ∘ₗ
    (ExteriorAlgebra.map (project.comp ((firstBulkDualGeneratorMap G.modes).comp φ))).toLinearMap ∘ₗ
    externalCovarianceFunctional C
  let uv := (externalCovarianceFunctional correction).comp
    (ExteriorAlgebra.map (LinearMap.id.prod (G.projection D 0))).toLinearMap ∘ₗ outer
  let shell := (externalCovarianceFunctional
    (physicalTorusGridMatrix G (movingNativeChart O) 0 (fun _ => (v, 0)))).comp
      (ExteriorAlgebra.map (LinearMap.id.prod (G.projection D 1))).toLinearMap
  ((grassmannScalarPart G.modes).comp
    (if j = 0 then uv else shell.comp uv)).toContinuousLinearMap

/-- The scalar functional on the original source insertion gives the
vacuum of the independently defined polynomial at the indicated cutoff. -/
theorem physicalTorusUVVacuumFunctionals_exp
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (j : Fin 2) :
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r out
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge)) (torusFirstStepProjectSources T E X)
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E X
    physicalTorusUVVacuumFunctionals G S O cut r out v j (NormedSpace.exp V) =
      grassmannScalarPart G.modes
        (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) := by
  intro V Z
  by_cases hj : j = 0 <;>
    simp only [physicalTorusUVVacuumFunctionals, hj, ite_true, ite_false,
      LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply] <;> rfl

/-- At zero source the two scalar functionals use the same ordinary
labelled interaction for every choice of source support. -/
theorem physicalTorusUVVacuumFunctionals_exp_zero
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) (j : Fin 2) :
    let V := witnessSpatialInteraction F β ξ hT cut G.twist r out
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E 0
    physicalTorusUVVacuumFunctionals G S O cut r out v j (NormedSpace.exp V) =
      grassmannScalarPart G.modes
        (if j = 0 then Z else physicalTorusFirstShellMoment G (movingNativeChart O) v Z) := by
  have hzero : torusFirstStepProjectSources T E (0 : CoefficientRgFiniteSource E) = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  simpa only [hzero, lastModeSampledSourceSpatialInput_zero] using
    physicalTorusUVVacuumFunctionals_exp F β ξ hT G S O cut r out v E 0 j

/-- Absolute convergence of the scalar connected orders gives an
exponential lower bound relative to the free vacuum. This criterion
allows the logarithm to be extensive in the volume. -/
theorem physicalTorusVacuum_norm_ge_of_summable
    {n d : ℕ} (L : GaussianExternalAlgebra n d →L[ℂ] ℂ)
    (V : GaussianExternalAlgebra n d) (hL : L 1 ≠ 0) (B : ℝ) :
    let N := (L 1)⁻¹ • L
    let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries N.toLinearMap V)
    Summable (fun j => ‖c j‖) → (∑' j, ‖c j‖) ≤ B →
      ‖L 1‖ * Real.exp (-B) ≤ ‖L (NormedSpace.exp V)‖ := by
  intro N c hc hB
  have hN : N 1 = 1 := by
    change (L 1)⁻¹ * L 1 = 1
    exact inv_mul_cancel₀ hL
  have he := firstSourceFunctional_exp_log_of_summable N hN V hc
  change NormedSpace.exp (∑' j, c j) = _ at he
  have hv : L (NormedSpace.exp V) = L 1 * Complex.exp (∑' j, c j) := by
    rw [Complex.exp_eq_exp_ℂ, he]
    change _ = L 1 * ((L 1)⁻¹ * L (NormedSpace.exp V))
    rw [← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  rw [hv, norm_mul, Complex.norm_exp]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have hsum := (norm_tsum_le_tsum_norm hc).trans hB
  have hre := Complex.abs_re_le_norm (∑' j, c j)
  exact (neg_le_neg hsum).trans ((neg_le_neg hre).trans (neg_abs_le _))

/-- Scalar connected summability at the empty source suffices for the
regular source germ of the two actual vacua. Positive-source convergence
for a connected expansion is unnecessary for this continuation step. -/
theorem physicalTorusUVRegular_of_summableVacuum
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (v : JetFlowLocalVector) (E : Finset CoefficientRgEdge) :
    let L := physicalTorusUVVacuumFunctionals G S O cut r out v
    let V := witnessSpatialInteraction F β ξ hT cut G.twist r out
    (∀ j, L j 1 ≠ 0) →
    (∀ j, let N := (L j 1)⁻¹ • L j
      Summable (fun k => ‖firstSourceOrdinaryLogCoefficient
        (firstSourceExternalMomentSeries N.toLinearMap V) k‖)) →
    let Z := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r out E
    let M := fun X => physicalTorusFirstShellMoment G (movingNativeChart O) v (Z X)
    ∀ᶠ X in 𝓝 0, grassmannScalarPart G.modes (Z X) ≠ 0 ∧
      grassmannScalarPart G.modes (M X) ≠ 0 := by
  intro L V hL hs Z M
  have h (j : Fin 2) : L j (NormedSpace.exp V) ≠ 0 := by
    have hb := physicalTorusVacuum_norm_ge_of_summable (L j) V (hL j) _ (hs j) le_rfl
    exact norm_pos_iff.mp ((mul_pos (norm_pos_iff.mpr (hL j)) (Real.exp_pos _)).trans_le hb)
  have heq (j : Fin 2) :
      L j (NormedSpace.exp V) = grassmannScalarPart G.modes
        (if j = 0 then Z 0 else M 0) :=
    physicalTorusUVVacuumFunctionals_exp_zero F β ξ hT G S O cut r out v E j
  have hUV : grassmannScalarPart G.modes (Z 0) ≠ 0 := by
    simpa only [heq 0, eq_self, ite_true] using h 0
  have hShell : grassmannScalarPart G.modes (M 0) ≠ 0 := by
    simpa only [heq 1, one_ne_zero, ite_false] using h 1
  exact (physicalTorusRegularReadouts_of_vacua G (movingNativeChart O) v Z
    (physicalTorusCompensatedUVPolynomial_analyticAt F β ξ hT G S O cut r out E 0)
    hUV hShell).1

end TiltedIsing.Impl.RG.Packet3
