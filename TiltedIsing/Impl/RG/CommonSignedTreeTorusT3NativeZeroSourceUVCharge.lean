-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowBalance
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceGrid
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSiteFields
import Mathlib.Tactic

/-! # Charge symmetry at the compensated native ultraviolet endpoint -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

private theorem nativeGauge_dualSiteField
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (p : Fin 2 → ℝ × ℝ) (s : ℂ) (b : Bool) (w : Fin 2)
    (x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter G.twist)⁻¹
    let F := finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ G.grid)
      (if b then jetBlackLabel w else jetWhiteLabel w) JetMultiIndex.zero x
    physicalT3ModeGauge (fun _ => s) (firstBulkDualGeneratorMap G.modes F) =
      (if b then s⁻¹ else s) • firstBulkDualGeneratorMap G.modes F := by
  intro Γ τ F
  dsimp only [F, finiteVolumeBBFSiteField]
  simp only [map_sum, Finset.smul_sum, map_smul]
  apply Finset.sum_congr rfl
  intro χ _
  cases b
  · simp [finiteVolumeBBFGridField, jetWhiteLabel, smul_smul, mul_comm]
  · simp [finiteVolumeBBFGridField, jetBlackLabel, smul_smul]
    congr 1
    ac_rfl

private theorem nativeGauge_comp_spatialGridMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (rB rW : ℝ) (p : Fin 2 → ℝ × ℝ) (s : ℂ) :
    let M := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist rB rW G.sites G.grid p)
    (physicalT3ModeGauge (fun _ => s)).comp M =
      M.comp (torusFirstStepOutputChargeScaling G.sites s⁻¹ s) := by
  intro M
  apply (Pi.basisFun ℂ _).ext
  intro j
  rw [Pi.basisFun_apply]
  have hj : torusFirstStepOutputChargeScaling G.sites s⁻¹ s (Pi.single j 1) =
      (if (G.sites j).2 then s⁻¹ else s) • Pi.single j 1 := by
    funext k
    rw [torusFirstStepOutputChargeScaling_apply]
    by_cases h : k = j
    · subst k
      simp
    · simp [h]
  simp only [LinearMap.comp_apply, hj, map_smul]
  dsimp only [M, LinearMap.comp_apply]
  rw [lastModeSpatialGridMap_single]
  simp only [map_smul, map_sum, nativeGauge_dualSiteField, ← Finset.smul_sum,
    smul_smul]
  congr 1
  split_ifs <;> ac_rfl

private theorem nativeGauge_comp_uvProjection
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (O : AdaptedInfraredCutoffData)
    (rB rW : ℝ) (p : Fin 2 → ℝ × ℝ) (s : ℂ) :
    let P := G.projection O 0
    let M := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist rB rW G.sites G.grid p)
    (physicalT3ModeGauge (fun _ => s)).comp (P.comp M) =
      (P.comp M).comp (torusFirstStepOutputChargeScaling G.sites s⁻¹ s) := by
  intro P M
  rw [← LinearMap.comp_assoc, show (physicalT3ModeGauge (fun _ => s)).comp P =
    P.comp (physicalT3ModeGauge (fun _ => s)) from nativeGauge_comp_projection _ _,
    LinearMap.comp_assoc, nativeGauge_comp_spatialGridMap G rB rW p s, ← LinearMap.comp_assoc]

private theorem nativeUV_spatialExp_charge
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff) (r : ℝ)
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (C : Matrix (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
      (Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) ℂ)
    (s : ℂ) (hs : s ≠ 0) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r G.sites
      (E.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge))
      (torusFirstStepProjectSources T E X)
    let topologicalRing := @NonUnitalSeminormedRing.toIsTopologicalRing
      (GaussianExternalAlgebra n G.sitePairs) inferInstance
    let Q := externalCovarianceFunctional C (@NormedSpace.exp _ _ _ topologicalRing V)
    ExteriorAlgebra.map (torusFirstStepOutputChargeScaling G.sites s⁻¹ s) Q = Q := by
  intro n V topologicalRing Q
  let d := G.sitePairs
  let P := torusFirstStepOutputChargeScaling G.sites s⁻¹ s
  let R := torusFirstStepSiteChargeScaling n s⁻¹
  have hP : torusFirstStepOutputChargeScaling G.sites s⁻¹ (s⁻¹)⁻¹ = P := by
    simp [P]
  have hfix : ExteriorAlgebra.map (R.prodMap P) V = V := by
    rw [show V = lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r G.sites _ _ from rfl,
      lastModeSampledSourceSpatialInput, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply torusFirstTreesPhysicalSiteInput_map_eq_of_scaling _ _ _ _ _ _ s⁻¹ s
      (inv_mul_cancel₀ hs)
    intro w
    simpa only [R, hP, inv_inv] using
      torusFirstTreesPhysicalSiteVector_chargeScaling cut G.twist _ _ G.sites s⁻¹ w
  let J := GaussianExternalAlgebra n d
  let jointRing : NormedRing J := FirstSourceGaussianBanach.jointRing n d
  let jointAlgebra : NormedAlgebra ℂ J := FirstSourceGaussianBanach.jointAlgebra n d
  let jointTopRing : IsTopologicalRing J :=
    @NonUnitalSeminormedRing.toIsTopologicalRing J inferInstance
  let jointTopAdd : IsTopologicalAddGroup J :=
    @IsTopologicalRing.isTopologicalAddGroup J _ _ jointTopRing
  let jointBoundedSMul : IsBoundedSMul ℂ J := IsBoundedSMul.of_norm_smul_le jointAlgebra.norm_smul_le
  let jointSMul : ContinuousSMul ℂ J := IsBoundedSMul.continuousSMul
  let M : J →ₐ[ℂ] J := ExteriorAlgebra.map (R.prodMap P)
  let jointRationalAlgebra : NormedAlgebra ℚ J := NormedAlgebra.restrictScalars ℚ ℂ J
  have hm := NormedSpace.map_exp M M.toLinearMap.continuous_of_finiteDimensional (V : J)
  change M (@NormedSpace.exp _ _ _ topologicalRing V) =
    @NormedSpace.exp _ _ _ topologicalRing (M V) at hm
  rw [show M V = V from hfix] at hm
  change ExteriorAlgebra.map P
    (externalCovarianceFunctional C (@NormedSpace.exp _ _ _ topologicalRing V)) = Q
  rw [← externalCovarianceFunctional_naturality_of_invariant C R P
    (gaussianCovarianceFunctional_siteChargeScaling C s⁻¹ (inv_ne_zero hs)), hm]

/-- The actual compensated UV polynomial obeys global colour charge,
including at zero source. The charge passes through both Gaussian
integrations and the compensating diagonal quadratic. -/
theorem physicalT3_compensatedUVPolynomial_map_colourScale
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (E : Finset CoefficientRgEdge) (X : CoefficientRgFiniteSource E)
    (s : ℂ) (hs : s ≠ 0) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites E X
    ExteriorAlgebra.map (lastModeColourScale G.modes s) UV = UV := by
  intro UV
  unfold UV physicalTorusCompensatedUVPolynomial
  dsimp only
  change ExteriorAlgebra.map (physicalT3ModeGauge (fun _ => s))
    (finiteVolumeShellMoment _ LinearMap.id _ _) = _
  unfold finiteVolumeBBFGridCovariance
  apply nativeGauge_shellMoment _ _ _ (fun _ => hs) _ (nativeGauge_comp_projection _ _)
  rw [map_mul]
  congr 1
  · have he := nativeUV_spatialExp_charge F β ξ hT G cut r E X
      (witnessMovingPhysicalSiteCovariance T S.family S.member G.twist) s hs
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
      nativeGauge_comp_uvProjection G O _ _ _ s,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, he]
  · exact nativeGauge_map_of_comp _ _ _ (nativeGauge_comp_projection _ _)
      (nativeGauge_diagonalExp _ _ (fun _ => hs))

/-- The physical UV charge and distinct native Fourier modes give the
terminal shape once the zero-source UV translation is identified. -/
theorem physicalT3_nativeStoppedInteraction_shape_of_uvTranslation
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} {ξ : ℝ × ℝ}
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (lo hi : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi) :
    let A := movingNativeChart O
    let k w := rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w))
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    k 0 ≠ k 1 →
    (∀ x : (ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T,
      ExteriorAlgebra.map (lastMode_gridTranslation _ G.grid x) UV = UV) →
    let Q := physicalT3NativeStoppedInteraction G A u J selected UV
    Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
        (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) := by
  intro A k UV hk ht
  have hlabel := hGeo.2.2.2.1.1
  have hinj : Function.Injective selected := fun i j h =>
    (hlabel i).symm.trans ((congrArg (fun l => (G.grid l).1) h).trans (hlabel j))
  have hChar : (G.grid (selected 0)).2 ≠ (G.grid (selected 1)).2 := by
    intro h
    have he w : k w =
        rgFourierProjection (torusFirstStepActualModeMomentum G.twist (G.grid (selected w)).2⁻¹) := by
      change rgFourierProjection (A.shell.p w + physicalT3NativeMomentum G A (selected w)) = _
      have he := (physicalT3_nativeGrid_projection_and_distance G
        (physicalNativeShellChart A) (selected w)).1
      rw [hlabel w] at he
      exact he
    apply hk
    rw [he 0, he 1, h]
  exact physicalT3_nativeStoppedInteraction_shape_of_uvSymmetries G A u J selected UV hinj hChar
    (physicalT3_compensatedUVPolynomial_map_colourScale F β ξ hT G S O cut r ∅ 0 2 (by norm_num))
    ht

end

end TiltedIsing.Impl.RG.Packet3
