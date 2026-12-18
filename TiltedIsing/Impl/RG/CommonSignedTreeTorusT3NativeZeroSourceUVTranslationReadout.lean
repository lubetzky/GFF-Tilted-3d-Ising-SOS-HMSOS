-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVTranslation
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVCharge
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceSymmetry
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteFourier
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSource
import all TiltedIsing.Impl.Transfer.WitnessMovingSpatialCovariance
import TiltedIsing.Impl.RG.DiracParityExchangeConnected
import Mathlib.Tactic

/-! # Translation of the actual compensated UV polynomial in Fourier fields -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach

noncomputable section

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "n[" T "]" => Fintype.card Q[T]

private def nativeUVOutputIndexTranslate {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (d : Q[T]) :
    Fin (2 * G.sitePairs) ≃ Fin (2 * G.sitePairs) :=
  G.sites.trans ((rgTorusTranslateGraph _ d).toEquiv.trans G.sites.symm)

private def nativeUVOutputTranslate {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (d : Q[T]) :
    GeneratorSpace G.sitePairs →ₗ[ℂ] GeneratorSpace G.sitePairs :=
  LinearMap.pi fun j => LinearMap.proj ((nativeUVOutputIndexTranslate G d).symm j)

private theorem nativeUVOutputIndexTranslate_site {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (d : Q[T]) (j : Fin (2 * G.sitePairs)) :
    G.sites (nativeUVOutputIndexTranslate G d j) = rgTranslateTorusVertex _ d (G.sites j) := by
  simp [nativeUVOutputIndexTranslate]
  rfl

private theorem nativeUVOutputTranslate_single {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (d : Q[T]) (j : Fin (2 * G.sitePairs)) :
    nativeUVOutputTranslate G d (Pi.single j 1) = Pi.single (nativeUVOutputIndexTranslate G d j) 1 := by
  funext k
  simp [nativeUVOutputTranslate, Pi.single_apply, Equiv.symm_apply_eq]

private theorem nativeUVSiteLift_comp_translate {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff) (r : ℝ)
    (d : Q[T]) :
    let S := physicalT3NativeSiteTranslate T d
    let L := physicalTorusUVSiteLift cut G.twist r G.sites
    (nativeUVOutputTranslate G d).comp L = L.comp (gaussianGeneratorMap S S) := by
  intro S L
  have hsite (i : Fin n[T]) :
      rgBerezinCoordinateIndex T (S i) = rgBerezinCoordinateIndex T i + d := by
    simp [S, physicalT3NativeSiteTranslate]
  have hcol (j : Fin (2 * G.sitePairs)) :
      (G.sites ((nativeUVOutputIndexTranslate G d).symm j)).2 = (G.sites j).2 := by
    have h := nativeUVOutputIndexTranslate_site G d ((nativeUVOutputIndexTranslate G d).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg Prod.snd h).symm
  have hout (j : Fin (2 * G.sitePairs)) :
      (G.sites ((nativeUVOutputIndexTranslate G d).symm j)).1 + d = (G.sites j).1 := by
    have h := nativeUVOutputIndexTranslate_site G d ((nativeUVOutputIndexTranslate G d).symm j)
    rw [Equiv.apply_symm_apply] at h
    exact (congrArg Prod.fst h).symm
  let m := torusFirstStepModeQuotientEquiv T
  have h₁ (i : Fin n[T]) (j : Fin (2 * G.sitePairs)) :
      m (rgBerezinCoordinateIndex T i) -
        m (G.sites ((nativeUVOutputIndexTranslate G d).symm j)).1 =
      m (rgBerezinCoordinateIndex T (S i)) - m (G.sites j).1 := by
    rw [hsite, map_add, ← hout j, map_add]
    abel
  have h₂ (i : Fin n[T]) (j : Fin (2 * G.sitePairs)) :
      m (G.sites ((nativeUVOutputIndexTranslate G d).symm j)).1 -
        m (rgBerezinCoordinateIndex T i) =
      m (G.sites j).1 - m (rgBerezinCoordinateIndex T (S i)) := by
    simpa only [neg_sub] using congrArg Neg.neg (h₁ i j)
  apply nativeGeneratorMap_ext
  · intro i
    simp only [LinearMap.comp_apply, gaussianGeneratorMap_black, L, physicalTorusUVSiteLift_black]
    funext j
    simp [nativeUVOutputTranslate, torusFirstTreesPhysicalSiteVector, hcol j, h₁ i j, m]
  · intro i
    simp only [LinearMap.comp_apply, gaussianGeneratorMap_white, L, physicalTorusUVSiteLift_white]
    funext j
    simp [nativeUVOutputTranslate, torusFirstTreesPhysicalSiteVector, hcol j, h₂ i j, m]

private theorem nativeUVPhysicalSiteCovariance_translate
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (d : Q[T]) :
    let p := physicalT3NativeSiteTranslate T d
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    ∀ X, gaussianCovarianceFunctional C (ExteriorAlgebra.map (gaussianGeneratorMap p p) X) =
      gaussianCovarianceFunctional C X := by
  intro p C X
  have hC : C.submatrix p p = C := by
    ext i j
    simp [C, p, witnessMovingPhysicalSiteCovariance, Matrix.submatrix, physicalT3NativeSiteTranslate,
      add_sub_add_right_eq_sub]
  have h := LinearMap.congr_fun (gaussianCovarianceFunctional_naturality C p p) X
  rw [hC] at h
  exact h

private theorem nativeModeGauge_colourCoords {d : ℕ} (a : Fin d → ℂ) (v : GeneratorSpace d) :
    let E := torusFirstStepGeneratorColorEquiv d
    E (physicalT3ModeGauge a v) = (fun i => a i * (E v).1 i, fun i => (a i)⁻¹ * (E v).2 i) := by
  intro E
  let endom : ((Fin d → ℂ) × (Fin d → ℂ)) →ₗ[ℂ] ((Fin d → ℂ) × (Fin d → ℂ)) :=
    ((LinearMap.pi fun i => a i • LinearMap.proj i).comp (LinearMap.fst ℂ _ _)).prod
      ((LinearMap.pi fun i => (a i)⁻¹ • LinearMap.proj i).comp (LinearMap.snd ℂ _ _))
  have he : E.toLinearMap.comp (physicalT3ModeGauge a) = endom.comp E.toLinearMap := by
    apply nativeGeneratorMap_ext
    · intro i
      ext j <;> by_cases hji : j = i <;>
        simp [E, endom, siteColourCoords_black, hji]
    · intro i
      ext j <;> by_cases hji : j = i <;>
        simp [E, endom, siteColourCoords_white, hji]
  exact LinearMap.congr_fun he v

private theorem nativeUVOutputMap_comp_translate {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (O : AdaptedInfraredCutoffData)
    (p : Fin 2 → ℝ × ℝ) (rB rW : ℝ) (d : Q[T]) :
    let x := torusFirstStepModeQuotientEquiv T d
    let a (i : Fin G.modes) := (G.grid i).2 x
    let M := (firstBulkDualGeneratorMap G.modes).comp
      (lastModeSpatialGridMap G.twist rB rW G.sites G.grid p)
    let P := G.projection O 0
    (physicalT3ModeGauge a).comp (P.comp M) =
      (P.comp M).comp (nativeUVOutputTranslate G d) := by
  intro x a M P
  rw [← LinearMap.comp_assoc, show (physicalT3ModeGauge a).comp P =
    P.comp (physicalT3ModeGauge a) from nativeGauge_comp_projection _ _,
    LinearMap.comp_assoc, LinearMap.comp_assoc]
  congr 1
  apply (Pi.basisFun ℂ (Fin (2 * G.sitePairs))).ext
  intro j
  rw [Pi.basisFun_apply]
  simp only [LinearMap.comp_apply, nativeUVOutputTranslate_single]
  let E := torusFirstStepGeneratorColorEquiv G.modes
  let j' := nativeUVOutputIndexTranslate G d j
  have hj := nativeUVOutputIndexTranslate_site G d j
  have h₁ : (G.sites j').1 = (G.sites j).1 + d := congrArg Prod.fst hj
  have h₂ : (G.sites j').2 = (G.sites j).2 := by
    have he := congrArg (fun v : QuotientHexVertex (rgPeriodLattice T.basis) => v.2) hj
    exact he
  let m := torusFirstStepModeQuotientEquiv T
  let N : ℂ := Fintype.card Q[T]
  let f := lastModeFourierNormalization T
  have hwave (j : Fin (2 * G.sitePairs)) (i : Fin G.modes) :
      (E (M (Pi.single j 1))).1 i =
        (if (G.sites j).2 then 0 else
          -(f⁻¹ * torusFirstStepModeGauge G.twist * (rW : ℂ)⁻¹) * (G.grid i).2 (m (G.sites j).1)) ∧
      (E (M (Pi.single j 1))).2 i =
        (if (G.sites j).2 then
          (f * N⁻¹ * (rB : ℂ)⁻¹) * (G.grid i).2 (-m (G.sites j).1) else 0) :=
    physicalTorusUVDualGrid_basis G.twist rB rW G.sites G.grid p j i
  apply E.injective
  rw [show E (physicalT3ModeGauge a (M (Pi.single j 1))) = _ from nativeModeGauge_colourCoords a _]
  apply Prod.ext <;> funext i
  · change a i * (E (M (Pi.single j 1))).1 i = (E (M (Pi.single j' 1))).1 i
    rw [(hwave j i).1, (hwave j' i).1]
    simp only [a, x, m, h₁, h₂, map_add, AddChar.map_add_eq_mul]
    split_ifs
    · simp
    · ring
  · change (a i)⁻¹ * (E (M (Pi.single j 1))).2 i = (E (M (Pi.single j' 1))).2 i
    rw [(hwave j i).2, (hwave j' i).2]
    simp only [a, x, m, h₁, h₂, map_add, neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv]
    split_ifs
    · ring
    · simp

private theorem nativeUV_spatialInput_map_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (cut : TorusFirstStepCutoff) (r : ℝ) (d : Q[T]) :
    let p := physicalT3NativeSiteTranslate T d
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r G.sites ∅ 0
    ExteriorAlgebra.map ((gaussianGeneratorMap p p).prodMap (nativeUVOutputTranslate G d)) V = V := by
  intro p V
  let X := physicalTorusUVBareSiteInsertion F β ξ hT cut G.twist ∅ 0
  let L := physicalTorusUVSiteLift cut G.twist r G.sites
  have hV : ExteriorAlgebra.map (LinearMap.id.prod L) X = V :=
    physicalTorusUVBareSiteInsertion_map F β ξ hT cut G.twist r G.sites ∅ 0
  have hcomp : ((gaussianGeneratorMap p p).prodMap (nativeUVOutputTranslate G d)).comp
      (LinearMap.id.prod L) = (LinearMap.id.prod L).comp (gaussianGeneratorMap p p) := by
    apply LinearMap.ext
    intro v
    exact Prod.ext rfl (LinearMap.congr_fun (nativeUVSiteLift_comp_translate G cut r d) v)
  rw [← hV, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
  exact congrArg _ (physicalT3_nativeUVBareSiteInsertion_map_translation F β hβ ξ hξ hT cut G.twist d)

private theorem nativeUV_spatialMoment_map_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (cut : TorusFirstStepCutoff) (r : ℝ) (d : Q[T]) :
    let V := lastModeSampledSourceSpatialInput F β ξ hT cut G.twist r G.sites ∅ 0
    let C := witnessMovingPhysicalSiteCovariance T S.family S.member G.twist
    let topologicalRing := @NonUnitalSeminormedRing.toIsTopologicalRing
      (GaussianExternalAlgebra n[T] G.sitePairs) inferInstance
    let Q := externalCovarianceFunctional C (@NormedSpace.exp _ _ _ topologicalRing V)
    ExteriorAlgebra.map (nativeUVOutputTranslate G d) Q = Q := by
  intro V C topologicalRing Q
  let p := physicalT3NativeSiteTranslate T d
  let A := gaussianGeneratorMap p p
  let P := nativeUVOutputTranslate G d
  let J := GaussianExternalAlgebra n[T] G.sitePairs
  let jointRing : NormedRing J := FirstSourceGaussianBanach.jointRing _ _
  let jointAlgebra : NormedAlgebra ℂ J := FirstSourceGaussianBanach.jointAlgebra _ _
  let jointTopRing : IsTopologicalRing J :=
    @NonUnitalSeminormedRing.toIsTopologicalRing J inferInstance
  let jointTopAdd : IsTopologicalAddGroup J :=
    @IsTopologicalRing.isTopologicalAddGroup J _ _ jointTopRing
  let jointBoundedSMul : IsBoundedSMul ℂ J := IsBoundedSMul.of_norm_smul_le jointAlgebra.norm_smul_le
  let jointSMul : ContinuousSMul ℂ J := IsBoundedSMul.continuousSMul
  let B : J →ₐ[ℂ] J := ExteriorAlgebra.map (A.prodMap P)
  let jointRationalAlgebra : NormedAlgebra ℚ J := NormedAlgebra.restrictScalars ℚ ℂ J
  have hV : B V = V := nativeUV_spatialInput_map_translation F β hβ ξ hξ hT G cut r d
  have hm := NormedSpace.map_exp B B.toLinearMap.continuous_of_finiteDimensional (V : J)
  change B (@NormedSpace.exp _ _ _ topologicalRing V) =
    @NormedSpace.exp _ _ _ topologicalRing (B V) at hm
  rw [hV] at hm
  change ExteriorAlgebra.map P
    (externalCovarianceFunctional C (@NormedSpace.exp _ _ _ topologicalRing V)) = Q
  rw [← externalCovarianceFunctional_naturality_of_invariant C A P
    (nativeUVPhysicalSiteCovariance_translate G S d), hm]

/-- Physical translations fix the compensated UV polynomial at zero
source. The site relabelling is carried through the matched fast
covariance and the actual dual Fourier substitution, and the diagonal
counterterm and native correction preserve the same symmetry. -/
theorem physicalT3_compensatedUVPolynomial_zero_map_translation
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ F.betaRange) (ξ : Ξ) (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (x : HexCoord ⧸ torusFirstStepModePeriodLattice T) :
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    ExteriorAlgebra.map (lastMode_gridTranslation _ G.grid x) UV = UV := by
  intro UV
  let d := (torusFirstStepModeQuotientEquiv T).symm x
  let a (i : Fin G.modes) := (G.grid i).2 x
  have ha (i : Fin G.modes) : a i ≠ 0 := ((G.grid i).2.val_isUnit x).ne_zero
  have hX : torusFirstStepProjectSources T (∅ : Finset CoefficientRgEdge) 0 = 0 := by
    funext e
    simp [torusFirstStepProjectSources]
  unfold UV physicalTorusCompensatedUVPolynomial
  dsimp only
  rw [hX, Finset.image_empty]
  change ExteriorAlgebra.map (physicalT3ModeGauge a) (finiteVolumeShellMoment _ LinearMap.id _ _) = _
  unfold finiteVolumeBBFGridCovariance
  apply nativeGauge_shellMoment _ _ _ ha _ (nativeGauge_comp_projection _ _)
  rw [map_mul]
  congr 1
  · have he := nativeUV_spatialMoment_map_translation F β hβ ξ hξ hT G S cut r d
    have hm := nativeUVOutputMap_comp_translate G O
      (physicalNativeShellChart (movingNativeChart O)).shell.p
      (r / Real.sqrt cut.cutoff.d.val) (r * Real.sqrt cut.cutoff.d.val) d
    dsimp only at hm
    rw [(torusFirstStepModeQuotientEquiv T).apply_symm_apply x] at hm
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hm,
      ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, he]
  · exact nativeGauge_map_of_comp _ _ _ (nativeGauge_comp_projection _ _)
      (nativeGauge_diagonalExp _ _ ha)

/-- The actual zero-source terminal interaction has the balanced diagonal
shape on the native frame. The selected Fourier indices are those of
the terminal geometry, with separation of the two physical centers. -/
theorem physicalT3_nativeStoppedInteraction_shape_of_geometry
    {F : RGAdmissible (ℝ × ℝ)} {β : ℝ} (hβ : β ∈ F.betaRange)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ F.parameterRange)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    (G : CoefficientRgSampledPhysicalGrid T) (S : LastModeMovingCoordinates T G.twist)
    (O : AdaptedInfraredCutoffData) (cut : TorusFirstStepCutoff) (r : ℝ)
    (u : (j : ℕ) → KernelState (physicalKernelChart (movingNativeChart O) false) j)
    (J : ℕ) (selected : Fin 2 → Fin G.modes) (lo hi H : ℝ)
    (hGeo : PhysicalT3TerminalGeometry G (movingNativeChart O) u selected J lo hi)
    (hShape : rgTorusShapeNorm T ≤ H) :
    let A := movingNativeChart O
    2 * ((2 * Real.pi) * (H / (T.scale : ℝ))) <
      dist (rgFourierProjection (A.shell.p 0)) (rgFourierProjection (A.shell.p 1)) →
    let UV := physicalTorusCompensatedUVPolynomial F β ξ hT G S O cut r G.sites
      (∅ : Finset CoefficientRgEdge) 0
    let Q := physicalT3NativeStoppedInteraction G A u J selected UV
    Q = grassmannScalarPart 2 Q • 1 + (monomialBasis 2).coord {0, 2} Q • pair 0 0 +
      (monomialBasis 2).coord {1, 3} Q • pair 1 1 -
        (monomialBasis 2).coord Finset.univ Q • (pair 0 0 * pair 1 1) := by
  intro A hsep
  exact physicalT3_nativeStoppedInteraction_shape_of_uvTranslation hT G S O cut r u J
    selected lo hi hGeo (hGeo.selectedModes_ne_of_centerSeparation hShape hsep)
    (physicalT3_compensatedUVPolynomial_zero_map_translation F β hβ ξ hξ hT G S O cut r)

end

end TiltedIsing.Impl.RG.Packet3
