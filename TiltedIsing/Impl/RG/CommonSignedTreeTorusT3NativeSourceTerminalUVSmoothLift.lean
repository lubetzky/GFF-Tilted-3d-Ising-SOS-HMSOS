-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVChartPlanarWave
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceTerminalUVSmoothSiteMap
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRetainedWaves
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVOuterFourierPhase
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import Mathlib.Tactic

/-! # Smooth receiving on a lifted outer site -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The smooth absorbed site map is the lifted planar wave times the
local site gauge on the entire outer support. -/
theorem physicalFieldSmoothSiteMap_eq_gauge_smul_wave
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0)
    (hsep : 6 * cut.cutoff.d.val <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (hslow : ∀ i ∈ coefficientRgRetainedCutoffModes O 0
      (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid),
      0 < torusFirstStepActualModeCutoff cut.cutoff G.twist (G.grid i).2⁻¹)
    (p : HexVertex) (b : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)))
    (hp : (p.1 : HexCoord ⧸ rgPeriodLattice T.basis) = rgBerezinCoordinateIndex T b) :
    let y := G.twist
    let gauge := if p.2 then torusFirstTreesBlackSiteGauge y p.1 else torusFirstTreesWhiteSiteGauge y p.1
    let site := if p.2 then whiteVector b else blackVector b
    let μ (i : Fin G.modes) :=
      (adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) : ℂ) *
        (physicalTorusUVJetFactor G S O 0 i)⁻¹
    physicalTorusFieldDiagonalScaling μ (physicalTorusOuterSiteMap G O cut r G.sites site) =
      gauge • physicalFieldBarePlanarSmoothWave G S O p := by
  classical
  intro y gauge site μ
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let J := coefficientRgRetainedCutoffModes O 0
    (finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist O) ∘ G.grid)
  let L := physicalTorusOuterSiteMap G O cut r G.sites
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let D := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap y rB rW G.sites G.grid (movingNativeChart O).shell.p)
  let lift := physicalTorusUVSiteLift cut y r G.sites
  have hmask v : C (physicalTorusFieldDiagonalScaling μ (L v)) =
      (fun i => (if i ∈ J then μ i else 0) * (C (D (lift v))).1 i,
       fun i => (if i ∈ J then μ i else 0) * (C (D (lift v))).2 i) := by
    have hUniv : finiteVolumeActiveModeProjection (Finset.univ : Finset (Fin G.modes)) =
        LinearMap.id := by
      apply diracGenerator_linear_ext
      · intro i
        simp only [finiteVolumeActiveModeProjection_black, Finset.mem_univ, ite_true, LinearMap.id_apply]
      · intro i
        simp only [finiteVolumeActiveModeProjection_white, Finset.mem_univ, ite_true, LinearMap.id_apply]
    change C (physicalTorusFieldDiagonalScaling μ
      (finiteVolumeActiveModeProjection J (D (lift v)))) = _
    simpa only [Finset.mem_univ, and_true, hUniv, LinearMap.id_comp, LinearMap.comp_apply] using
      colourCoords_maskedDiagonal J Finset.univ μ (D (lift v))
  have hμ (i : Fin G.modes) (hi : i ∉ J) : μ i = 0 := by
    have hz : adaptedInfraredCutoff O 0 (physicalT3NativeMomentum G (movingNativeChart O) i) = 0 := by
      by_contra h
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp only [μ, hz, Complex.ofReal_zero, zero_mul]
  have hcross (i : Fin G.modes) :
      (C (D (lift (blackVector b)))).2 i = 0 ∧
      (C (D (lift (whiteVector b)))).1 i = 0 := by
    let LB := ((LinearMap.proj i).comp (LinearMap.fst ℂ _ _)).comp (C.toLinearMap.comp D)
    let LW := ((LinearMap.proj i).comp (LinearMap.snd ℂ _ _)).comp (C.toLinearMap.comp D)
    have expand (v : GeneratorSpace G.sitePairs) :
        v = ∑ l, v l • (Pi.single l 1 : GeneratorSpace G.sitePairs) := by
      simpa using ((Pi.basisFun ℂ (Fin (2 * G.sitePairs))).sum_repr v).symm
    have hb (l : Fin (2 * G.sitePairs)) (hl : (G.sites l).2 = true) : LB (Pi.single l 1) = 0 := by
      have h := (physicalTorusUVDualGrid_basis y rB rW G.sites G.grid
        (movingNativeChart O).shell.p l i).1
      change (C (D (Pi.single l 1))).1 i = 0
      simpa only [hl, ite_true, C, D, LinearMap.comp_apply] using h
    have hw (l : Fin (2 * G.sitePairs)) (hl : (G.sites l).2 = false) : LW (Pi.single l 1) = 0 := by
      have h := (physicalTorusUVDualGrid_basis y rB rW G.sites G.grid
        (movingNativeChart O).shell.p l i).2
      change (C (D (Pi.single l 1))).2 i = 0
      simpa only [hl, Bool.false_eq_true, ite_false, C, D, LinearMap.comp_apply] using h
    constructor
    · change LW (lift (blackVector b)) = 0
      rw [expand (lift (blackVector b)), map_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [map_smul, smul_eq_mul]
      cases hl : (G.sites l).2
      · rw [hw l hl, mul_zero]
      · have hv : lift (blackVector b) l = 0 := by
          unfold lift
          rw [physicalTorusUVSiteLift_black]
          simp [torusFirstTreesPhysicalSiteVector, hl]
        rw [hv, zero_mul]
    · change LB (lift (whiteVector b)) = 0
      rw [expand (lift (whiteVector b)), map_sum]
      apply Finset.sum_eq_zero
      intro l _
      rw [map_smul, smul_eq_mul]
      cases hl : (G.sites l).2
      · have hv : lift (whiteVector b) l = 0 := by
          unfold lift
          rw [physicalTorusUVSiteLift_white]
          simp [torusFirstTreesPhysicalSiteVector, hl]
        rw [hv, zero_mul]
      · rw [hb l hl, mul_zero]
  apply C.injective
  rw [map_smul]
  unfold physicalFieldBarePlanarSmoothWave
  change C (physicalTorusFieldDiagonalScaling μ (L site)) = gauge • C
    (C.symm (fun i => if p.2 then 0 else μ i * _,
      fun i => if p.2 then μ i * _ else 0))
  rw [LinearEquiv.apply_symm_apply]
  have hg (i : Fin G.modes) (hi : i ∈ J) :=
    physicalTorusOuterSiteMap_retained_eq_liftedWaves G O cut r hr hsep
      i hi (hslow i hi) b b p.1 p.1 hp hp
  cases hc : p.2
  · have hsite : site = blackVector b := by simp [site, hc]
    have hGauge : gauge = torusFirstTreesWhiteSiteGauge y p.1 := by simp [gauge, hc]
    rw [hsite]
    apply Prod.ext <;> funext i
    · by_cases h : i ∈ J
      · have hp := (activeModeProjection_color_coord J i h (D (lift (blackVector b)))).1
        change (C (L (blackVector b))).1 i = _ at hp
        rw [hmask]
        simp only [ite_eq_left h, Bool.false_eq_true, ite_false, Prod.smul_mk, Pi.smul_apply,
          smul_eq_mul, hGauge]
        rw [← hp, (hg i h).1]
        ring
      · rw [hmask]
        simp [h, hμ i h]
    · rw [hmask]
      simp [(hcross i).1]
  · have hsite : site = whiteVector b := by simp [site, hc]
    have hGauge : gauge = torusFirstTreesBlackSiteGauge y p.1 := by simp [gauge, hc]
    rw [hsite]
    apply Prod.ext <;> funext i
    · rw [hmask]
      simp [(hcross i).2]
    · by_cases h : i ∈ J
      · have hp := (activeModeProjection_color_coord J i h (D (lift (whiteVector b)))).2
        change (C (L (whiteVector b))).2 i = _ at hp
        rw [hmask]
        simp only [ite_eq_left h, ite_true, Prod.smul_mk, Pi.smul_apply, smul_eq_mul, hGauge]
        rw [← hp, (hg i h).2]
        ring
      · rw [hmask]
        simp [h, hμ i h]

end TiltedIsing.Impl.RG.Packet3
