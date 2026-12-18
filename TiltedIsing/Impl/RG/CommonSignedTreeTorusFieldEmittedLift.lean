-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldBarePlanar
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusFieldRetainedWaves
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVSiteInsertion
import Mathlib.Tactic

/-! # A lifted emitted leg in the actual retained site map -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer Weak51

/-- The absorbed site map on a lifted occurrence is the gauge-free
planar wave times the local site gauge. Both masks are kept. The
opposite colour vanishes before either mask is applied. -/
theorem physicalFieldRetainedSiteMap_eq_gauge_smul_wave
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) (hr : r ≠ 0) (j : Fin 2)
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
    physicalTorusUVRetainedSiteMap G S O cut r G.sites j site =
      gauge • physicalFieldBarePlanarRetainedWave G S O j p := by
  classical
  intro y gauge site
  let C := torusFirstStepGeneratorColorEquiv G.modes
  let A := physicalNativeShellChart (movingNativeChart O)
  let q (D : AdaptedInfraredCutoffData) :=
    finiteVolumeBBFGridMomentum (torusFirstStepModePeriodLattice T) (G.flavorTwist D) ∘ G.grid
  let J₀ := coefficientRgRetainedCutoffModes O 0 (q O)
  let J₁ := coefficientRgRetainedCutoffModes A (if j = 0 then 0 else 1) (q A)
  let z i := (physicalTorusUVJetFactor G S O j i)⁻¹
  let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites j
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let D := (firstBulkDualGeneratorMap G.modes).comp
    (lastModeSpatialGridMap y rB rW G.sites G.grid (movingNativeChart O).shell.p)
  let lift := physicalTorusUVSiteLift cut y r G.sites
  have hmask v : C (L v) =
      (fun i => (if i ∈ J₀ ∧ i ∈ J₁ then z i else 0) * (C (D (lift v))).1 i,
       fun i => (if i ∈ J₀ ∧ i ∈ J₁ then z i else 0) * (C (D (lift v))).2 i) :=
    colourCoords_maskedDiagonal J₀ J₁ z (D (lift v))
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
  unfold physicalFieldBarePlanarRetainedWave
  change C (L site) = gauge • C
    (C.symm (fun i => if p.2 then 0 else (if i ∈ J₀ ∧ i ∈ J₁ then z i else 0) * _,
      fun i => if p.2 then (if i ∈ J₀ ∧ i ∈ J₁ then z i else 0) * _ else 0))
  rw [LinearEquiv.apply_symm_apply]
  have hg (i : Fin G.modes) (h : i ∈ J₀ ∧ i ∈ J₁) :=
    physicalTorusUVRetainedSiteMap_eq_liftedWaves_of_retained G S O cut r hr j hsep
      i (hslow i h.1) b b p.1 p.1 hp hp h.1 h.2
  cases hc : p.2
  · have hsite : site = blackVector b := by simp [site, hc]
    have hGauge : gauge = torusFirstTreesWhiteSiteGauge y p.1 := by simp [gauge,hc]
    rw [hsite]
    apply Prod.ext <;> funext i
    · by_cases h : i ∈ J₀ ∧ i ∈ J₁
      · have hb := (hg i h).1
        simp only [Bool.false_eq_true,ite_false,ite_eq_left h,Prod.smul_mk,Pi.smul_apply,smul_eq_mul,hGauge]
        rw [show (C (L (blackVector b))).1 i = _ from hb]
        ring
      · rw [hmask]
        simp [h]
    · rw [hmask]
      simp [(hcross i).1]
  · have hsite : site = whiteVector b := by simp [site, hc]
    have hGauge : gauge = torusFirstTreesBlackSiteGauge y p.1 := by simp [gauge,hc]
    rw [hsite]
    apply Prod.ext <;> funext i
    · rw [hmask]
      simp [(hcross i).2]
    · by_cases h : i ∈ J₀ ∧ i ∈ J₁
      · have hw := (hg i h).2
        simp only [ite_true,ite_eq_left h,Prod.smul_mk,Pi.smul_apply,smul_eq_mul,hGauge]
        rw [show (C (L (whiteVector b))).2 i = _ from hw]
        ring
      · rw [hmask]
        simp [h]

end TiltedIsing.Impl.RG.Packet3

