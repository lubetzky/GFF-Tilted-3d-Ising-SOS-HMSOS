-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingPlanarChart
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjectedLimit
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesColourCoordinates

/-! # A fixed moving coefficient on the common edge chart

The limiting word is the actual planar moving source word, with one
sign for each swapped input pair and the fixed output colour sign.
See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`].
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Filter Topology

/-- The original physical positions with the planar output indexing. -/
def torusFirstTreesMovingPhysicalOutput {d : ℕ}
    (site : Fin d → HexCoord) (j : Fin (2*d)) : HexVertex :=
  let z := torusFirstTreesPlanarChartOutput site j
  (torusFirstStepModeCoordinates.symm z.1, z.2)

/-- Identify the phase-removed chart coefficient with the signed
coefficient of the planar moving cumulant. -/
theorem torusFirstTreesMovingChartCoefficient_eq_combinedRows
    {r d : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching)
    (fast slow : HexCoord → ℂ) (heven : ∀ x, slow (-x) = slow x)
    (scale c : ℝ) (site : Fin d → HexCoord) (C : Finset HexCoord)
    (p : Fin (r+1) → TorusFirstTreesPlanarInput) (fat : Fin (r+1) → Bool)
    (hs : ∀ v, (p v).support.image Prod.fst ⊆ C)
    (coef : Fin (r+1) → ℂ)
    (k : Fin (Fintype.card ↥C) × Fin (Fintype.card ↥C) → ℂ)
    (U : Finset (Fin (2*d))) :
    let ix := torusFirstTreesChartCoordinate C
    let edges v := (p v).edgesInChart C (hs v)
    let out := torusFirstTreesMovingPhysicalOutput site
    let a v := (-1 : ℂ)^(edges v).length * (coef v * ((edges v).map k).prod)
    (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      torusFirstTreesMovingChartCoefficient ix out (c/Real.sqrt scale) (c*Real.sqrt scale)
        edges coef k fast slow U =
      (monomialBasis d).coord U (movingFirstSourceCombinedRowsCumulant L M fast slow scale c site
        (fun v => (p v).combined (fat v)) a) := by
  intro ix edges out a
  let R := torusFirstStepModeCoordinates
  let chart := R ∘ ix
  let out' := torusFirstTreesPlanarChartOutput site
  let G : Matrix (Fin (Fintype.card {x // x ∈ C})) _ ℂ :=
    Matrix.of fun i j => fast (chart i - chart j)
  let word v := (edges v).flatMap fun e => [(e.1,true),(e.2,false)]
  let X v := torusFirstTreesLocalConnectedInput chart out' (c/Real.sqrt scale) (c*Real.sqrt scale)
    (word v) (coef v * ((edges v).map k).prod) slow
  have hout : (fun j => (R (out j).1, (out j).2)) = out' := by
    funext j
    exact Prod.ext (R.apply_symm_apply _) rfl
  have hc : torusFirstTreesMovingChartCoefficient ix out (c/Real.sqrt scale) (c*Real.sqrt scale)
      edges coef k fast slow U =
      (monomialBasis d).coord U (gaussianCovarianceJointCumulant G X) := by
    simp only [torusFirstTreesMovingChartCoefficient, hout, R, G, chart, X, word,
      torusFirstTreesMovingPairedInput_eq_ordered, torusFirstTreesLocalConnectedInput, Function.comp_apply]
  have ha (v : Fin (r+1)) :
      (-1 : ℂ)^(edges v).length * a v = coef v * ((edges v).map k).prod := by
    dsimp only [a]
    rw [← mul_assoc, ← mul_pow]
    simp
  have h := movingFirstSourceCombinedRowsCumulant_eq_signedChart L M fast slow heven scale c
    site C p fat hs a
  change ExteriorAlgebra.map (gaussianDiagonalScale (torusFirstTreesPlanarOutputSign (d := d)))
    (gaussianCovarianceJointCumulant G (fun v =>
      torusFirstTreesLocalConnectedInput chart out' (c / Real.sqrt scale) (c * Real.sqrt scale)
        (word v) ((-1 : ℂ) ^ (edges v).length * a v) slow)) =
      movingFirstSourceCombinedRowsCumulant L M fast slow scale c site
        (fun v => (p v).combined (fat v)) a at h
  simp_rw [ha] at h
  rw [hc, ← initialEndpoint_diagonal_coordinate]
  exact congrArg ((monomialBasis d).coord U) h

/-- A projected moving connected coefficient converges to the signed
planar source coefficient on every common lifted edge tuple. -/
theorem torusFirstTrees_movingProjectedCoefficient_tendsto_combined
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape) (hT : ∀ i, T i ∈ A.tori)
    (hscale : Tendsto (fun i => ((T i).scale : ℝ)) l atTop)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights firstParametersProfile.toFun (2 * C.scale) k)
    (y : ι → Fin 3 → ℂ)
    (hy₀ : ∀ i, y i 0 = 1) (hy₁ : ∀ i, ‖y i 1‖ = 1) (hy₂ : ∀ i, ‖y i 2‖ = 1)
    {d r : ℕ} (L : ℕ+) (M : Dimers.PlaneHoneycombMatching) (c : ℝ)
    (site : Fin d → HexCoord) (S : Finset HexCoord)
    (p : Fin (r+1) → TorusFirstTreesPlanarInput) (fat : Fin (r+1) → Bool)
    (hs : ∀ v, (p v).support.image Prod.fst ⊆ S)
    (P : ∀ i, Fin (r+1) → RGTorusPattern (T i))
    (hproj : ∀ᶠ i in l, ∀ v, (((p v).edgesInChart S (hs v)).map
      (fun e => rgPlanarEdgeOrbit (T i) (blackVertex (torusFirstTreesChartCoordinate S e.1),
        whiteVertex (torusFirstTreesChartCoordinate S e.2)))).Perm (P i v).val.toList)
    (coef : Fin (r+1) → ℂ) (U : Finset (Fin (2*d))) :
    let out := torusFirstTreesMovingPhysicalOutput site
    let mf := movingFastCovarianceSymbol (sourceFastSetup F q)
    let ms := K.externalMultiplier q
    let rB := c / Real.sqrt C.scale
    let rW := c * Real.sqrt C.scale
    let a v := (-1 : ℂ) ^ ((p v).edgesInChart S (hs v)).length *
      (coef v * (((p v).edgesInChart S (hs v)).map (fun e =>
        rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1)
          (blackVertex (torusFirstTreesChartCoordinate S e.1),
            whiteVertex (torusFirstTreesChartCoordinate S e.2)))).prod)
    Tendsto (fun i => (∏ j ∈ U, torusFirstTreesPlanarOutputSign j) *
      ((∏ j ∈ U, torusFirstTreesLocalOutputGauge (y i) (out j))⁻¹ *
        (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance (T i) (y i) mf)
            (fun v => torusFirstTreesMovingSiteInput K.weights (y i) ms rB rW
              (quotientHex (rgPeriodLattice (T i).basis) ∘ out) (P i v) (coef v))))) l
      (𝓝 ((monomialBasis d).coord U (movingFirstSourceCombinedCumulant L M K q c site
        (fun v => (p v).combined (fat v)) a))) := by
  intro out mf ms rB rW a
  let ix := torusFirstTreesChartCoordinate S
  let edges v := (p v).edgesInChart S (hs v)
  let k (e : Fin _ × Fin _) := rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1)
    (blackVertex (ix e.1), whiteVertex (ix e.2))
  have h := torusFirstTrees_movingProjectedCoefficient_tendsto_of_movingClass A T hT hscale
    F K q hfast firstParametersProfile hsmall hprofile y hy₀ hy₁ hy₂
    ix out rB rW P edges coef (fun v => (p v).edgesInChart_adj S (hs v)) hproj U
  have he := torusFirstTreesMovingChartCoefficient_eq_combinedRows L M
    (K.covariance.kernel q) (K.externalKernel q) (K.movingExternalKernel_even_of_profile q hsmall hprofile)
    C.scale c site S p fat hs coef k U
  dsimp only at h he
  rw [movingFirstSourceCombinedRowsCumulant_eq_planar K q L M c site _ a] at he
  rw [← he]
  exact h.const_mul (∏ j ∈ U, torusFirstTreesPlanarOutputSign j)

end TiltedIsing.Impl.RG
