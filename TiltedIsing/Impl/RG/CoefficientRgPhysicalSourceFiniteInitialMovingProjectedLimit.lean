-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFiniteInitialMovingProjected
import TiltedIsing.Impl.RG.TorusFirstTreesProjectedSiteCumulant

/-! # Limit of a projected moving paired coefficient

The short-lift argument of the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] keeps the physical output
phase. In the chart the two slow colours evaluate the same row at their
respective oriented displacements.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open Lozenge Grassmann Filter Topology

/-- A paired cumulant in the local, phase-removed coordinates. -/
noncomputable def torusFirstTreesMovingChartCoefficient
    {n d r : ℕ} (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex)
    (rB rW : ℝ) (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (k : Fin n × Fin n → ℂ) (fast slow : HexCoord → ℂ)
    (U : Finset (Fin (2*d))) : ℂ :=
  let R := torusFirstStepModeCoordinates
  let V := torusFirstTreesLocalConnectedField (R ∘ site)
    (fun j => (R (out j).1, (out j).2)) rB rW slow
  let G : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => fast (R (site i) - R (site j))
  (monomialBasis d).coord U (gaussianCovarianceJointCumulant G (fun v =>
    torusFirstTreesMovingPairedInput (edges v) (coef v)
      (fun e => V (e.1, true)) (fun e => V (e.2, false)) k))

/-- In the common lift the projected finite coefficient is precisely the
sampled chart coefficient after removal of the unit output phase. -/
theorem torusFirstTrees_movingSiteCoefficient_eq_chart_of_edges
    {T : RGTorusShape} {n d r : ℕ} (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (hy₀ : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (mFast mSlow : ℝ × ℝ → ℂ)
    (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (P : Fin r → RGTorusPattern T)
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v →
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (hproj : ∀ v, ((edges v).map (fun e => rgPlanarEdgeOrbit T
      (blackVertex (site e.1), whiteVertex (site e.2)))).Perm (P v).val.toList)
    (U : Finset (Fin (2*d))) :
    let K (e : Fin n × Fin n) := rgPlanarBerezinEdgeCoefficient w (fun _ => 1)
      (blackVertex (site e.1), whiteVertex (site e.2))
    let phase := ∏ j ∈ U, torusFirstTreesLocalOutputGauge y (out j)
    phase⁻¹ * (monomialBasis d).coord U
      (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance T y mFast)
        (fun v => torusFirstTreesMovingSiteInput w y mSlow rB rW
          (quotientHex (rgPeriodLattice T.basis) ∘ out) (P v) (coef v))) =
      torusFirstTreesMovingChartCoefficient site out rB rW edges coef K
        (torusFirstStepMovingLocalRow T y mFast) (torusFirstStepMovingLocalRow T y mSlow) U := by
  intro K phase
  have he := torusFirstTrees_movingSiteCumulant_eq_localPeriodic_of_edges w y mFast mSlow
    site out rB rW P edges coef hadj hproj
  have hg := torusFirstTrees_movingPeriodicPairedCumulant_eq T w y hy₀ hy₁ hy₂ mFast mSlow
    site out rB rW edges coef hadj U
  dsimp only at he hg
  have hphase : phase ≠ 0 := by
    have hn : ‖phase‖ = 1 := by
      simp only [phase, norm_prod, torusFirstTrees_localOutputGauge_norm, Finset.prod_const_one]
    exact norm_ne_zero_iff.mp (hn ▸ one_ne_zero)
  rw [he, hg]
  change phase⁻¹ * (phase * _) = _
  rw [← mul_assoc, inv_mul_cancel₀ hphase, one_mul]
  rfl

/-- Collect the scalar edge factors while retaining the order of both endpoints. -/
theorem torusFirstTreesMovingPairedInput_eq_ordered
    {n d : ℕ} (es : List (Fin n × Fin n)) (coef : ℂ)
    (V : Fin n × Bool → GeneratorSpace n × GeneratorSpace d) (k : Fin n × Fin n → ℂ) :
    torusFirstTreesMovingPairedInput es coef (fun e => V (e.1,true)) (fun e => V (e.2,false)) k =
      (coef * (es.map k).prod) •
        (((es.flatMap fun e => [(e.1,true),(e.2,false)]).map fun x =>
          ExteriorAlgebra.ι ℂ (V x)).prod) := by
  unfold torusFirstTreesMovingPairedInput
  rw [← smul_smul]
  congr 1
  induction es with
  | nil => simp
  | cons e es ih =>
    simp [List.flatMap_cons, ih, mul_assoc, smul_smul, mul_comm (k e)]

/-- Continuity of the full, phase-removed physical paired coefficient. -/
theorem torusFirstTreesMovingChartCoefficient_continuous
    {n d r : ℕ} (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex)
    (rB rW : ℝ) (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (k : Fin n × Fin n → ℂ) (U : Finset (Fin (2*d))) :
    Continuous fun p : (HexCoord → ℂ) × (HexCoord → ℂ) =>
      torusFirstTreesMovingChartCoefficient site out rB rW edges coef k p.1 p.2 U := by
  let Y := (HexCoord → ℂ) × (HexCoord → ℂ)
  let R := torusFirstStepModeCoordinates
  let V (p : Y) := torusFirstTreesLocalConnectedField (R ∘ site)
    (fun j => (R (out j).1,(out j).2)) rB rW p.2
  let G (p : Y) : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => p.1 (R (site i) - R (site j))
  let word (v : Fin r) := (edges v).flatMap fun e => [(e.1,true),(e.2,false)]
  have hf (x : HexCoord) : Continuous (fun p : Y => p.1 x) :=
    (continuous_apply x).comp continuous_fst
  have hs (x : HexCoord) : Continuous (fun p : Y => p.2 x) :=
    (continuous_apply x).comp continuous_snd
  have hfast (x : Fin n × Bool) (i : Fin (2*n)) : Continuous fun p => (V p x).1 i := by
    rcases x with ⟨i',b⟩
    cases b <;> exact continuous_const
  have hext (x : Fin n × Bool) (i : Fin (2*d)) : Continuous fun p => (V p x).2 i := by
    rcases x with ⟨j,b⟩
    cases b <;> by_cases hi : (out i).2 = true
    · simpa [V, torusFirstTreesLocalConnectedField, hi] using
        (continuous_const : Continuous fun _ : Y => (0 : ℂ))
    · simpa [V, torusFirstTreesLocalConnectedField, hi] using
        (hs (R (site j) - R (out i).1)).const_mul (rW : ℂ)
    · simpa [V, torusFirstTreesLocalConnectedField, hi] using
        (hs (R (out i).1 - R (site j))).const_mul (-(rB : ℂ))
    · simpa [V, torusFirstTreesLocalConnectedField, hi] using
        (continuous_const : Continuous fun _ : Y => (0 : ℂ))
  have h := gaussianCovarianceJointCumulant_orderedWords_coordinate_continuous G
    (fun i j => hf (R (site i) - R (site j))) (fun _ x p => V p x)
    (fun _ x i => hfast x i) (fun _ x i => hext x i) word
    (fun v _ => coef v * ((edges v).map k).prod) (fun _ => continuous_const) U
  simpa only [torusFirstTreesMovingChartCoefficient, torusFirstTreesMovingPairedInput_eq_ordered,
    G, V, word] using h

/-- For a moving class and a fixed projected edge tuple, the exact
phase-removed finite coefficient converges to its planar paired chart
value along bounded-shape cofinal tori with varying twists. -/
theorem torusFirstTrees_movingProjectedCoefficient_tendsto_of_movingClass
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ)
    {ι : Type*} {l : Filter ι} (T : ι → RGTorusShape) (hT : ∀ i, T i ∈ A.tori)
    (hscale : Tendsto (fun i => ((T i).scale : ℝ)) l atTop)
    {C : FirstStepFamilyConstants} (F : DressedDispersionSourceFastFamily)
    (K : FirstStepFamilyData (DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar) C)
    (q : DressedSourceParameter F.toSmall.s₀.1 F.toSmall.bStar)
    (hfast : ∀ x, K.covariance.kernel q x = dressedSourceFastSpatialMatrixElement F q x)
    (P₀ : FirstParametersProfile)
    (hsmall : 2 * C.scale < firstIntegrationBoundaryScale K.weights)
    (hprofile : ∀ k, K.externalMultiplier q k =
      firstStepFamilyPeriodicExternal K.weights P₀.toFun (2 * C.scale) k)
    (y : ι → Fin 3 → ℂ)
    (hy₀ : ∀ i, y i 0 = 1) (hy₁ : ∀ i, ‖y i 1‖ = 1) (hy₂ : ∀ i, ‖y i 2‖ = 1)
    {n d r : ℕ} (site : Fin n → HexCoord) (out : Fin (2*d) → HexVertex) (rB rW : ℝ)
    (P : ∀ i, Fin r → RGTorusPattern (T i))
    (edges : Fin r → List (Fin n × Fin n)) (coef : Fin r → ℂ)
    (hadj : ∀ v e, e ∈ edges v →
      honeycomb.Adj (blackVertex (site e.1)) (whiteVertex (site e.2)))
    (hproj : ∀ᶠ i in l, ∀ v, ((edges v).map (fun e => rgPlanarEdgeOrbit (T i)
      (blackVertex (site e.1), whiteVertex (site e.2)))).Perm (P i v).val.toList)
    (U : Finset (Fin (2*d))) :
    let mf := movingFastCovarianceSymbol (sourceFastSetup F q)
    let ms := K.externalMultiplier q
    let k (e : Fin n × Fin n) := rgPlanarBerezinEdgeCoefficient K.weights (fun _ => 1)
      (blackVertex (site e.1), whiteVertex (site e.2))
    Tendsto (fun i =>
      (∏ j ∈ U, torusFirstTreesLocalOutputGauge (y i) (out j))⁻¹ *
        (monomialBasis d).coord U
          (gaussianCovarianceJointCumulant (torusFirstTreesMovingSiteCovariance (T i) (y i) mf)
            (fun v => torusFirstTreesMovingSiteInput K.weights (y i) ms rB rW
              (quotientHex (rgPeriodLattice (T i).basis) ∘ out) (P i v) (coef v)))) l
      (𝓝 (torusFirstTreesMovingChartCoefficient site out rB rW edges coef k
        (K.covariance.kernel q) (K.externalKernel q) U)) := by
  intro mf ms k
  have hf : Tendsto (fun i => torusFirstStepMovingLocalRow (T i) (y i) mf) l
      (𝓝 (K.covariance.kernel q)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply torusFirstStepMovingLocalRow_tendsto_of_latticeFourier A T hT hscale
      (K.covariance.kernel q) _ _ C.rowExponent_pos (K.fastSpatialWeightedMass q).1 y x
    intro p _
    simp_rw [hfast]
    exact movingFastSpatialMatrixElement_latticeFourier F q p
  have hs : Tendsto (fun i => torusFirstStepMovingLocalRow (T i) (y i) ms) l
      (𝓝 (K.externalKernel q)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply torusFirstStepMovingLocalRow_tendsto_of_latticeFourier A T hT hscale
      (K.externalKernel q) _ _ C.externalExponent_pos (K.external_summable q) y x
    intro p hp
    simpa [ms, FirstStepFamilyData.externalKernelOfOrder] using
      K.externalKernelOfOrder_latticeFourier_of_periodicExternal q 0 P₀ hsmall hprofile p hp
  have h := ((torusFirstTreesMovingChartCoefficient_continuous site out rB rW edges coef k U).tendsto
    (K.covariance.kernel q, K.externalKernel q)).comp (hf.prodMk_nhds hs)
  apply h.congr'
  filter_upwards [hproj] with i hi
  exact (torusFirstTrees_movingSiteCoefficient_eq_chart_of_edges K.weights (y i)
    (hy₀ i) (hy₁ i) (hy₂ i) mf ms site out rB rW (P i) edges coef hadj hi U).symm

end TiltedIsing.Impl.RG
