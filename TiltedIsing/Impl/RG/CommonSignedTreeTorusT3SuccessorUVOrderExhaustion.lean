-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorMaskedGaussianUVSeed
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusVacuumPlanarSumWindowConnected
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVAnalytic
import all TiltedIsing.Impl.RG.CommonSignedTreeTorusUVShell
import Mathlib.Tactic

/-! # Exhausting the formal order of the incoming UV interaction -/

public section

namespace TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor

open Classical Filter Grassmann Lozenge Transfer Weak51
open scoped FirstSourceGaussianBanach Topology

attribute [local instance] uvExternalBoundedSMul uvExternalContinuousSMul

noncomputable local instance orderExhaustionRing (n : ℕ) : IsTopologicalRing (Algebra n) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing (Algebra n) inferInstance

local notation "H[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "J[" T "," E "]" => Finset.image (rgPlanarEdgeOrbit T ∘ torusFirstStepSourceEdge) E

/-- With all primitive inputs retained on the fixed torus, the independent
order cutoff uses the exact bare insertion in the effective covariance. -/
theorem physicalT3OuterLogOrderAtInputs_univ_eq_logCoefficient
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    {n : ℕ} (C : Matrix (Fin (Fintype.card H[T])) (Fin (Fintype.card H[T])) ℂ)
    (L : GeneratorSpace (Fintype.card H[T]) →ₗ[ℂ] GeneratorSpace n) (k : ℕ) :
    let V := physicalTorusUVBareSiteInsertion D β ξ hT cut y J[T,E] (torusFirstStepProjectSources T E X)
    physicalT3OuterLogOrderAtInputs D β ξ hT cut y X Finset.univ C L k =
      firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
        ((externalCovarianceFunctional C).comp
          (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) V) k := by
  intro V
  let Y := physicalTorusOuterSiteInput D β ξ hT cut y (J := J[T,E]) (torusFirstStepProjectSources T E X)
  have hV : (∑ p : ↥(Finset.univ : Finset (TorusFirstTreesInput T J[T,E])), Y p.val) = V :=
    Finset.sum_coe_sort Finset.univ Y
  exact congrArg (fun U => firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) U) k) hV

private theorem uvOrder_even
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    {E : Finset CoefficientRgEdge} (X : CoefficientRgFiniteSource E)
    (inputs : Finset (TorusFirstTreesInput T J[T,E]))
    (C : Matrix (Fin (Fintype.card H[T])) (Fin (Fintype.card H[T])) ℂ)
    (L : GeneratorSpace (Fintype.card H[T]) →ₗ[ℂ] GeneratorSpace G.modes) (k : ℕ) :
    GrassmannEven (physicalT3OuterLogOrderAtInputs D β ξ hT cut y X inputs C L k) := by
  cases k with
  | zero => simp [physicalT3OuterLogOrderAtInputs, firstSourceOrdinaryLogCoefficient, GrassmannEven]
  | succ k =>
    rw [physicalT3OuterLogOrderAtInputs_eq_sitePolynomial D β ξ hT cut y G A X inputs C L k]
    apply grassmannEven_sum
    intro h _
    rw [physicalT3OuterSiteEmission_eq_emittedWord]
    apply GrassmannEven.smul
    exact grassmannEven_of_mem_exteriorPower (physicalT3OuterEmittedDegree_even h.val)
      (ExteriorAlgebra.ιMulti_range ℂ _ ⟨_, rfl⟩)

private theorem even_siteExp {n : ℕ} (U : Algebra n) (hu : GrassmannEven U) :
    GrassmannEven (NormedSpace.exp U) := by
  let P := parityMap (GeneratorSpace n)
  have hP : P U = U := (grassmannEven_iff_parityMap _).mp hu
  apply (grassmannEven_iff_parityMap _).mpr
  change P (NormedSpace.exp U) = NormedSpace.exp U
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U
  exact ((hs.map P P.toLinearMap.continuous_of_finiteDimensional).congr_fun
    (fun k => by
      change ((k.factorial : ℂ)⁻¹) • U ^ k = P (((k.factorial : ℂ)⁻¹) • U ^ k)
      rw [map_smul, map_pow, hP])).unique hs

private theorem bareSiteInsertion_even
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    {J : Finset (RGTorusEdgeOrbit T)} (X : RGTorusEdgeOrbit T → ℂ) :
    GrassmannEven (physicalTorusUVBareSiteInsertion D β ξ hT cut y J X) := by
  unfold physicalTorusUVBareSiteInsertion
  apply grassmannEven_sum
  intro p _
  apply GrassmannEven.smul
  let w := torusFirstTreesPatternWord (torusFirstTreesInputPattern p)
  let v (i : Fin w.length) : GeneratorSpace (Fintype.card H[T]) :=
    if (w.get i).2 = 0 then whiteVector (w.get i).1 else blackVector (w.get i).1
  have hWord : (w.map fun q => ExteriorAlgebra.ι ℂ
      (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod =
      ExteriorAlgebra.ιMulti ℂ w.length v := by
    rw [ExteriorAlgebra.ιMulti_apply]
    exact congrArg List.prod (List.ofFn_getElem_eq_map w _).symm
  rw [hWord]
  exact grassmannEven_of_mem_exteriorPower
    (torusFirstTreesPatternWord_length_even (torusFirstTreesInputPattern p))
    (ExteriorAlgebra.ιMulti_range ℂ _ ⟨v, rfl⟩)

/-- The same full connected orders give the scalar of a finite shell
and the centered normalized interaction in its retained algebra. -/
theorem shellMoment_eq_centeredOrders_of_summable
    {n m : ℕ} (C : Matrix (Fin n) (Fin n) ℂ)
    (L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (U : Algebra n) :
    let order := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
      ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) U)
    let Y := finiteVolumeShellMoment C LinearMap.id L (NormedSpace.exp U)
    let M := ∑' k, order k
    let a := grassmannScalarPart m
    Summable (fun k => ‖order k‖) → (∀ k, GrassmannEven (order k)) →
    a Y = Complex.exp (a M) ∧
      finiteVolumeConnectedInteraction ((a Y)⁻¹ • Y) = M - a M • 1 := by
  intro order Y M a hSum hEven
  let F : Algebra n →L[ℂ] Algebra m := ((externalCovarianceFunctional C).comp
    (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap).toContinuousLinearMap
  have hF : F 1 = 1 := by
    change externalCovarianceFunctional C (ExteriorAlgebra.map (LinearMap.id.prod L) 1) = 1
    rw [map_one]
    simp [← externalCovarianceFunctional_doubled]
  have hEval : Y = F (NormedSpace.exp U) := rfl
  rw [hEval]
  exact vacuumPlanarWindow_normalizedInteraction_eq_centeredOrders_of_summable F hF U hSum hEven

private theorem tendsto_centeredOrders_add
    {n : ℕ} (order : ℕ → Algebra n) (hZero : order 0 = 0)
    (hSum : Summable (fun k => ‖order k‖)) (J : Algebra n) :
    let a := grassmannScalarPart n
    let M := ∑' k, order k
    Tendsto (fun H : Finset ℕ =>
      (∑ k ∈ H, order (k+1)) - a (∑ k ∈ H, order (k+1)) • 1 + J)
      atTop (𝓝 (M - a M • 1 + J)) := by
  intro a M
  have hTail := (summable_nat_add_iff 1).2 hSum
  have hTailSum : HasSum (fun k : ℕ => order (k+1)) M := by
    unfold M
    rw [hSum.of_norm.tsum_eq_zero_add, hZero, zero_add]
    exact hTail.of_norm.hasSum
  have hOrders : Tendsto (fun H : Finset ℕ => ∑ k ∈ H, order (k+1)) atTop (𝓝 M) :=
    hTailSum
  have hScalar := (a.continuous_of_finiteDimensional.tendsto M).comp hOrders
  exact (hOrders.sub (hScalar.smul tendsto_const_nhds)).add tendsto_const_nhds

/-- After the UV images have converged, taking every primitive input
and exhausting the formal UV orders recovers the full normalized
depth-zero interaction under absolute convergence of the effective
site log orders. The residual diagonal is included in every cutoff. -/
theorem tendsto_uvPreparedSeed_of_summable_absorbedOrders
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (S : LastModeMovingCoordinates T G.twist) (O : AdaptedInfraredCutoffData)
    (cut : TorusFirstStepCutoff) (r : ℝ) {E : Finset CoefficientRgEdge}
    (X : CoefficientRgFiniteSource E) (V : JetKernel (movingNativeChart O).shell.p)
    (hFactors : ∀ i, physicalTorusUVJetFactor G S O 0 i ≠ 0) :
    let A := movingNativeChart O
    let C := physicalTorusUVEffectiveSiteCovariance G S O cut r G.sites 0
    let L := physicalTorusUVRetainedSiteMap G S O cut r G.sites 0
    let D₀ := preparedUVResidualDiagonal G S O 0
    let Z := physicalTorusCompensatedUVPolynomial D β ξ hT G S O cut r G.sites E
    let order := physicalT3OuterLogOrderAtInputs D β ξ hT cut G.twist X Finset.univ C L
    let sectionOf (orders : Finset ℕ) : UVQuotientCutoff T E := ⟨Finset.univ, orders⟩
    Summable (fun k => ‖order k‖) →
    Tendsto (fun orders => quotientExteriorEvaluation G A ((sectionOf orders).emittedDegrees G)
      ((sectionOf orders).pointwise D β ξ hT cut G.twist G C L D₀ X))
      atTop (𝓝 (preparedInteraction G A V Z 0 X)) := by
  intro A C L D₀ Z order sectionOf hSum
  let U := physicalTorusUVBareSiteInsertion D β ξ hT cut G.twist J[T,E]
    (torusFirstStepProjectSources T E X)
  let Y := physicalTorusUVAbsorbedSiteField D β ξ hT G S O cut r G.sites X 0
  let a := grassmannScalarPart G.modes
  let c := firstSourceOrdinaryLogCoefficient (firstSourceExternalMomentSeries
    ((externalCovarianceFunctional C).comp (ExteriorAlgebra.map (LinearMap.id.prod L)).toLinearMap) U)
  have hOrder (k : ℕ) : order k = c k :=
    physicalT3OuterLogOrderAtInputs_univ_eq_logCoefficient D β ξ hT cut G.twist X C L k
  have hEven (k : ℕ) : GrassmannEven (order k) :=
    uvOrder_even D β ξ hT cut G.twist G A X Finset.univ C L k
  have hSumC : Summable (fun k => ‖c k‖) := hSum.congr (fun k => congrArg norm (hOrder k))
  have hEvenC (k : ℕ) : GrassmannEven (c k) := hOrder k ▸ hEven k
  have hResum := shellMoment_eq_centeredOrders_of_summable C L U hSumC hEvenC
  change a Y = Complex.exp (a (∑' k, c k)) ∧
    connected G Y = (∑' k, c k) - a (∑' k, c k) • 1 at hResum
  simp only [← hOrder] at hResum
  have hYeven : GrassmannEven Y := shellMoment_even C LinearMap.id L
    (even_siteExp U (bareSiteInsertion_even D β ξ hT cut G.twist _))
  have hPrepared := preparedInteraction_zero_eq_absorbed_and_residual D β ξ hT G S O cut r G.sites
    X V hFactors hYeven (hResum.1.trans_ne (Complex.exp_ne_zero _))
  change preparedInteraction G A V Z 0 X = bilinearForm G.modes (Matrix.diagonal D₀) + connected G Y
    at hPrepared
  have hZero : order 0 = 0 := by rw [hOrder]; simp [c, firstSourceOrdinaryLogCoefficient]
  let J := bilinearForm G.modes (Matrix.diagonal D₀)
  have hCenter := tendsto_centeredOrders_add order hZero hSum J
  rw [hPrepared, hResum.2, add_comm (bilinearForm G.modes (Matrix.diagonal D₀))]
  refine hCenter.congr (fun orders => ?_)
  exact (UVQuotientCutoff.pointwise_exterior_eq_centeredLog_add_diagonal
    D β ξ hT cut G.twist G A (sectionOf orders) X C L D₀).symm

end TiltedIsing.Impl.RG.Packet3.PhysicalT3Successor
