-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepSpatialInsertion
public import TiltedIsing.Impl.RG.TorusFirstStepSpatialLog
import Mathlib.Tactic

/-! # Analytic fast integration on the original torus insertion -/

public section
open Classical
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-- The actual unweighted interaction and free source have zero
Grassmann scalar part and are nilpotent before Fourier substitution. -/
theorem torusFirstStep_rgInsertion_isNilpotent {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ)
    (source : RGTorusEdgeOrbit T → ℂ) :
    IsNilpotent (torusFirstStepRGInsertion A β ξ T hT w y source) := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have ha := rgBerezinFreeSource_even_scalar (T := T) w y source
  have h₀ := rgBerezinFreeSource_even_scalar (T := T) w y (fun _ => 0)
  have hp : GrassmannEven (rgBerezinPatternPotential A β ξ T hT w y source) ∧
      grassmannScalarPart n (rgBerezinPatternPotential A β ξ T hT w y source) = 0 := by
    unfold rgBerezinPatternPotential
    exact ⟨GrassmannEven.finset_sum Finset.univ _ (fun P _ =>
      (rgBerezinPatternTerm_even_scalar A β ξ hT w y source P).1),
      grassmannScalarPart_finset_sum_eq_zero Finset.univ _ (fun P _ =>
        (rgBerezinPatternTerm_even_scalar A β ξ hT w y source P).2)⟩
  apply grassmannEven_zeroScalar_isNilpotent
  · intro U hU
    unfold torusFirstStepRGInsertion
    simp [ha.1 U hU,hp.1 U hU,h₀.1 U hU]
  · unfold torusFirstStepRGInsertion
    rw [map_sub,map_add,ha.2,hp.2,h₀.2]
    simp

private theorem exp_eq_nilpotent {B : Type*} [NormedRing B] [Algebra ℚ B]
    (x : B) (h : IsNilpotent x) : NormedSpace.exp x = IsNilpotent.exp x := by
  obtain ⟨k,hk⟩ := h
  rw [NormedSpace.exp_eq_tsum_rat,IsNilpotent.exp_eq_sum hk]
  refine tsum_eq_sum (s := Finset.range k) (fun i hi => ?_)
  have hki : k ≤ i := by simpa using hi
  simp [pow_eq_zero_of_le hki hk]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized fast polynomial from the actual unnormalized
Berezin integrand is the exponential of the signed spatial connected
logarithm mapped to the retained slow fields. This helper uses the absolute Taylor bound
at the selected cutoff (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {d : ℕ} (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c ρ : ℝ) (hc : c ≠ 0) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (F : Finset (RGTorusEdgeOrbit T)) (source : RGTorusEdgeOrbit T → ℂ)
    (hsupport : ∀ e ∉ F, source e = 0) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (hfinite : let base (p : TorusFirstTreesInput T F) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar A β ξ hT D.cutoff.weights y p
      (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
          (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
            ‖torusFirstTreesBaseSiteTupleCoefficient D y c out i.2 base U‖)) /
          ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
    let rB := c / Real.sqrt D.cutoff.d.1
    let rW := c * Real.sqrt D.cutoff.d.1
    let w := D.cutoff.weights
    let base (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT w y p
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput D y rB rW out
      (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor source p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := (monomialBasis d).coord ∅ W
    let V := W - C₀ • 1
    let S := torusFirstStepSpatialOutputToRetained D y rB rW out
    let Y := ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D.cutoff y)
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (IsNilpotent.exp (torusFirstStepRGInsertion A β ξ T hT w y source)))
    firstStepGaussianConvolutionPartial n k (torusFirstTreesActualFastModeCovariance D.cutoff y)
      Y = NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V) : Algebra k) ∧
      (monomialBasis d).coord ∅ V = 0 := by
  intro n k rB rW w base X C f W C₀ V S Y
  let J := torusFirstStepSpatialFastSlowMap D y rB rW out
  let H := torusFirstStepSiteFastSlowMap T D.cutoff y
  let G := torusFirstTreesActualFastModeCovariance (T := T) D.cutoff y
  let U := torusFirstStepRGInsertion A β ξ T hT w y source
  have hd := (Real.sqrt_pos.mpr D.cutoff.d.property).ne'
  have hrB : rB ≠ 0 := div_ne_zero hc hd
  have hrW : rW ≠ 0 := mul_ne_zero hc hd
  have hX : ExteriorAlgebra.map J (∑ p, X p) = ExteriorAlgebra.map H U := by
    simpa only [J,X,base,U,mul_assoc] using torusFirstStep_spatialInsertion_eq A β ξ hT D y
      rB rW hrB hrW out hsep F source hsupport
  have hG : G.transpose = G := by
    unfold G torusFirstTreesActualFastModeCovariance
    exact Matrix.diagonal_transpose _
  have hsplit : (firstStepJointGeneratorSplit n k).comp
      ((torusFirstTreesActualConvolutionFieldLift D.cutoff y).comp
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap) = H := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift
      (torusFirstStepRetainedModeEmbedding T D.cutoff y)
      (torusFirstStepActualGrassmannFourierEquiv T y v)
  have hY : ExteriorAlgebra.map (firstStepJointGeneratorSplit n k) Y =
      ExteriorAlgebra.map J (NormedSpace.exp (∑ p, X p)) := by
    have hnorm (j) := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map J)
      (ExteriorAlgebra.map J).toLinearMap.continuous_of_finiteDimensional j (by
        simpa only [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] using
          (edist_lt_top j (0 : GaussianExternalAlgebra n d)))
    have hnorm' := NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map H)
      (ExteriorAlgebra.map H).toLinearMap.continuous_of_finiteDimensional U (by
        simpa only [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] using
          (edist_lt_top U (0 : Algebra n)))
    rw [hnorm _,hX,← hnorm',exp_eq_nilpotent U (torusFirstStep_rgInsertion_isNilpotent
      A β ξ hT w y source)]
    unfold Y
    rw [← AlgHom.comp_apply,ExteriorAlgebra.map_comp_map,← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map,LinearMap.comp_assoc,hsplit]
  have hlog := torusFirstStep_spatialExpLog_of_absoluteTaylor D y c ρ hρ out base source hsource hfinite
  dsimp only at hlog
  refine ⟨?_,hlog.2.1⟩
  change firstStepGaussianConvolutionPartial n k G _ = _
  rw [firstStepGaussianConvolutionPartial_eq_external G hG,hY]
  have hfun := torusFirstStep_spatialFastFunctional_eq D.cutoff y S (NormedSpace.exp (∑ p, X p))
  dsimp only at hfun
  rw [show externalCovarianceFunctional G (ExteriorAlgebra.map J (NormedSpace.exp (∑ p, X p))) =
      ExteriorAlgebra.map S (externalCovarianceFunctional C (NormedSpace.exp (∑ p, X p))) from hfun]
  rw [show externalCovarianceFunctional C (NormedSpace.exp (∑ p, X p)) =
      NormedSpace.exp (C₀ • 1 + V) from hlog.1]
  rw [NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (ExteriorAlgebra.map S)
    (ExteriorAlgebra.map S).toLinearMap.continuous_of_finiteDimensional _ (by
      simpa only [NormedSpace.expSeries_radius_eq_top,Metric.mem_eball] using
        (edist_lt_top (C₀ • 1 + V) (0 : Algebra d)))]
  simp [map_add,map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The normalized fast polynomial from the actual unnormalized
Berezin integrand is the exponential of the signed spatial connected
logarithm mapped to the retained slow fields, with the slow quadratic
factor placed separately. This helper uses the absolute Taylor bound
at the selected cutoff (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_actualFastLog_of_absoluteTaylor {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {d : ℕ} (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (c ρ : ℝ) (hc : c ≠ 0) (hρ : 0 ≤ ρ)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (F : Finset (RGTorusEdgeOrbit T)) (source : RGTorusEdgeOrbit T → ℂ)
    (hsupport : ∀ e ∉ F, source e = 0) (hsource : ∀ e, ‖source e‖ ≤ ρ)
    (hfinite : let base (p : TorusFirstTreesInput T F) :=
        torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
          torusFirstTreesInputBaseScalar A β ξ hT D.cutoff.weights y p
      (∑' i : FirstTreeInputTupleIndex (TorusFirstTreesInput T F),
        (∑' m : RGTorusEdgeOrbit T →₀ ℕ, ∑ U : Finset (Fin (2*d)), ENNReal.ofReal
          (torusFirstTreesSourceCoefficient i.2 m * ρ^(m.sum (fun _ k => k)) *
            ‖torusFirstTreesBaseSiteTupleCoefficient D y c out i.2 base U‖)) /
          ((i.1+1).factorial : ℝ≥0∞)) ≠ ⊤) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
    let rB := c / Real.sqrt D.cutoff.d.1
    let rW := c * Real.sqrt D.cutoff.d.1
    let w := D.cutoff.weights
    let base (p : TorusFirstTreesInput T F) :=
      torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        torusFirstTreesInputBaseScalar A β ξ hT w y p
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput D y rB rW out
      (torusFirstTreesInputPattern p) (base p * torusFirstTreesInputSourceFactor source p)
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
    let W := ∑' j, firstSourceOrdinaryLogCoefficient f j
    let C₀ := (monomialBasis d).coord ∅ W
    let V := W - C₀ • 1
    let S := torusFirstStepSpatialOutputToRetained D y rB rW out
    let Y := ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D.cutoff y)
      (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
        (IsNilpotent.exp (torusFirstStepRGInsertion A β ξ T hT w y source)))
    let Q := bilinearExp k (torusFirstTreesActualSlowModeKernel D.cutoff y)
    firstStepGaussianConvolutionPartial n k (torusFirstTreesActualFastModeCovariance D.cutoff y)
      (Y * ExteriorAlgebra.map (torusFirstTreesSlowExteriorLift (n := n) (k := k)) Q) =
      NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V) : Algebra k) * Q ∧
      (monomialBasis d).coord ∅ V = 0 := by
  intro n k rB rW w base X C f W C₀ V S Y Q
  have h := torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor A β ξ hT D y c ρ hc hρ
    out hsep F source hsupport hsource hfinite
  refine ⟨?_,h.2⟩
  let G := torusFirstTreesActualFastModeCovariance (T := T) D.cutoff y
  have hG : G.transpose = G := by
    unfold G torusFirstTreesActualFastModeCovariance
    exact Matrix.diagonal_transpose _
  rw [firstStepGaussianConvolutionPartial_mul_slow G hG]
  exact congrArg (fun z : Algebra k => z * Q) h.1

end TiltedIsing.Impl.RG
