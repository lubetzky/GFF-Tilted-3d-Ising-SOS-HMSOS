-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepActualFastLog
public import TiltedIsing.Impl.RG.TorusFirstStepActualBerezinLog
public import TiltedIsing.Impl.RG.TorusFirstStepSlowOutputClauses
public import TiltedIsing.Impl.RG.TorusFirstStepFastCarrierRestriction
public import TiltedIsing.Impl.RG.TorusFirstStepImageCoordinateAssembly
public import TiltedIsing.Impl.RG.TorusFirstStepImageTorusMass
import Mathlib.Tactic

/-! # The slow moments of the torus first step, order by order

The first clause of `TorusFirstStepSlowOutputClauses` identifies, for every
cumulant order `r`, the slow image of the signed site term of order `r` with
the connected slow term of the Fourier-transformed insertion (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). `torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor`
proves the exponentiated identity; its proof goes through three maps of
exterior algebras (the spatial insertion, the spatial fast functional, the
fast/slow split) that are algebra maps or intertwine the Gaussian functional
on the whole algebra. Applied to `m`-th powers instead of the exponential they
give the identity of every moment, and since the ordinary logarithm
coefficient is a noncommutative polynomial in the moments, the identity of
every logarithm coefficient. This file proves these moment and coefficient
identities with the spatial output map `torusFirstStepSpatialOutputToRetained`
on the output fields.
-/

public section
open Classical
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-! ### Algebra maps and the ordinary logarithm coefficients -/

/-- An algebra map commutes with the ordinary logarithm coefficient of a
normalized power series: the coefficient is a polynomial in the coefficients
of the series with scalar coefficients. -/
theorem firstSourceOrdinaryLogCoefficient_map {B B' : Type*} [Ring B] [Algebra ℂ B]
    [Ring B'] [Algebra ℂ B'] (φ : B →ₐ[ℂ] B') (f : PowerSeries B) (n : ℕ) :
    φ (firstSourceOrdinaryLogCoefficient f n) =
      firstSourceOrdinaryLogCoefficient (PowerSeries.map φ.toRingHom f) n := by
  unfold firstSourceOrdinaryLogCoefficient
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [map_smul]
  congr 1
  rw [show (PowerSeries.map φ.toRingHom f - 1) ^ r = PowerSeries.map φ.toRingHom ((f - 1) ^ r) by
    rw [RingHom.map_pow, RingHom.map_sub, RingHom.map_one], PowerSeries.coeff_map]
  rfl

/-- The image of a normalized moment series under an algebra map. -/
theorem firstSourceExternalMomentSeries_map {A B B' : Type*} [Ring A] [Algebra ℂ A]
    [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    (φ : B →ₐ[ℂ] B') (E : A →ₗ[ℂ] B) (X : A) :
    PowerSeries.map φ.toRingHom (firstSourceExternalMomentSeries E X) =
      PowerSeries.mk (fun n => ((n.factorial : ℂ)⁻¹) • φ (E (X ^ n))) := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_mk]
  unfold firstSourceExternalMomentSeries
  rw [PowerSeries.coeff_mk]
  exact map_smul φ _ _

/-! ### The moment identity -/

set_option backward.isDefEq.respectTransparency false in
/-- **The slow moment identity.** For every power `m`, the spatial output map
applied to the external Gaussian moment of the spatial insertion is the
normalized fast expectation (`torusFirstStepSlowExpectation`) of the `m`-th
power of the Fourier-transformed insertion. This is the moment-level form of
`torusFirstStep_actualNormalizedFastLog_of_absoluteTaylor` (the proof of Theorem 5.15 [`thm:torus-first-step`]),
and it holds for all nonzero balance factors `rB, rW`. -/
theorem torusFirstStep_spatialMoment_eq_slowExpectation {Ξ : Type} [TopologicalSpace Ξ]
    {T : RGTorusShape} {d : ℕ} (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ)
    (hT : T ∈ A.tori) (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (rB rW : ℝ) (hrB : rB ≠ 0) (hrW : rW ≠ 0)
    (out : Fin (2*d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖)
    (F : Finset (RGTorusEdgeOrbit T)) (source : RGTorusEdgeOrbit T → ℂ)
    (hsupport : ∀ e ∉ F, source e = 0) (m : ℕ) :
    let w := D.cutoff.weights
    let base := torusFirstTreesInputBaseScalar (F := F) A β ξ hT w y
    let X (p : TorusFirstTreesInput T F) := torusFirstTreesPhysicalSiteInput D y rB rW out
      (torusFirstTreesInputPattern p)
      (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
        (base p * torusFirstTreesInputSourceFactor source p))
    let C := torusFirstTreesPhysicalSiteCovariance T D.cutoff y
    let S := torusFirstStepSpatialOutputToRetained D y rB rW out
    let U := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (torusFirstStepRGInsertion A β ξ T hT w y source)
    ExteriorAlgebra.map S (externalCovarianceFunctional C ((∑ p, X p) ^ m)) =
      torusFirstStepSlowExpectation T D.cutoff y (U ^ m) := by
  intro w base X C S U
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T D.cutoff y)
  let J := torusFirstStepSpatialFastSlowMap D y rB rW out
  let H := torusFirstStepSiteFastSlowMap T D.cutoff y
  let G := torusFirstTreesActualFastModeCovariance (T := T) D.cutoff y
  let I := torusFirstStepRGInsertion A β ξ T hT w y source
  let χ := torusFirstStepConvolutionCutoff T D.cutoff y
  let μ := torusFirstStepConvolutionSymbol T D.cutoff y
  have hX : ExteriorAlgebra.map J (∑ p, X p) = ExteriorAlgebra.map H I :=
    torusFirstStep_spatialInsertion_eq A β ξ hT D y rB rW hrB hrW out hsep F source hsupport
  have hG : G.transpose = G := Matrix.diagonal_transpose _
  have hsplit : (firstStepJointGeneratorSplit n k).comp
      ((torusFirstTreesActualConvolutionFieldLift D.cutoff y).comp
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap) = H := by
    apply LinearMap.ext
    intro v
    exact firstStepJointGeneratorSplit_colourLift
      (torusFirstStepRetainedModeEmbedding T D.cutoff y)
      (torusFirstStepActualGrassmannFourierEquiv T y v)
  -- the strict fast expectation is the full diagonal fast convolution
  let g (i : Fin n) := ((1 - χ i : ℝ) : ℂ) / μ i
  have hg (i : Fin n) (hi : 1 ≤ χ i) : g i = 0 := by
    have hχ : χ i ≤ 1 := (D.cutoff.chi_range _).2
    simp [g, le_antisymm hχ hi]
  have hfull : G = Matrix.diagonal g := by
    unfold G torusFirstTreesActualFastModeCovariance
    congr 1
    funext i
    let η := (torusFirstStepCharacterModeIndex T).symm i
    change firstIntegrationFastMultiplier D.cutoff (torusFirstStepActualModeMomentum y η) =
      ((1 - torusFirstStepActualModeCutoff D.cutoff y η : ℝ) : ℂ) /
        rgBerezinModeSymbol D.cutoff.weights y η
    rw [rgBerezinModeSymbol_eq_kasteleyn D.cutoff.weights y hy hy₁ hy₂ η]
    rfl
  have hslow : torusFirstStepSlowExpectation T D.cutoff y (U ^ m) =
      firstStepGaussianConvolutionPartial n k (Matrix.diagonal g)
        (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D.cutoff y) (U ^ m)) := by
    change firstStepGaussianConvolutionPartial _ _ (firstStepConvolutionFastCovariance μ χ)
      (firstStepConvolutionSubstitution χ (U ^ m)) = _
    exact firstStep_fastConvolution_restrict χ g hg (U ^ m)
  have hY : ExteriorAlgebra.map (firstStepJointGeneratorSplit n k)
      (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D.cutoff y) (U ^ m)) =
      ExteriorAlgebra.map J ((∑ p, X p) ^ m) := by
    have h1 : ExteriorAlgebra.map (firstStepJointGeneratorSplit n k)
        (ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift D.cutoff y) U) =
        ExteriorAlgebra.map H I := by
      unfold U
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
        ExteriorAlgebra.map_comp_map, LinearMap.comp_assoc, hsplit]
    rw [map_pow, map_pow, map_pow, h1, ← hX]
  rw [hslow, ← hfull, firstStepGaussianConvolutionPartial_eq_external G hG, hY]
  have hfun := torusFirstStep_spatialFastFunctional_eq D.cutoff y S ((∑ p, X p) ^ m)
  dsimp only at hfun
  exact (show externalCovarianceFunctional G (ExteriorAlgebra.map J ((∑ p, X p) ^ m)) =
    ExteriorAlgebra.map S (externalCovarianceFunctional C ((∑ p, X p) ^ m)) from hfun).symm

/-! ### The order-by-order identity for the image terms -/

set_option backward.isDefEq.respectTransparency false in
/-- **The slow connected terms of the image series.** The spatial output map
(with the balance factors `1/√d` and `√d` of `torusFirstStepImageTorusTerms`
and the site basis as output chart) sends the signed site term of order `r` of
the source-free torus series to the connected slow term of order `r` of the
Fourier-transformed insertion (`torusFirstStepSlowConnectedTerm`): this is the
first clause of `TorusFirstStepSlowOutputClauses` with the spatial output map
in place of `torusFirstStepRestrictSlow`. -/
theorem torusFirstStep_imageTorusTerms_spatialSlow {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖) (r : ℕ) :
    let S := torusFirstStepSpatialOutputToRetained D y (1 / Real.sqrt D.cutoff.d.1)
      (1 * Real.sqrt D.cutoff.d.1) (torusFirstStepImageSiteEquiv T)
    let U := ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (torusFirstStepRGInsertion A β ξ T hT D.cutoff.weights y 0)
    ExteriorAlgebra.map S (torusFirstStepImageTorusTerms A β ξ hT D y r) =
      torusFirstStepSlowConnectedTerm T D.cutoff y U r := by
  intro S U
  have hd := (Real.sqrt_pos.mpr D.cutoff.d.property).ne'
  have hrB : (1 / Real.sqrt D.cutoff.d.1) ≠ 0 := div_ne_zero one_ne_zero hd
  have hrW : (1 * Real.sqrt D.cutoff.d.1) ≠ 0 := mul_ne_zero one_ne_zero hd
  have hmom (m : ℕ) := torusFirstStep_spatialMoment_eq_slowExpectation A β ξ hT D y hy hy₁ hy₂
    _ _ hrB hrW (torusFirstStepImageSiteEquiv T) hsep ∅ 0 (fun _ _ => rfl) m
  dsimp only at hmom
  unfold torusFirstStepImageTorusTerms torusFirstStepSlowConnectedTerm
  dsimp only
  rw [firstSourceOrdinaryLogCoefficient_map, firstSourceExternalMomentSeries_map,
    torusFirstStep_slowLog_eq_ordinary _ (by
      rw [pow_zero]; exact torusFirstStepSlowExpectation_one T D.cutoff y)]
  congr 1
  ext m
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  congr 1
  simp only [torusFirstStepImageTorusBase, mul_assoc]
  exact hmom m

end TiltedIsing.Impl.RG

/-! ## Statement — `torusFirstStep_imageTorusTerms_spatialSlow`

Helper toward the slow-output clauses (`hslow`) of the comparison contract;
not a source node by itself. Source: Theorem 5.15 [`thm:torus-first-step`]
(the slow field space and the signed expansion), with the fast integration of
the proof of Theorem 5.15 [`thm:torus-first-step`].

Statement: for every cumulant order `r`,
`map S (torusFirstStepImageTorusTerms A β ξ hT D y r) =
  torusFirstStepSlowConnectedTerm T D.cutoff y U r`,
where `S = torusFirstStepSpatialOutputToRetained D y (1/√d) (1·√d) (torusFirstStepImageSiteEquiv T)`
and `U` is the Fourier image of `torusFirstStepRGInsertion … 0`. Hypotheses:
unit twists `y` and the cutoff separation `hsep` (both satisfied at the node's
cutoff). Ingredient: `torusFirstStep_spatialMoment_eq_slowExpectation` (every
moment, any nonzero balance factors).

Difference from clause (i) of `TorusFirstStepSlowOutputClauses`: clause (i)
uses `torusFirstStepRestrictSlow` instead of `S`. On a generator of colour
black (white) at a site, `S` is `torusFirstStepRestrictSlow` multiplied by
`rB⁻¹` (`rW⁻¹`) (compare `torusFirstStepSpatialOutputToRetained` with the
Fourier waves in `TorusFirstStepSpatialToMode.lean`). Since `rB · rW = 1`,
the two maps agree on monomials with as many black as white generators, so
clause (i) follows once the image terms are shown to be charge-balanced. That
step is NOT proved here.
-/
