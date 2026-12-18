-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageSlowBalance
public import TiltedIsing.Impl.RG.TorusFirstStepFiniteConclusion
public import TiltedIsing.Impl.RG.ReferenceUVGaussianParity
import TiltedIsing.Impl.RG.FirstSourcesFiniteSubseries
import Mathlib.Tactic

/-! # The slow-output clauses of the source-free torus first step

`TorusFirstStepSlowOutputClauses` (Theorem 5.15 [`thm:torus-first-step`]) asks for the order-by-order
identity of the signed site terms with the connected slow terms, the absolute
summability of their coordinates, the coordinate sums giving the generated
scalar and the slow output, the scalar-freeness and evenness of the output, and
the exponentiated identity. This file proves all six clauses for the
source-free torus series `torusFirstStepImageTorusTerms` from the node's finite
conclusion (`TorusFirstStepFiniteConclusion` at normalization `c = 1`, no
source edges, the site basis as output chart) and the cutoff separation.
Clause (i) is the charge balance of `TorusFirstStepImageSlowBalance.lean`
combined with the moment identity of `TorusFirstStepImageSlowMoments.lean`.
-/

public section
open Classical
open scoped ENNReal NNReal Topology
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers
open scoped FirstSourceGaussianBanach

/-! ### Exterior algebra maps: scalar part and parity -/

private theorem grassmannScalarPart_eq_algebraMapInv (d : ℕ) :
    grassmannScalarPart d =
      (ExteriorAlgebra.algebraMapInv : Algebra d →ₐ[ℂ] ℂ).toLinearMap := by
  apply (monomialBasis d).ext
  intro U
  by_cases hU : U = ∅
  · subst U
    change (monomialBasis d).coord ∅ ((monomialBasis d) ∅) =
      ExteriorAlgebra.algebraMapInv ((monomialBasis d) ∅)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      monomialBasis_empty, map_one]
  · have hpos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU)
    have haug : ExteriorAlgebra.algebraMapInv (monomialBasis d U) = (0 : ℂ) := by
      change ExteriorAlgebra.algebraMapInv ((Pi.basisFun ℂ (Fin (2 * d))).ExteriorAlgebra U) = _
      rw [ExteriorAlgebra.basis_apply_ofCard (b := Pi.basisFun ℂ (Fin (2 * d)))
        (n := U.card) rfl, ExteriorAlgebra.ιMulti_family, ExteriorAlgebra.ιMulti_apply,
        map_list_prod]
      simp only [List.map_ofFn, Function.comp_def, ExteriorAlgebra.algebraMapInv,
        ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply, List.ofFn_const,
        List.prod_replicate]
      exact zero_pow hpos.ne'
    simpa [grassmannScalarPart, Module.Basis.coord_apply, hU, Ne.symm hU] using haug.symm

/-- An exterior algebra map preserves the scalar part. -/
theorem grassmannScalarPart_exteriorMap {n m : ℕ}
    (g : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (x : Algebra n) :
    grassmannScalarPart m (ExteriorAlgebra.map g x) = grassmannScalarPart n x := by
  rw [grassmannScalarPart_eq_algebraMapInv, grassmannScalarPart_eq_algebraMapInv]
  have h : (ExteriorAlgebra.algebraMapInv : Algebra m →ₐ[ℂ] ℂ).comp (ExteriorAlgebra.map g) =
      ExteriorAlgebra.algebraMapInv := by
    apply ExteriorAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp [ExteriorAlgebra.algebraMapInv]
  exact AlgHom.congr_fun h x

/-- An exterior algebra map commutes with the parity involution. -/
theorem parityMap_exteriorMap {n m : ℕ}
    (g : GeneratorSpace n →ₗ[ℂ] GeneratorSpace m) (x : Algebra n) :
    parityMap (GeneratorSpace m) (ExteriorAlgebra.map g x) =
      ExteriorAlgebra.map g (parityMap (GeneratorSpace n) x) := by
  unfold parityMap
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map]
  have h : (-LinearMap.id).comp g = g.comp (-LinearMap.id) := by
    apply LinearMap.ext
    intro v
    simp
  rw [h]

/-! ### Parity of the image terms -/

/-- Each physical site input is even: every dimer contributes two generators. -/
theorem torusFirstTreesPhysicalSiteInput_parity
    {T : RGTorusShape} (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ)
    {d : ℕ} (out : Fin (2*d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (P : RGTorusPattern T) (coef : ℂ) :
    parityMap _ (torusFirstTreesPhysicalSiteInput D y rB rW out P coef) =
      torusFirstTreesPhysicalSiteInput D y rB rW out P coef :=
  torusFirstTreesPhysicalSiteInput_map_eq_of_scaling D y rB rW out (-LinearMap.id) (-1) (-1)
    (by norm_num) (fun p => by simp) P coef

/-- Every signed site term of the source-free torus series is even. -/
theorem torusFirstStep_imageTorusTerms_parity {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℕ) :
    parityMap _ (torusFirstStepImageTorusTerms A β ξ hT D y r) =
      torusFirstStepImageTorusTerms A β ξ hT D y r := by
  unfold torusFirstStepImageTorusTerms
  dsimp only
  refine firstSourceOrdinaryLogCoefficient_momentSeries_fixed _ _ _ (fun m => ?_) r
  rw [← grassmannEven_iff_parityMap]
  apply externalCovarianceFunctional_even
  rw [map_pow, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  exact torusFirstTreesPhysicalSiteInput_parity _ _ _ _ _ _ _

/-! ### Clause (i): the order-by-order slow identity -/

/-- The slow restriction is the exterior map of the retained projection of
the actual Fourier transform. -/
theorem torusFirstStepRestrictSlow_eq_map (T : RGTorusShape) (D : FirstIntegrationCutoff)
    (y : Fin 3 → ℂ) :
    torusFirstStepRestrictSlow T D y = ExteriorAlgebra.map
      ((firstStepRetainedGeneratorProjection (torusFirstStepRetainedModeEmbedding T D y)).comp
        (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap) := by
  have hPg : firstStepRetainedGeneratorProjection (torusFirstStepRetainedModeEmbedding T D y) =
      firstStepGaussianLinearGeneratorMap
        (fun i j => if torusFirstStepRetainedModeEmbedding T D y j = i then 1 else 0)
        (fun i j => if torusFirstStepRetainedModeEmbedding T D y j = i then 1 else 0) := by
    change firstStepColourReindex (torusFirstStepRetainedModeEmbedding T D y) = _
    exact firstStepColourReindex_eq_generatorMap _
  rw [hPg]
  rfl

/-- On the image terms the slow restriction agrees with the spatial output
map of `torusFirstStepImageTorusTerms` (balance factors `1/√d` and `√d`):
the two differ by the output charge scaling, which fixes the image terms. -/
theorem torusFirstStep_imageTorusTerms_restrictSlow_eq_spatial {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℕ) :
    torusFirstStepRestrictSlow T D.cutoff y (torusFirstStepImageTorusTerms A β ξ hT D y r) =
      ExteriorAlgebra.map (torusFirstStepSpatialOutputToRetained D y
        (1 / Real.sqrt D.cutoff.d.1) (1 * Real.sqrt D.cutoff.d.1)
        (torusFirstStepImageSiteEquiv T)) (torusFirstStepImageTorusTerms A β ξ hT D y r) := by
  have hd : (Real.sqrt D.cutoff.d.1 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr D.cutoff.d.property).ne'
  have hs : (((1 / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ))⁻¹ ≠ 0 := by
    push_cast
    simp [hd]
  have hsw : ((((1 / Real.sqrt D.cutoff.d.1 : ℝ) : ℂ))⁻¹)⁻¹ =
      (((1 * Real.sqrt D.cutoff.d.1 : ℝ) : ℂ))⁻¹ := by
    push_cast
    simp
  have hbal := torusFirstStep_imageTorusTerms_chargeScaling A β ξ hT D y _ hs r
  rw [hsw] at hbal
  rw [torusFirstStep_spatialOutputToRetained_imageSite, ← LinearMap.comp_assoc,
    ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hbal, torusFirstStepRestrictSlow_eq_map]
  rfl

/-- **Clause (i) of the slow-output clauses.** For every cumulant order `r`,
the slow restriction of the signed site term of order `r` of the source-free
torus series is the connected slow term of order `r` of the Fourier image of
the insertion (Theorem 5.15 [`thm:torus-first-step`]; the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstStep_imageTorusTerms_restrictSlow {Ξ : Type} [TopologicalSpace Ξ]
    (A : RGAdmissible Ξ) (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ A.tori)
    (D : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1) (hy₂ : ‖y 2‖ = 1)
    (hsep : 6 * D.cutoff.d.1 <
      ‖liquidRootPlus D.cutoff.weights - liquidRootMinus D.cutoff.weights‖) (r : ℕ) :
    torusFirstStepRestrictSlow T D.cutoff y (torusFirstStepImageTorusTerms A β ξ hT D y r) =
      torusFirstStepSlowConnectedTerm T D.cutoff y
        (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
          (torusFirstStepRGInsertion A β ξ T hT D.cutoff.weights y 0)) r := by
  rw [torusFirstStep_imageTorusTerms_restrictSlow_eq_spatial]
  exact torusFirstStep_imageTorusTerms_spatialSlow A β ξ hT D y hy hy₁ hy₂ hsep r

/-! ### All six clauses from the node's finite conclusion -/

set_option backward.isDefEq.respectTransparency false in
private theorem slowClauses_exp_eq_nilpotent_exp {d : ℕ}
    (V : Algebra d) (hV : IsNilpotent V) :
    NormedSpace.exp V = IsNilpotent.exp V := by
  obtain ⟨k, hk⟩ := hV
  rw [IsNilpotent.exp_eq_sum hk, NormedSpace.exp_eq_tsum_rat]
  exact tsum_eq_sum (s := Finset.range k) fun i hi => by
    have hki : k ≤ i := Nat.le_of_not_gt (fun h => hi (Finset.mem_range.mpr h))
    rw [pow_eq_zero_of_le hki hk, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- **The slow-output clauses from the node's finite conclusion.** At
normalization `c = 1`, with no source edges and the site basis as output
chart, the finite conclusion of the torus first-step node (at zero source)
and the cutoff separation give all six clauses of
`TorusFirstStepSlowOutputClauses` for the source-free torus series, with the
generated scalar `C₀ = coord ∅ W` and the slow output `map S (W − C₀)` of the
node (`W` the sum of the logarithm coefficients, `S` the spatial output map). -/
theorem torusFirstStep_slowOutputClauses_of_finiteConclusion
    {Ξ : Type} [TopologicalSpace Ξ] (A : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ A.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ A.parameterRange) {T : RGTorusShape} (hT : T ∈ A.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (hy : y 0 = 1) (hy₁ : ‖y 1‖ = 1)
    (hy₂ : ‖y 2‖ = 1)
    (hsep : 6 * cut.cutoff.d.1 <
      ‖liquidRootPlus cut.cutoff.weights - liquidRootMinus cut.cutoff.weights‖)
    (a ρ : ℝ) (hρ : 0 ≤ ρ) (M δ : ℝ≥0∞)
    (hfin : TorusFirstStepFiniteConclusion A β hβ ξ hξ hT cut y hy 1 a ρ M δ
      (F := ∅) (torusFirstStepImageSiteEquiv T)) :
    ∃ scalar V, TorusFirstStepSlowOutputClauses A β ξ hT cut.cutoff y 0
      (torusFirstStepImageTorusTerms A β ξ hT cut y) scalar V := by
  let n := torusFirstStepSiteCount T
  let k := Fintype.card (TorusFirstTreesSlowModeIndex T cut.cutoff y)
  let out := torusFirstStepImageSiteEquiv T
  let w := cut.cutoff.weights
  let base (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
    torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      torusFirstTreesInputBaseScalar A β ξ hT w y p
  let X (p : TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) :=
    torusFirstTreesPhysicalSiteInput cut y (1 / Real.sqrt cut.cutoff.d.1)
      (1 * Real.sqrt cut.cutoff.d.1) out (torusFirstTreesInputPattern p)
      (base p * torusFirstTreesInputSourceFactor 0 p)
  let C := torusFirstTreesPhysicalSiteCovariance T cut.cutoff y
  let f := firstSourceExternalMomentSeries (externalCovarianceFunctional C) (∑ p, X p)
  let terms := torusFirstStepImageTorusTerms A β ξ hT cut y
  have hterms (j : ℕ) : terms j = firstSourceOrdinaryLogCoefficient f j := rfl
  let W := ∑' j, terms j
  let C₀ := (monomialBasis n).coord ∅ W
  let V₀ := W - C₀ • 1
  let S := torusFirstStepSpatialOutputToRetained cut y (1 / Real.sqrt cut.cutoff.d.1)
    (1 * Real.sqrt cut.cutoff.d.1) out
  let I := torusFirstStepRGInsertion A β ξ T hT w y 0
  let Y := ExteriorAlgebra.map (torusFirstTreesActualConvolutionFieldLift cut.cutoff y)
    (ExteriorAlgebra.map (torusFirstStepActualGrassmannFourierEquiv T y).toLinearMap
      (IsNilpotent.exp I))
  have h0 := hfin.2.2.2.2 0 (fun _ _ => rfl) (fun _ => by simpa using hρ)
  obtain ⟨hexp, -, hzero, -, hcoord⟩ := h0
  change firstStepGaussianConvolutionPartial (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) k
    (torusFirstTreesActualFastModeCovariance cut.cutoff y) Y =
      NormedSpace.exp ((C₀ • 1 + ExteriorAlgebra.map S V₀ : Algebra k)) at hexp
  change (monomialBasis n).coord ∅ V₀ = 0 at hzero
  have hs (U : Finset (Fin (2*n))) : Summable
      (fun i : FirstTreeInputTupleIndex (TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T))) =>
        ‖torusFirstTreesActualSiteTupleCoefficient cut y 1 out i.2 base 0 U /
          ((i.1+1).factorial : ℂ)‖) := (hcoord U).1
  have horder (U : Finset (Fin (2*n))) (r : ℕ) :
      (monomialBasis n).coord U (terms (r+1)) =
        ∑ p : Fin (r+1) → TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)),
          torusFirstTreesActualSiteTupleCoefficient cut y 1 out p base 0 U /
            ((r+1).factorial : ℂ) := by
    have he := congrArg ((monomialBasis n).coord U)
      (firstSourceGaussianTupleCumulant_log_coefficient (m := r+1) C X)
    simp only [map_sum, map_smul, smul_eq_mul] at he
    rw [hterms, ← he]
    apply Finset.sum_congr rfl
    intro p _
    unfold torusFirstTreesActualSiteTupleCoefficient
    rw [div_eq_mul_inv, mul_comm]
  have hlog (U : Finset (Fin (2*n))) :
      Summable (fun m => ‖(monomialBasis n).coord U (terms m)‖) := by
    have h := firstSource_finite_order_norm_summable _ (hs U)
    apply (summable_nat_add_iff 1).mp
    simpa only [horder] using h
  have hsumW : HasSum terms W :=
    (firstSourceExternal_norm_summable_of_coordinates _ hlog).of_norm.hasSum
  have hW : W = C₀ • 1 + V₀ := by
    simp only [V₀]
    abel
  have hWpar : parityMap _ W = W := by
    let π := (parityMap (GeneratorSpace n)).toLinearMap.toContinuousLinearMap
    have h := hsumW.map π π.continuous
    have h' : HasSum terms (π W) := by
      convert h using 1
      funext r
      exact (torusFirstStep_imageTorusTerms_parity A β ξ hT cut y r).symm
    exact h'.unique hsumW
  have hV₀par : parityMap _ V₀ = V₀ := by
    simp only [V₀, map_sub, map_smul, map_one, hWpar]
  have heven : GrassmannEven (ExteriorAlgebra.map S V₀) := by
    rw [grassmannEven_iff_parityMap, parityMap_exteriorMap, hV₀par]
  have hscalar : grassmannScalarPart k (ExteriorAlgebra.map S V₀) = 0 := by
    rw [grassmannScalarPart_exteriorMap]
    exact hzero
  refine ⟨C₀, ExteriorAlgebra.map S V₀, ?_, ?_, ?_, hscalar, heven, ?_⟩
  · exact fun r => torusFirstStep_imageTorusTerms_restrictSlow A β ξ hT cut y hy hy₁ hy₂ hsep r
  · exact hlog
  · intro u
    let π : Algebra n →L[ℂ] ℂ :=
      (((monomialBasis k).coord u).comp (ExteriorAlgebra.map S).toLinearMap).toContinuousLinearMap
    have h := hsumW.map π π.continuous
    have e1 : (fun r => (monomialBasis k).coord u
        (torusFirstStepRestrictSlow T cut.cutoff y (terms r))) = π ∘ terms := by
      funext r
      rw [torusFirstStep_imageTorusTerms_restrictSlow_eq_spatial]
      rfl
    have e2' : ExteriorAlgebra.map S W = C₀ • 1 + ExteriorAlgebra.map S V₀ := by
      rw [hW, map_add, map_smul, map_one]
    have e2 : (monomialBasis k).coord u (C₀ • 1 + ExteriorAlgebra.map S V₀) = π W := by
      change _ = (monomialBasis k).coord u (ExteriorAlgebra.map S W)
      rw [e2']
    have h' : HasSum (fun r => (monomialBasis k).coord u
        (torusFirstStepRestrictSlow T cut.cutoff y (terms r)))
        ((monomialBasis k).coord u (C₀ • 1 + ExteriorAlgebra.map S V₀)) := by
      rw [e1, e2]
      exact h
    exact h'
  · let χ := torusFirstStepConvolutionCutoff T cut.cutoff y
    let μ := torusFirstStepConvolutionSymbol T cut.cutoff y
    let g (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :=
      ((1 - χ i : ℝ) : ℂ) / μ i
    have hg (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) (hi : 1 ≤ χ i) :
        g i = 0 := by
      have hχ : χ i ≤ 1 := (cut.cutoff.chi_range _).2
      simp [g, le_antisymm hχ hi]
    have hfull : torusFirstTreesActualFastModeCovariance (T := T) cut.cutoff y =
        Matrix.diagonal g := by
      unfold torusFirstTreesActualFastModeCovariance
      congr 1
      funext i
      let η := (torusFirstStepCharacterModeIndex T).symm i
      change firstIntegrationFastMultiplier cut.cutoff (torusFirstStepActualModeMomentum y η) =
        ((1 - torusFirstStepActualModeCutoff cut.cutoff y η : ℝ) : ℂ) /
          rgBerezinModeSymbol cut.cutoff.weights y η
      rw [rgBerezinModeSymbol_eq_kasteleyn cut.cutoff.weights y hy hy₁ hy₂ η]
      rfl
    have hslowE : torusFirstStepSlowExpectation T cut.cutoff y
        (torusFirstStepConvolutionInsertion A β ξ T hT cut.cutoff y 0) =
        firstStepGaussianConvolutionPartial _ k (Matrix.diagonal g) Y := by
      change firstStepGaussianConvolutionPartial _ _ (firstStepConvolutionFastCovariance μ χ)
        (firstStepConvolutionSubstitution χ _) = _
      exact firstStep_fastConvolution_restrict χ g hg _
    rw [hslowE, ← hfull, hexp]
    have hnil := grassmannEven_zeroScalar_isNilpotent _ heven hscalar
    have hz : Commute (C₀ • 1 : Algebra k) (ExteriorAlgebra.map S V₀) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes _ _
    have hscalarExp : NormedSpace.exp (C₀ • 1 : Algebra k) =
        algebraMap ℂ (Algebra k) (Complex.exp C₀) := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        Complex.exp_eq_exp_ℂ]
    let +nondep : NormedAlgebra ℚ (Algebra k) := NormedAlgebra.restrictScalars ℚ ℂ _
    rw [NormedSpace.exp_add_of_commute hz, hscalarExp,
      slowClauses_exp_eq_nilpotent_exp _ hnil, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul]

end TiltedIsing.Impl.RG

/-! ## Statement — `torusFirstStep_slowOutputClauses_of_finiteConclusion`

Helper toward the comparison contract (discharges its input `hslow`); not a
source node by itself. Source: Theorem 5.15 [`thm:torus-first-step`] (the
slow field space, the signed expansion and the exponentiated identity), with
the fast integration of the proof of Theorem 5.15 [`thm:torus-first-step`].

Statement: for the admissible slice `A`, `β ∈ A.betaRange`, `ξ`, a torus
`T ∈ A.tori`, a first-step cutoff `cut` with the Fermi-point separation
`6 d < ‖p₊ − p₋‖`, unit twists `y`, `ρ ≥ 0` and any `a, M, δ`: if the node's
finite conclusion `TorusFirstStepFiniteConclusion A β hβ ξ hξ hT cut y hy 1 a ρ M δ`
holds with no source edges and the site basis `torusFirstStepImageSiteEquiv T`
as output chart, then
`∃ scalar V, TorusFirstStepSlowOutputClauses A β ξ hT cut.cutoff y 0
  (torusFirstStepImageTorusTerms A β ξ hT cut y) scalar V`.
Witnesses: `scalar = coord ∅ W`, `V = map S (W − scalar • 1)`, with `W` the
sum of the logarithm coefficients and `S` the spatial output map.

Clause by clause: (i) `torusFirstStep_imageTorusTerms_restrictSlow` (charge
balance + the moment identity); (ii) the coordinate summability from the
finite conclusion's tuple summability and the order identity of the cumulant
logarithm; (iii) the algebra-valued sum mapped by the continuous map
`coord u ∘ map S`; (iv) `grassmannScalarPart_exteriorMap` and the finite
conclusion's `coord ∅ V = 0`; (v) `parityMap_exteriorMap` and the evenness of
every image term (`torusFirstStep_imageTorusTerms_parity`); (vi) the finite
conclusion's exponentiated identity, the fast-carrier restriction
`firstStep_fastConvolution_restrict`, and `exp (C₀ + V) = e^{C₀} exp V` for
the even scalar-free (hence nilpotent) `V`.

## Statement — `torusFirstStep_imageTorusTerms_restrictSlow`

Clause (i) of `TorusFirstStepSlowOutputClauses` for the source-free torus
series: `torusFirstStepRestrictSlow T D.cutoff y (terms r) =
torusFirstStepSlowConnectedTerm T D.cutoff y U r` for every `r`, `U` the
Fourier image of `torusFirstStepRGInsertion … 0`. Hypotheses: unit twists and
the cutoff separation. Route (α): the spatial output map
equals the slow restriction composed with the output charge scaling
(`torusFirstStep_spatialOutputToRetained_imageSite`), and that scaling fixes
every image term (`torusFirstStep_imageTorusTerms_chargeScaling`: each dimer
carries one black and one white generator, the fast covariance pairs black
with white).
-/
