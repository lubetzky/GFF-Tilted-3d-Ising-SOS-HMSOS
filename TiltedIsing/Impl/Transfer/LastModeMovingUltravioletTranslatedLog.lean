-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletTranslation
import TiltedIsing.Impl.RG.TorusFirstStepImageSlowMoments
import TiltedIsing.Impl.RG.TorusFirstStepImageSourceWord

/-! # Translation of the actual ultraviolet logarithm and its signed rows -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical FirstSourceGaussianBanach

local notation "Q[" T "]" => HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T)
local notation "sites(" T ")" => Fintype.card (HexCoord ⧸ rgPeriodLattice (RGTorusShape.basis T))

private noncomputable def ultravioletFastShift (T : RGTorusShape) (t : Q[T]) :
    GeneratorSpace sites(T) →ₗ[ℂ] GeneratorSpace sites(T) :=
  let e := rgBerezinCoordinateIndex T
  let u i := e.symm (e i + t)
  gaussianGeneratorMap u u

private theorem ultravioletPhysicalSiteVector_shift (T : RGTorusShape) (t : Q[T])
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (rB rW : ℝ) {d : ℕ}
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin sites(T)) (b : Fin 2) :
    let e := rgBerezinCoordinateIndex T
    (ultravioletFastShift T t).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
      (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, b)) =
    torusFirstTreesPhysicalSiteVector T cut y rB rW
      (lastModeUltravioletVertexShift T t ∘ out) (e.symm (e i + t), b) := by
  intro e
  have hdiff (j : Fin (2 * d)) :
      torusFirstStepModeQuotientEquiv T ((out j).1 + t) -
          torusFirstStepModeQuotientEquiv T (e i + t) =
        torusFirstStepModeQuotientEquiv T (out j).1 -
          torusFirstStepModeQuotientEquiv T (e i) := by
    rw [map_add, map_add, add_sub_add_right_eq_sub]
  have hdiff' (j : Fin (2 * d)) :
      torusFirstStepModeQuotientEquiv T (e i + t) -
          torusFirstStepModeQuotientEquiv T ((out j).1 + t) =
        torusFirstStepModeQuotientEquiv T (e i) -
          torusFirstStepModeQuotientEquiv T (out j).1 := by
    rw [map_add, map_add, add_sub_add_right_eq_sub]
  have hshift (j : Fin (2 * d)) : lastModeUltravioletVertexShift T t (out j) =
      ((out j).1 + t, (out j).2) := rfl
  unfold torusFirstTreesPhysicalSiteVector
  dsimp only [Function.comp_apply, e] at hdiff hdiff' ⊢
  simp only [Equiv.apply_symm_apply]
  split_ifs <;>
    simp only [LinearMap.prodMap_apply, LinearMap.id_apply, ultravioletFastShift,
      gaussianGeneratorMap_white, gaussianGeneratorMap_black, hshift, hdiff, hdiff']

private theorem ultravioletSpatialInteraction_shift
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (t : Q[T]) :
    witnessSpatialInteraction D β ξ hT cut y c (lastModeUltravioletVertexShift T t ∘ out) =
      ExteriorAlgebra.map ((ultravioletFastShift T t).prodMap LinearMap.id)
        (witnessSpatialInteraction D β ξ hT cut y c out) := by
  let u := lastModeUltravioletPatternShift T t
  let v := lastModeUltravioletEdgeShift T t
  let e := rgBerezinCoordinateIndex T
  let rB := c / Real.sqrt cut.cutoff.d.1
  let rW := c * Real.sqrt cut.cutoff.d.1
  let J := (ultravioletFastShift T t).prodMap (LinearMap.id : GeneratorSpace d →ₗ[ℂ] _)
  let shifted := lastModeUltravioletVertexShift T t ∘ out
  let X (o : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (P : RGTorusPattern T) :=
    torusFirstTreesPhysicalSiteInput cut y rB rW o P
      (torusFirstTreesPatchInputSign P * rgTorusLabelledCoefficient D β ξ hT cut.cutoff.weights y P)
  have hsum (o : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
      witnessSpatialInteraction D β ξ hT cut y c o = ∑ P, X o P := by
    unfold witnessSpatialInteraction
    rw [Fintype.sum_sum_type]
    letI : IsEmpty {f // f ∈ (∅ : Finset (RGTorusEdgeOrbit T))} :=
      ⟨fun i => Finset.notMem_empty i.val i.property⟩
    simp [X, rB, rW, torusFirstTreesInputPattern, torusFirstTreesInputBaseScalar,
      torusFirstTreesInputSourceFactor, rgTorusPatternSourceMultiplier]
  rw [hsum, hsum, map_sum, ← Equiv.sum_comp u (X shifted)]
  apply Finset.sum_congr rfl
  intro P _
  let A (o : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (i : Fin sites(T)) :=
    -(torusFirstTreesPhysicalSiteVector T cut y rB rW o (i, 0))
  let B (o : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) (i : Fin sites(T)) :=
    torusFirstTreesPhysicalSiteVector T cut y rB rW o (i, 1)
  have hA (i : Fin sites(T)) : J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 0)) =
      - A shifted (e.symm (e i + t)) := by
    simpa only [J, A, neg_neg, shifted, e] using
      ultravioletPhysicalSiteVector_shift T t cut y rB rW out i 0
  have hB (i : Fin sites(T)) : J (torusFirstTreesPhysicalSiteVector T cut y rB rW out (i, 1)) =
      B shifted (e.symm (e i + t)) :=
    ultravioletPhysicalSiteVector_shift T t cut y rB rW out i 1
  change X shifted (u P) = ExteriorAlgebra.map J (X out P)
  dsimp only [X]
  rw [torusFirstTrees_signedSiteInput_map cut y rB rW out P _ J
      (fun i => A shifted (e.symm (e i + t))) (fun i => B shifted (e.symm (e i + t))) hA hB]
  have hleft := torusFirstTrees_signedSiteInput_map cut y rB rW shifted (u P)
    (rgTorusLabelledCoefficient D β ξ hT cut.cutoff.weights y (u P))
    (LinearMap.id : (GeneratorSpace sites(T) × GeneratorSpace d) →ₗ[ℂ] _)
    (A shifted) (B shifted) (fun i => by simp [A]) (fun _ => rfl)
  rw [ExteriorAlgebra.map_id, AlgHom.id_apply] at hleft
  rw [hleft, lastModeUltravioletPatternShift_coefficient hβ hξ]
  congr 1
  rw [show (u P).val = P.val.map v.toEmbedding from lastModeUltravioletPatternShift_val T t P,
    Finset.map_eq_image]
  refine (torusFirstStep_pairProduct_image P.val (v : RGTorusEdgeOrbit T → RGTorusEdgeOrbit T)
    v.injective.injOn
    (fun f => A shifted (e.symm (rgBerezinBlackEndpoint f).1))
    (fun f => B shifted (e.symm (rgBerezinWhiteEndpoint f).1))).trans ?_
  apply congrArg List.prod
  apply List.map_congr_left
  intro f _
  have hblack : (rgBerezinBlackEndpoint (v f)).1 = (rgBerezinBlackEndpoint f).1 + t := rfl
  have hwhite : (rgBerezinWhiteEndpoint (v f)).1 = (rgBerezinWhiteEndpoint f).1 + t :=
    (congrArg Prod.fst (lastModeUltravioletVertexShift_neighbor T t f.1.val f.2)).symm
  rw [hblack, hwhite]
  simp only [Equiv.apply_symm_apply, e]

/-- A simultaneous shift of all output sites leaves the moving
ultraviolet logarithm unchanged in the shifted chart. The unselected
Gaussian integration pairs the same differences of sites. -/
theorem LastModeMovingCoordinates.ultravioletSiteLog_shift
    {Ξ : Type} [TopologicalSpace Ξ] {D : RGAdmissible Ξ} {T : RGTorusShape}
    {y : Fin 3 → ℂ} (S : LastModeMovingCoordinates T y)
    {β : ℝ} (hβ : β ∈ D.betaRange) {ξ : Ξ} (hξ : ξ ∈ D.parameterRange)
    (hT : T ∈ D.tori) (cut : TorusFirstStepCutoff) (c : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (t : Q[T]) (r : ℕ) :
    S.ultravioletSiteLog β ξ hT cut c (lastModeUltravioletVertexShift T t ∘ out) r =
      S.ultravioletSiteLog β ξ hT cut c out r := by
  let C := witnessMovingPhysicalSiteCovariance T S.family S.member y
  let e := rgBerezinCoordinateIndex T
  let u i := e.symm (e i + t)
  have hC : C.submatrix u u = C := by
    ext i j
    simp only [Matrix.submatrix_apply, C, witnessMovingPhysicalSiteCovariance,
      Matrix.of_apply, u, e, Equiv.apply_symm_apply, add_sub_add_right_eq_sub]
  have hfast : (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (ultravioletFastShift T t)).toLinearMap =
      gaussianCovarianceFunctional C := by
    change (gaussianCovarianceFunctional C).comp
      (ExteriorAlgebra.map (gaussianGeneratorMap u u)).toLinearMap = _
    rw [gaussianCovarianceFunctional_naturality, hC]
  unfold LastModeMovingCoordinates.ultravioletSiteLog
  rw [ultravioletSpatialInteraction_shift hβ hξ]
  congr 1
  ext m
  simp only [firstSourceExternalMomentSeries, PowerSeries.coeff_mk, ← map_pow]
  exact congrArg ((((m.factorial : ℂ)⁻¹) • ·))
    (LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_fast (d := d)
      C C _ hfast) _)

end TiltedIsing.Impl.Transfer
