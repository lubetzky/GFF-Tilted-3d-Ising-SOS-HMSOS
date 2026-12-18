-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExterior
import all TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletExterior
public import TiltedIsing.Impl.RG.TorusFirstStepImageActualTorusRow
import all TiltedIsing.Impl.Transfer.LastModeMovingUltravioletSameGridReadout
import Mathlib.Tactic

/-! # Signed absolute words of the sourced ultraviolet endpoint -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Grassmann Lozenge
open scoped Classical FirstSourceGaussianBanach

set_option backward.isDefEq.respectTransparency false in
/-- Read a colour-balanced ultraviolet coefficient on the actual shifted
grid before any averaging over the origin. Thus the same word identity
applies to the centred coefficient at a fixed source, with the physical
site in every occurrence. The site-to-mode signs and the common
exterior radius occur in the scalar coefficient
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSignedGrid_of_siteOrder
    {T : RGTorusShape} (y : Fin 3 → ℂ) (cut : TorusFirstStepCutoff) (r : ℝ)
    {d m : ℕ} (out : Fin (2 * d) ≃ QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (W : Algebra d) (hbalW : SpatialKernelColourBalanced out W) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let rB := r / Real.sqrt cut.cutoff.d.1
    let rW := r * Real.sqrt cut.cutoff.d.1
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let φ := lastModeSpatialGridMap y rB rW out grid p
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
      (W - grassmannScalarPart d W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
        let j := U.orderEmbOfFin rfl
        coeff U • ∑ w : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (if b (j i) then jetBlackLabel (w i) else jetWhiteLabel (w i))
            JetMultiIndex.zero (x (j i))) := by
  intro Γ τ rB rW b x φ coeff
  let basis := monomialBasis d
  let term U := basis.coord U W • basis U
  have hsum := Finset.sum_erase_add (s := Finset.univ) term
    (Finset.mem_univ (∅ : Finset (Fin (2 * d))))
  rw [show ∑ U, term U = W from basis.sum_repr W] at hsum
  have h₀term : term ∅ = grassmannScalarPart d W • 1 := by
    dsimp only [term, basis]
    rw [monomialBasis_empty]
    rfl
  rw [h₀term, ← eq_sub_iff_add_eq] at hsum
  rw [← hsum, map_sum]
  apply Finset.sum_congr rfl
  intro U _
  let e := (U.orderEmbOfFin rfl).toEmbedding
  have hmap : Finset.univ.map e = U := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and]
    change j ∈ Set.range (U.orderEmbOfFin rfl) ↔ j ∈ U
    rw [Finset.range_orderEmbOfFin]
    rfl
  by_cases hU : basis.coord U W = 0
  · simp only [term, hU, zero_smul, map_zero]
    change 0 = (_ * (_ * basis.coord U W)) • _
    rw [hU, mul_zero, mul_zero, zero_smul]
  have hUbal := hbalW U hU
  have hfilter (v : Bool) :
      (Finset.univ.filter (fun i => b (e i) = v)).card = (U.filter (fun i => b i = v)).card := by
    have hf := Finset.filter_map (s := (Finset.univ : Finset (Fin U.card))) (f := e)
      (p := fun i => b i = v)
    rw [hmap] at hf
    simpa only [Finset.card_map, Function.comp_apply] using (congrArg Finset.card hf).symm
  have hbal :
      (Finset.univ.filter (fun i => b (e i) = true)).card =
        (Finset.univ.filter (fun i => b (e i) = false)).card := by
    rw [hfilter, hfilter]
    simpa only [b, Bool.not_eq_true_eq_eq_false, Bool.not_eq_false_eq_eq_true] using hUbal.symm
  have hword : basis U =
      ExteriorAlgebra.ιMulti ℂ U.card (fun i => (Pi.single (e i) 1 : GeneratorSpace d)) := by
    dsimp only [basis]
    rw [monomialBasis, ExteriorAlgebra.basis_apply_ofCard _ (rfl : U.card = U.card)]
    simp only [← Pi.basisFun_apply]
    rfl
  change ExteriorAlgebra.map _ (basis.coord U W • basis U) = _
  rw [map_smul, hword, lastMode_ultravioletSignedSameGrid_word y r cut out grid p e hbal,
    smul_smul]
  have hprod :
      (∏ i, if b (e i) then (1 : ℂ) else -torusFirstStepModeGauge y) =
      ∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y := by
    have hh := Finset.prod_map Finset.univ e (fun i => if b i then (1 : ℂ) else -torusFirstStepModeGauge y)
    rw [hmap] at hh
    exact hh.symm
  rw [hprod]
  change (_ * (_ * _)) • _ = coeff U • _
  unfold coeff
  apply congrArg (fun c : ℂ => c • _)
  ring

private theorem sampledUV_torusOutColourWeights_eq (T : RGTorusShape) (t : ℂ) :
    torusOutColourWeights (torusFirstStepImageSiteEquiv T) t =
      gaussianColourWeights (torusFirstStepSiteCount T) t := by
  funext i
  change (if (torusFirstStepSupportVertex T i).2 then t else t⁻¹) = _
  by_cases hi : i.val < torusFirstStepSiteCount T <;>
    simp [torusFirstStepSupportVertex, gaussianColourWeights, hi]

set_option backward.isDefEq.respectTransparency false in
private theorem sampledUVSiteOrder_fixed_colour
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    let X := hmsosSampledUVSiteOrder F β ξ T hT w y P A r
    let D := gaussianDiagonalScale (gaussianColourWeights (torusFirstStepSiteCount T) 2)
    ExteriorAlgebra.map D X = X := by
  dsimp only
  let n := torusFirstStepSiteCount T
  let D := gaussianDiagonalScale (gaussianColourWeights n 2)
  let L := (LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prod LinearMap.id
  let Φ := ExteriorAlgebra.map (D.prodMap D)
  let Ψ := ExteriorAlgebra.map D
  let X := torusFirstStepRGInsertion F β ξ T hT w y A
  let G := hmsosSampledUVSiteCovariance T y P
  let M := firstSourceExternalMomentSeries (externalCovarianceFunctional G) (ExteriorAlgebra.map L X)
  let J := D.prod D
  have hL : (D.prodMap D).comp L = J := rfl
  have hpair (b v : Fin n) :
      ExteriorAlgebra.map J (pair b v) = ExteriorAlgebra.map L (pair b v) := by
    simp only [pair, psiB, psiW, map_mul, ExteriorAlgebra.map_apply_ι]
    have hb : J (blackVector b) = (2 : ℂ) • L (blackVector b) := by
      simp [J, D, L, gaussianDiagonalScale_black, Prod.smul_mk]
    have hw : J (whiteVector v) = (2 : ℂ)⁻¹ • L (whiteVector v) := by
      simp [J, D, L, gaussianDiagonalScale_white, Prod.smul_mk]
    change ExteriorAlgebra.ι ℂ (J (blackVector b)) *
      ExteriorAlgebra.ι ℂ (J (whiteVector v)) =
        ExteriorAlgebra.ι ℂ (L (blackVector b)) * ExteriorAlgebra.ι ℂ (L (whiteVector v))
    rw [hb, hw, map_smul, map_smul, smul_mul_smul_comm]
    norm_num
  have hedge (A' : RGTorusEdgeOrbit T → ℂ) (e : RGTorusEdgeOrbit T) :
      ExteriorAlgebra.map J (rgBerezinEdgeTerm T w y A' e) =
        ExteriorAlgebra.map L (rgBerezinEdgeTerm T w y A' e) := by
    unfold rgBerezinEdgeTerm
    rw [map_smul, map_smul, hpair]
  have hX : Φ (ExteriorAlgebra.map L X) = ExteriorAlgebra.map L X := by
    change ExteriorAlgebra.map (D.prodMap D) (ExteriorAlgebra.map L X) = _
    rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hL]
    simp only [X, torusFirstStepRGInsertion, rgBerezinFreeSource, rgBerezinPatternPotential,
      map_add, map_sub, map_sum, map_smul, map_list_prod, List.map_map, Function.comp_def, hedge]
  have hcov (U : GaussianExternalAlgebra n n) : externalCovarianceFunctional G (Φ U) =
      Ψ (externalCovarianceFunctional G U) := by
    have hcomp : D.prodMap D =
        ((LinearMap.id : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n).prodMap D).comp
          (firstTreeExternalColourMap n n 2) := by ext x <;> rfl
    change externalCovarianceFunctional G (ExteriorAlgebra.map (D.prodMap D) U) = _
    rw [hcomp, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply]
    have hmap := LinearMap.congr_fun (torusFirstStep_fastFunctional_naturality_of_external G D)
      (ExteriorAlgebra.map (firstTreeExternalColourMap n n 2) U)
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hmap
    rw [hmap]
    have hcharge := LinearMap.congr_fun
      (firstTreeExternalCovarianceFunctional_colourScale (d := n) G 2 two_ne_zero) U
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hcharge
    rw [hcharge]
  have hM : PowerSeries.map Ψ.toRingHom M = M := by
    rw [firstSourceExternalMomentSeries_map]
    unfold M firstSourceExternalMomentSeries
    congr 1
    funext k
    change ((k.factorial : ℂ)⁻¹) •
      Ψ (externalCovarianceFunctional G ((ExteriorAlgebra.map L X) ^ k)) = _
    rw [← hcov]
    change ((k.factorial : ℂ)⁻¹) •
      externalCovarianceFunctional G (Φ ((ExteriorAlgebra.map L X) ^ k)) = _
    rw [map_pow, hX]
  change Ψ (firstSourceOrdinaryLogCoefficient M r) = firstSourceOrdinaryLogCoefficient M r
  rw [firstSourceOrdinaryLogCoefficient_map, hM]

/-- The actual sourced site order conserves colour charge. The free
source and each interaction edge contribute one generator of each
colour. The torus Gaussian intertwines the colour scaling for every
fast covariance, so this proof applies to any source and any twist
(Theorem 5.15 [`thm:torus-first-step`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSiteOrder_colourBalanced
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    SpatialKernelColourBalanced (torusFirstStepImageSiteEquiv T)
      (hmsosSampledUVSiteOrder F β ξ T hT w y P A r) := by
  apply spatialKernelColourBalanced_of_fixed (torusFirstStepImageSiteEquiv T)
  rw [sampledUV_torusOutColourWeights_eq]
  exact sampledUVSiteOrder_fixed_colour F β ξ T hT w y P A r

/-- The signed finite word sum for a fixed order of the actual torus
source on the shifted grid. The ordinary and sourced coefficients
come from the same physical fast covariance and the same site ordering
(the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVSignedGrid_of_physicalSiteOrder
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (k : ℕ) (cut : TorusFirstStepCutoff) (r : ℝ)
    {m : ℕ} (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) :
    let Γ := torusFirstStepModePeriodLattice T
    let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
    let d := torusFirstStepSiteCount T
    let out := torusFirstStepImageSiteEquiv T
    let φ := lastModeSpatialGridMap y (r / Real.sqrt cut.cutoff.d.1)
      (r * Real.sqrt cut.cutoff.d.1) out grid p
    let W := hmsosSampledUVSiteOrder F β ξ T hT w y P A k
    let b j := !(out j).2
    let x j := torusFirstStepModeQuotientEquiv T (out j).1
    let coeff (U : Finset (Fin (2 * d))) :=
      (∏ j ∈ U, if b j then 1 else -torusFirstStepModeGauge y) *
        ((r : ℂ)⁻¹ ^ U.card * (monomialBasis d).coord U W)
    ExteriorAlgebra.map ((firstBulkDualGeneratorMap m).comp φ)
      (W - grassmannScalarPart d W • 1) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin (2 * d)))).erase ∅,
        let j := U.orderEmbOfFin rfl
        coeff U • ∑ v : Fin U.card → Fin 2, ExteriorAlgebra.ιMulti ℂ U.card
          (fun i => finiteVolumeBBFSiteField Γ τ (finiteVolumeBBFGridField Γ grid)
            (if b (j i) then jetBlackLabel (v i) else jetWhiteLabel (v i))
            JetMultiIndex.zero (x (j i))) :=
  hmsosSampledUVSignedGrid_of_siteOrder y cut r (torusFirstStepImageSiteEquiv T) grid p _
    (hmsosSampledUVSiteOrder_colourBalanced F β ξ T hT w y P A k)

set_option backward.isDefEq.respectTransparency false in
/-- The physical UV exterior convolution commutes with colour charge.
Both its black and white summands stay in their original colour
subspace, including after summing their planar lifts. -/
theorem hmsosSampledUVExteriorConvolution_commutes_colour {ι : Type*}
    {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    (T : RGTorusShape) (y : Fin 3 → ℂ) (t : ℂ) :
    let n := torusFirstStepSiteCount T
    let D := gaussianDiagonalScale (gaussianColourWeights n t)
    let L := hmsosSampledUVExteriorConvolution K z T y
    D.comp L = L.comp D := by
  intro n D L
  let J := D.toContinuousLinearMap
  let f := hmsosSampledUVExteriorLine K z y
  have hsum (v : Fin n → GeneratorSpace n) (k : HexCoord → Fin n) :
      Summable (fun x => f x • v (k x)) := by
    let m := ∑ j, ‖v j‖
    have hs : Summable (fun x : HexCoord => ‖f x‖ * m) :=
      (sampledUVExteriorLine_summable K z y).mul_right m
    have hle (x : HexCoord) : ‖f x • v (k x)‖ ≤ ‖f x‖ * m := by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ (k x))) (norm_nonneg _)
    exact (hs.of_nonneg_of_le (fun x => norm_nonneg (f x • v (k x))) hle).of_norm
  have hEigen (v : Fin n → GeneratorSpace n) (k : HexCoord → Fin n) (c : ℂ)
      (hc : ∀ j, D (v j) = c • v j) :
      D (∑' x, f x • v (k x)) = c • (∑' x, f x • v (k x)) := by
    change J (∑' x, f x • v (k x)) = _
    rw [J.map_tsum (hsum v k), ← (hsum v k).tsum_const_smul c]
    apply tsum_congr
    intro x
    change D (f x • v (k x)) = c • (f x • v (k x))
    rw [map_smul, hc, smul_comm]
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro i
  rw [Pi.basisFun_apply]
  change D (L (Pi.single i 1)) = L (D (Pi.single i 1))
  have hiAll : i.val < 2 * n := i.isLt
  have hL : L (Pi.single i 1) =
      if hi : i.val < n then
        ∑' x : HexCoord, f x • blackVector (torusFirstStepBlackModeIndex T
          ((torusFirstStepBlackModeIndex T).symm ⟨i.val, hi⟩ +
            (x : HexCoord ⧸ torusFirstStepModePeriodLattice T)))
      else
        ∑' x : HexCoord, f x • whiteVector (torusFirstStepWhiteModeIndex T
          ((torusFirstStepWhiteModeIndex T).symm ⟨i.val - n, by change i.val - n < n; omega⟩ -
            (x : HexCoord ⧸ torusFirstStepModePeriodLattice T))) := by
    simp only [L, hmsosSampledUVExteriorConvolution, ← Pi.basisFun_apply, Module.Basis.constr_basis]
    rfl
  by_cases hi : i.val < n
  · let j : Fin n := ⟨i.val, hi⟩
    have he : Pi.single i (1 : ℂ) = blackVector j := by
      unfold blackVector
      congr 1
    rw [show D (Pi.single i 1) = t • Pi.single i 1 by
      simpa only [he, D] using gaussianDiagonalScale_black t j, map_smul, hL, dite_eq_left hi]
    exact hEigen blackVector _ t (gaussianDiagonalScale_black t)
  · let j : Fin n := ⟨i.val - n, by omega⟩
    have he : Pi.single i (1 : ℂ) = whiteVector j := by
      unfold whiteVector
      congr 1
      apply Fin.ext
      change i.val = n + (i.val - n)
      omega
    rw [show D (Pi.single i 1) = t⁻¹ • Pi.single i 1 by
      simpa only [he, D] using gaussianDiagonalScale_white t j, map_smul, hL, dite_eq_right hi]
    exact hEigen whiteVector _ t⁻¹ (gaussianDiagonalScale_white t)

set_option backward.isDefEq.respectTransparency false in
/-- Colour balance of the actual ultraviolet order after the exterior
convolution. The signed same-grid readout therefore applies to the
convolved order used in the physical prefix. -/
theorem hmsosSampledUVConvolvedOrder_colourBalanced
    {ι : Type*} {C : FirstStepFamilyConstants} (K : FirstStepFamilyData ι C) (z : ι)
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) (T : RGTorusShape) (hT : T ∈ F.tori)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (P : PhysicalDispersionSetup)
    (A : RGTorusEdgeOrbit T → ℂ) (r : ℕ) :
    SpatialKernelColourBalanced (torusFirstStepImageSiteEquiv T)
      (ExteriorAlgebra.map (hmsosSampledUVExteriorConvolution K z T y)
        (hmsosSampledUVSiteOrder F β ξ T hT w y P A r)) := by
  apply spatialKernelColourBalanced_of_fixed (torusFirstStepImageSiteEquiv T)
  rw [sampledUV_torusOutColourWeights_eq, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map,
    hmsosSampledUVExteriorConvolution_commutes_colour, ← ExteriorAlgebra.map_comp_map,
    AlgHom.comp_apply, sampledUVSiteOrder_fixed_colour F β ξ T hT w y P A r]

end TiltedIsing.Impl.Transfer

end
