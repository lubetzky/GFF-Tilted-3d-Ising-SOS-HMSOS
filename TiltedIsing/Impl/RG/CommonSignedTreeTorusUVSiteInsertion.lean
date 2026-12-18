-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVEffectiveGaussian
import TiltedIsing.Impl.RG.TorusFirstTreesPhysicalInputSign
import Mathlib.Tactic

/-! # Site expression of the interacting torus insertion -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge Transfer
open scoped Classical FirstSourceGaussianBanach

/-- The second component of the actual joint field, regarded as a linear
map of the patch site generators. The black row and white column use
their original signed patch convention. -/
@[expose] noncomputable def physicalTorusUVSiteLift
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis)) :
    GeneratorSpace (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) →ₗ[ℂ] GeneratorSpace d :=
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let V := torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out
  (Pi.basisFun ℂ (Fin (2 * n))).constr ℂ fun j =>
    if hj : j.val < n then (V (⟨j.val, hj⟩, 1)).2
    else (V (⟨j.val - n, by omega⟩, 0)).2

private theorem physicalTorusUVSiteLift_black
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    physicalTorusUVSiteLift cut y r out (blackVector i) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 1)).2 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have h : blackVector i = (Pi.basisFun ℂ (Fin (2 * n))) (i.castLE (by omega)) := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
  simp

private theorem physicalTorusUVSiteLift_white
    {T : RGTorusShape} (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (i : Fin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))) :
    physicalTorusUVSiteLift cut y r out (whiteVector i) =
      (torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out (i, 0)).2 := by
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  have h : whiteVector i = (Pi.basisFun ℂ (Fin (2 * n))) ⟨n + i.val, by omega⟩ := by
    rw [Pi.basisFun_apply]
    rfl
  rw [h, physicalTorusUVSiteLift, Module.Basis.constr_basis]
  simp [← show n = Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis) from rfl]

/-- The bare site source insertion uses exactly the actual labelled
patterns and free-edge source factors, with the same patch sign. -/
@[expose] noncomputable def physicalTorusUVBareSiteInsertion
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ)
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    Algebra (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)) :=
  ∑ p : TorusFirstTreesInput T J,
    let P := torusFirstTreesInputPattern p
    let coef := torusFirstTreesPatchInputSign P *
      (torusFirstTreesInputBaseScalar F β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor A p)
    coef • ((torusFirstTreesPatternWord P).map fun q =>
      ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)).prod

/-- The whole sourced spatial insertion is a lift of the bare site
insertion. The equality holds before contraction, with all labelled
inputs on either side in their original order. -/
theorem physicalTorusUVBareSiteInsertion_map
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (β : ℝ) (ξ : Ξ) {T : RGTorusShape} (hT : T ∈ F.tori)
    (cut : TorusFirstStepCutoff) (y : Fin 3 → ℂ) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (J : Finset (RGTorusEdgeOrbit T)) (A : RGTorusEdgeOrbit T → ℂ) :
    ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut y r out))
      (physicalTorusUVBareSiteInsertion F β ξ hT cut y J A) =
      lastModeSampledSourceSpatialInput F β ξ hT cut y r out J A := by
  classical
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let E := physicalTorusUVSiteLift cut y r out
  let L : GeneratorSpace n →ₗ[ℂ] GeneratorSpace n × GeneratorSpace d := LinearMap.id.prod E
  let V := torusFirstTreesPhysicalSiteVector T cut y (r / Real.sqrt cut.cutoff.d.val)
    (r * Real.sqrt cut.cutoff.d.val) out
  have hV (q : Fin n × Fin 2) : L (if q.2 = 0 then whiteVector q.1 else blackVector q.1) = V q := by
    rcases q with ⟨i, b⟩
    fin_cases b
    · change L (whiteVector i) = V (i, 0)
      apply Prod.ext
      · rfl
      · exact physicalTorusUVSiteLift_white cut y r out i
    · change L (blackVector i) = V (i, 1)
      apply Prod.ext
      · rfl
      · exact physicalTorusUVSiteLift_black cut y r out i
  have hmap :
      (ExteriorAlgebra.map L ∘ fun q : Fin n × Fin 2 =>
        ExteriorAlgebra.ι ℂ (if q.2 = 0 then whiteVector q.1 else blackVector q.1)) =
        fun q => ExteriorAlgebra.ι ℂ (V q) := by
    funext q
    rw [Function.comp_apply, ExteriorAlgebra.map_apply_ι, hV]
  simp only [physicalTorusUVBareSiteInsertion, lastModeSampledSourceSpatialInput,
    torusFirstTreesPhysicalSiteInput, map_sum, map_smul, map_list_prod, List.map_map]
  rw [show ExteriorAlgebra.map (LinearMap.id.prod (physicalTorusUVSiteLift cut y r out)) =
    ExteriorAlgebra.map L from rfl]
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun f =>
    (torusFirstTreesPatchInputSign (torusFirstTreesInputPattern p) *
      (torusFirstTreesInputBaseScalar F β ξ hT cut.cutoff.weights y p *
        torusFirstTreesInputSourceFactor A p)) •
      ((torusFirstTreesPatternWord (torusFirstTreesInputPattern p)).map f).prod) hmap

private theorem siteColourCoords_black {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (blackVector i) = (Pi.single i 1, 0) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff]
  · simp [torusFirstStepGeneratorColorEquiv, blackVector, Pi.single_apply, Fin.ext_iff,
      show n + j.val ≠ i.val by omega]

private theorem siteColourCoords_white {n : ℕ} (i : Fin n) :
    torusFirstStepGeneratorColorEquiv n (whiteVector i) = (0, Pi.single i 1) := by
  apply Prod.ext <;> funext j
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff,
      show j.val ≠ n + i.val by omega]
  · simp [torusFirstStepGeneratorColorEquiv, whiteVector, Pi.single_apply, Fin.ext_iff]

private theorem siteColourCoords_dual {n : ℕ} (v : GeneratorSpace n) :
    let B := torusFirstStepGeneratorColorEquiv n
    B (firstBulkDualGeneratorMap n v) = (-(B v).2, (B v).1) := by
  intro B
  let swap : ((Fin n → ℂ) × (Fin n → ℂ)) →ₗ[ℂ] ((Fin n → ℂ) × (Fin n → ℂ)) :=
    (-LinearMap.snd ℂ _ _).prod (LinearMap.fst ℂ _ _)
  have he : B.toLinearMap.comp (firstBulkDualGeneratorMap n) = swap.comp B.toLinearMap := by
    apply (Pi.basisFun ℂ (Fin (2 * n))).ext
    intro j
    obtain ⟨i | i, rfl⟩ := (colorSumEquiv n).surjective j
    · rw [Pi.basisFun_apply, colorSumEquiv_inl]
      change B (firstBulkDualGeneratorMap n (blackVector i)) = swap (B (blackVector i))
      simp [swap, B, siteColourCoords_black, siteColourCoords_white]
    · rw [Pi.basisFun_apply, colorSumEquiv_inr]
      change B (firstBulkDualGeneratorMap n (whiteVector i)) = swap (B (whiteVector i))
      simp [swap, B, siteColourCoords_black, siteColourCoords_white]
  exact LinearMap.congr_fun he v

private theorem siteGridMap_coord_zero {T : RGTorusShape} {d m : ℕ}
    (y : Fin 3 → ℂ) (rB rW : ℝ)
    (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (grid : Fin m ≃ FiniteVolumeBBFGrid (torusFirstStepModePeriodLattice T))
    (p : Fin 2 → ℝ × ℝ) (j : Fin (2 * d)) :
    let f := (firstBulkDualGeneratorMap m).comp (lastModeSpatialGridMap y rB rW out grid p)
    let B := torusFirstStepGeneratorColorEquiv m
    let b := B (f ((Pi.basisFun ℂ (Fin (2 * d))) j))
    ((out j).2 = false → b.2 = 0) ∧ ((out j).2 = true → b.1 = 0) := by
  intro f B b
  let Γ := torusFirstStepModePeriodLattice T
  let τ := finiteVolumeBBFFlavorTwist p (torusFirstStepOrientationCharacter y)⁻¹
  let x := torusFirstStepModeQuotientEquiv T (out j).1
  let V (c : Bool) := ∑ w : Fin 2, finiteVolumeBBFSiteField Γ τ
    (finiteVolumeBBFGridField Γ grid) (if c then jetWhiteLabel w else jetBlackLabel w)
    JetMultiIndex.zero x
  let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let s := lastModeFourierNormalization T
  let u := s * ((n : ℂ)⁻¹ * (rB : ℂ)⁻¹)
  let v := s⁻¹ * ((Fintype.card (HexCoord ⧸ Γ) : ℂ) * (torusFirstStepModeGauge y * (rW : ℂ)⁻¹))
  have he : b = (-v • (B (V (out j).2)).1, u • (B (V (out j).2)).2) := by
    change B (firstBulkDualGeneratorMap m
      (lastModeSpatialGridMap y rB rW out grid p ((Pi.basisFun ℂ (Fin (2 * d))) j))) = _
    rw [siteColourCoords_dual]
    simp only [lastModeSpatialGridMap, LinearMap.comp_apply, Module.Basis.constr_basis,
      LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, LinearMap.prod_apply, neg_smul]
    rfl
  have hb : (B (V false)).2 = 0 := by
    let W := (LinearMap.snd ℂ (Fin m → ℂ) (Fin m → ℂ)).comp B.toLinearMap
    change W (V false) = 0
    simp only [V, Bool.false_eq_true, ite_false, finiteVolumeBBFSiteField,
      finiteVolumeBBFGridField, map_sum, map_smul]
    apply Finset.sum_eq_zero
    intro w _
    have hw : (jetBlackLabel w).val % 2 = 0 := by fin_cases w <;> decide
    simp only [hw, ite_true, map_smul, W, LinearMap.comp_apply, LinearEquiv.coe_coe,
      B, siteColourCoords_black, LinearMap.snd_apply, smul_zero, Finset.sum_const_zero]
  have hw : (B (V true)).1 = 0 := by
    let K := (LinearMap.fst ℂ (Fin m → ℂ) (Fin m → ℂ)).comp B.toLinearMap
    change K (V true) = 0
    simp only [V, ite_true, finiteVolumeBBFSiteField, finiteVolumeBBFGridField, map_sum, map_smul]
    apply Finset.sum_eq_zero
    intro w _
    have hw : (jetWhiteLabel w).val % 2 ≠ 0 := by fin_cases w <;> decide
    simp only [hw, ite_false, K, LinearMap.comp_apply, LinearEquiv.coe_coe, B,
      siteColourCoords_white, LinearMap.fst_apply, smul_zero, Finset.sum_const_zero]
  constructor
  · intro h
    simp only [he, h, hb, smul_zero]
  · intro h
    simp only [he, h, hw, smul_zero]

/-- The physical slow grid map composed with the site lift has no
cross-colour entries after the signed dual substitution. The two
matrices are the actual Fourier coefficients of the lifted site fields. -/
theorem physicalTorusUVSiteSlow_eq_colourMap
    {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
    (cut : TorusFirstStepCutoff) (r : ℝ)
    {d : ℕ} (out : Fin (2 * d) → QuotientHexVertex (rgPeriodLattice T.basis))
    (p : Fin 2 → ℝ × ℝ) :
    let n := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
    let m := G.modes
    let E := physicalTorusUVSiteLift cut G.twist r out
    let f := (firstBulkDualGeneratorMap m).comp
      (lastModeSpatialGridMap G.twist (r / Real.sqrt cut.cutoff.d.val)
        (r * Real.sqrt cut.cutoff.d.val) out G.grid p)
    let C := torusFirstStepGeneratorColorEquiv m
    let B (i : Fin n) := (C (f (E (blackVector i)))).1
    let W (i : Fin n) := (C (f (E (whiteVector i)))).2
    f.comp E = firstStepGaussianLinearGeneratorMap B W := by
  intro n m E f C B W
  let rB := r / Real.sqrt cut.cutoff.d.val
  let rW := r * Real.sqrt cut.cutoff.d.val
  let K := (LinearMap.fst ℂ (Fin m → ℂ) (Fin m → ℂ)).comp C.toLinearMap
  let L := (LinearMap.snd ℂ (Fin m → ℂ) (Fin m → ℂ)).comp C.toLinearMap
  let φ := Pi.basisFun ℂ (Fin (2 * d))
  have expand (x : GeneratorSpace d) : x = ∑ j, x j • φ j := by
    simpa [φ] using (φ.sum_repr x).symm
  have hblack (i : Fin n) : L (f (E (blackVector i))) = 0 := by
    rw [expand (E (blackVector i)), map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, map_smul]
    cases h : (out j).2
    · have hz : L (f (φ j)) = 0 := (siteGridMap_coord_zero G.twist rB rW out G.grid p j).1 h
      rw [hz, smul_zero]
    · have he : E (blackVector i) j = 0 := by
        rw [show E (blackVector i) = _ from physicalTorusUVSiteLift_black cut G.twist r out i]
        simp [torusFirstTreesPhysicalSiteVector, h]
      simp only [he, zero_smul]
  have hwhite (i : Fin n) : K (f (E (whiteVector i))) = 0 := by
    rw [expand (E (whiteVector i)), map_sum, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, map_smul]
    cases h : (out j).2
    · have he : E (whiteVector i) j = 0 := by
        rw [show E (whiteVector i) = _ from physicalTorusUVSiteLift_white cut G.twist r out i]
        simp [torusFirstTreesPhysicalSiteVector, h]
      simp only [he, zero_smul]
    · have hz : K (f (φ j)) = 0 := (siteGridMap_coord_zero G.twist rB rW out G.grid p j).2 h
      rw [hz, smul_zero]
  apply (Pi.basisFun ℂ (Fin (2 * n))).ext
  intro j
  obtain ⟨i | i, rfl⟩ := (colorSumEquiv n).surjective j
  · rw [Pi.basisFun_apply, colorSumEquiv_inl]
    change f (E (blackVector i)) = firstStepGaussianLinearGeneratorMap B W (blackVector i)
    rw [firstStepGaussianLinearGeneratorMap_black]
    apply C.injective
    rw [map_sum]
    simp only [map_smul, C, siteColourCoords_black, Prod.smul_mk, smul_zero]
    apply Prod.ext
    · rw [Prod.fst_sum]
      change B i = ∑ k, B i k • Pi.single k 1
      simpa using ((Pi.basisFun ℂ (Fin m)).sum_repr (B i)).symm
    · simp only [Prod.snd_sum, Finset.sum_const_zero]
      change L (f (E (blackVector i))) = 0
      exact hblack i
  · rw [Pi.basisFun_apply, colorSumEquiv_inr]
    change f (E (whiteVector i)) = firstStepGaussianLinearGeneratorMap B W (whiteVector i)
    rw [firstStepGaussianLinearGeneratorMap_white]
    apply C.injective
    rw [map_sum]
    simp only [map_smul, C, siteColourCoords_white, Prod.smul_mk, smul_zero]
    apply Prod.ext
    · simp only [Prod.fst_sum, Finset.sum_const_zero]
      change K (f (E (whiteVector i))) = 0
      exact hwhite i
    · rw [Prod.snd_sum]
      change W i = ∑ k, W i k • Pi.single k 1
      simpa using ((Pi.basisFun ℂ (Fin m)).sum_repr (W i)).symm

end TiltedIsing.Impl.RG.Packet3
