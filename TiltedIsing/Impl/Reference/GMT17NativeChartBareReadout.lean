-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartReadouts
public import TiltedIsing.Impl.RG.JetKernelSymbolJets
import Mathlib.Tactic

/-! # The constant quartic of the actual bare cell kernel

The pinned symbol sum counts the two plaquette starts per checkerboard
cell. The external permutation sign is kept in the determinant.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG

private theorem chartConstantSiteVector_translate_cell (x t : Position) (γ : Fin 4) :
    chartConstantSiteVector (x + chartCellDisplacement t) γ =
      chartConstantSiteVector x γ *
        renormalizedLatticeCharacter
          (infraredSignedMomentum γ (chartCellFermi (infraredLabelFlavor γ))) t := by
  have hp : chartSiteParity (x + chartCellDisplacement t) = chartSiteParity x := by
    rcases x with ⟨x₁, x₂⟩
    rcases t with ⟨t₁, t₂⟩
    simp only [chartSiteParity, chartCellDisplacement, Prod.mk_add_mk]
    omega
  have hx : chartSiteCell (x + chartCellDisplacement t) = chartSiteCell x + t := by
    rcases x with ⟨x₁, x₂⟩
    rcases t with ⟨t₁, t₂⟩
    simp only [chartSiteCell, chartCellDisplacement, Prod.mk_add_mk, Prod.mk.injEq]
    constructor <;> omega
  by_cases h : chartSiteParity x = ((γ.val % 2 : ℕ) : ℤ)
  · simp only [chartConstantSiteVector, hp, hx, h, ite_true, chartCellWeight_add]
  · simp only [chartConstantSiteVector, hp, h, ite_false, zero_mul]

private theorem chartConstantSiteVector_prod_translate_cell (x : Fin 4 → Position) (t : Position) :
    (∏ i, chartConstantSiteVector (x i + chartCellDisplacement t) i) =
      ∏ i, chartConstantSiteVector (x i) i := by
  simp_rw [chartConstantSiteVector_translate_cell]
  rw [Finset.prod_mul_distrib, ← renormalizedLatticeCharacter_sum]
  rw [show (∑ i : Fin 4, infraredSignedMomentum i (chartCellFermi (infraredLabelFlavor i))) = 0 by
    simp [Fin.sum_univ_four, infraredSignedMomentum, infraredLabelFlavor, chartCellFermi]]
  simp [renormalizedLatticeCharacter, sourceMomentumDot]

private theorem chartBare_placed_hasSum (p : Fin 4 → Position) :
    HasSum (fun y : RGAnchoredPositionTuple 3 =>
      if ∀ j, chartCellSite j (y.val j) = p j then (∏ j, chartCellWeight j (y.val j)) else 0)
      (if p 0 = 0 then ∏ j, chartConstantSiteVector (p j) j else 0) := by
  classical
  have h0 (y : RGAnchoredPositionTuple 3) : chartCellSite 0 (y.val 0) = 0 := by
    rw [y.property]
    rfl
  by_cases hp : p 0 = 0
  · rw [ite_eq_left hp]
    by_cases ha : ∀ j, chartSiteParity (p j) = ((j.val % 2 : ℕ) : ℤ)
    · let y : RGAnchoredPositionTuple 3 := ⟨fun j => chartSiteCell (p j), by
        change chartSiteCell (p 0) = (0, 0)
        rw [hp]
        rfl⟩
      have he (z : RGAnchoredPositionTuple 3) :
          (∀ j, chartCellSite j (z.val j) = p j) ↔ z = y := by
        constructor
        · intro h
          apply Subtype.ext
          funext j
          exact (chartSiteCell_cellSite j (z.val j)).symm.trans (congrArg chartSiteCell (h j))
        · rintro rfl j
          exact chartCellSite_siteCell (ha j)
      refine (hasSum_ite_eq y (∏ j, chartConstantSiteVector (p j) j)).congr_fun ?_
      intro z
      rw [if_congr (he z) rfl rfl]
      by_cases h : z = y
      · subst z
        simp [chartConstantSiteVector, ha, y]
      · simp [h]
    · obtain ⟨j, hj⟩ := not_forall.mp ha
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [chartConstantSiteVector, ite_eq_right hj])]
      refine hasSum_zero.congr_fun fun y => ?_
      have he : ¬ ∀ j, chartCellSite j (y.val j) = p j := by
        intro h
        exact hj ((congrArg chartSiteParity (h j)).symm.trans (chartCellSite_parity _ _))
      simp [he]
  · rw [ite_eq_right hp]
    refine hasSum_zero.congr_fun fun y => ?_
    have he : ¬ ∀ j, chartCellSite j (y.val j) = p j := fun h => hp ((h 0).symm.trans (h0 y))
    simp [he]

private theorem chartBare_geometry_expand (a : ℝ) (y : RGAnchoredPositionTuple 3) :
    (chartCellBare a).value 4 (fun j => (j, JetMultiIndex.zero)) y.val =
      (2 * plaquetteActivity (bareCoordinate a)) *
        ∑ i : Fin 4, ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          if ∀ j, chartCellSite j (y.val j) = -plaquetteOffset i + plaquetteOffset (σ j) then
            (∏ j, chartCellWeight j (y.val j)) else 0 := by
  classical
  have hv := chartCellBare_value a 1 id y.val
  change (chartCellBare a).value 4 (fun j => (j, JetMultiIndex.zero)) y.val = _ at hv
  rw [hv]
  have h0 : chartCellSite 0 (y.val 0) = 0 := by rw [y.property]; rfl
  simp only [chartBareGeometry, chartRootedGeometry, chartWordGeometry, h0, zero_sub,
    Matrix.det_apply', Matrix.of_apply, id_eq]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro σ _
  by_cases h : ∀ j, chartCellSite j (y.val j) = -plaquetteOffset i + plaquetteOffset (σ j)
  · have he (j : Fin 4) : -plaquetteOffset i + plaquetteOffset (σ j) =
        chartCellSite j (y.val j) := (h j).symm
    rw [ite_eq_left h]
    simp only [he, ite_true, Finset.prod_const_one, mul_one]
    norm_num
    ring
  · obtain ⟨j, hj⟩ := not_forall.mp h
    have hz : (∏ t : Fin 4, if -plaquetteOffset i + plaquetteOffset (σ t) =
        chartCellSite t (y.val t) then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Ne.symm hj])
    simp [hz, h]

private noncomputable def chartPlaquetteProduct (t : Position) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  ∏ j, chartConstantSiteVector (t + plaquetteOffset (σ j)) j

private theorem chartBare_symbol_eq_placed (a : ℝ) :
    (chartCellBare a).symbol 3 id 0 =
      (2 * plaquetteActivity (bareCoordinate a)) *
        ∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) *
          chartPlaquetteProduct (-plaquetteOffset (σ 0)) σ := by
  classical
  rw [JetKernel.symbol_at_zero]
  let p (i : Fin 4) (σ : Equiv.Perm (Fin 4)) (j : Fin 4) :=
    -plaquetteOffset i + plaquetteOffset (σ j)
  let F (i : Fin 4) (σ : Equiv.Perm (Fin 4)) (y : RGAnchoredPositionTuple 3) :=
    (Equiv.Perm.sign σ : ℂ) *
      (if ∀ j, chartCellSite j (y.val j) = p i σ j then ∏ j, chartCellWeight j (y.val j) else 0)
  have hi (i : Fin 4) (σ : Equiv.Perm (Fin 4)) : p i σ 0 = 0 ↔ i = σ 0 := by
    have he : Function.Injective plaquetteOffset := by decide
    change -plaquetteOffset i + plaquetteOffset (σ 0) = 0 ↔ i = σ 0
    rw [neg_add_eq_sub, sub_eq_zero, he.eq_iff, eq_comm]
  have hF (i : Fin 4) (σ : Equiv.Perm (Fin 4)) :
      HasSum (F i σ) ((Equiv.Perm.sign σ : ℂ) *
        (if i = σ 0 then chartPlaquetteProduct (-plaquetteOffset i) σ else 0)) := by
    simpa only [F, hi, p, chartPlaquetteProduct] using
      (chartBare_placed_hasSum (p i σ)).mul_left (Equiv.Perm.sign σ : ℂ)
  calc
    _ = (2 * plaquetteActivity (bareCoordinate a)) * ∑' y, ∑ i, ∑ σ, F i σ y := by
      rw [← tsum_mul_left]
      exact tsum_congr fun y => chartBare_geometry_expand a y
    _ = (2 * plaquetteActivity (bareCoordinate a)) * ∑ i, ∑ σ, ∑' y, F i σ y := by
      rw [Summable.tsum_finsetSum (fun i _ =>
        summable_sum (s := Finset.univ) (fun σ _ => (hF i σ).summable))]
      simp only [Summable.tsum_finsetSum (fun σ _ => (hF _ σ).summable)]
    _ = _ := by
      simp_rw [(hF _ _).tsum_eq]
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro σ _
      rw [← Finset.mul_sum, Finset.sum_ite_eq']
      simp

private theorem chartPlaquetteProduct_add_cell (t u : Position) (σ : Equiv.Perm (Fin 4)) :
    chartPlaquetteProduct (t + chartCellDisplacement u) σ = chartPlaquetteProduct t σ := by
  unfold chartPlaquetteProduct
  simp_rw [add_right_comm t (chartCellDisplacement u)]
  exact chartConstantSiteVector_prod_translate_cell _ u

private theorem chartPlaquetteProduct_rooted (σ : Equiv.Perm (Fin 4)) :
    chartPlaquetteProduct (-plaquetteOffset (σ 0)) σ =
      chartPlaquetteProduct 0 σ + chartPlaquetteProduct e₁ σ := by
  have hzero (t : Position) (h : chartSiteParity (t + plaquetteOffset (σ 0)) ≠ 0) :
      chartPlaquetteProduct t σ = 0 := by
    unfold chartPlaquetteProduct
    apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4))
    simpa [chartConstantSiteVector] using
      (ite_eq_right h : (if chartSiteParity (t + plaquetteOffset (σ 0)) = 0 then
        chartCellWeight 0 (chartSiteCell (t + plaquetteOffset (σ 0))) else (0 : ℂ)) = 0)
  have hcase (j : Fin 4) (he : σ 0 = j) (t other u : Position)
      (hp : chartSiteParity (other + plaquetteOffset j) ≠ 0)
      (ht : -plaquetteOffset j = t + chartCellDisplacement u) :
      chartPlaquetteProduct (-plaquetteOffset (σ 0)) σ = chartPlaquetteProduct t σ ∧
      chartPlaquetteProduct other σ = 0 := by
    constructor
    · rw [he, ht, chartPlaquetteProduct_add_cell]
    · apply hzero
      rwa [he]
  have hs (j : Fin 4) (he : σ 0 = j) :
      chartPlaquetteProduct (-plaquetteOffset (σ 0)) σ =
        chartPlaquetteProduct 0 σ + chartPlaquetteProduct e₁ σ := by
    fin_cases j
    · obtain ⟨h, h'⟩ := hcase 0 he 0 e₁ 0 (by decide) (by decide)
      rw [h, h', add_zero]
    · obtain ⟨h, h'⟩ := hcase 1 he e₁ 0 (-1, -1) (by decide) (by decide)
      rw [h, h', zero_add]
    · obtain ⟨h, h'⟩ := hcase 2 he e₁ 0 (-1, 0) (by decide) (by decide)
      rw [h, h', zero_add]
    · obtain ⟨h, h'⟩ := hcase 3 he 0 e₁ (-1, 0) (by decide) (by decide)
      rw [h, h', add_zero]
  exact hs _ rfl

/-- The quartic carry read by the common chart is (w/2) per cell, or
(w/4) per physical site. The two starts are included with their signs. -/
theorem chartCellBare_quartic_readout (a s : ℝ) :
    ((chartCellBare a).localReadout s).quartic = (bareCoordinate a : ℂ) / 2 := by
  change (chartCellBare a).symbol 3 id 0 = _
  rw [chartBare_symbol_eq_placed]
  simp_rw [chartPlaquetteProduct_rooted, mul_add, Finset.sum_add_distrib]
  have h (t : Position) :
      (∑ σ : Equiv.Perm (Fin 4), (Equiv.Perm.sign σ : ℂ) * chartPlaquetteProduct t σ) = -4 := by
    simpa only [Matrix.det_apply', Matrix.of_apply, chartPlaquetteProduct] using
      chartConstantPlaquette_det t
  rw [h, h, plaquetteActivity]
  ring

/-- The incoming native action has a zero two-field sector at every
ordered cell word, including all derivative labels. -/
theorem chartCellBare_quadratic_zero (a : ℝ) (l : Fin 2 → JetLeg) (x : Fin 2 → Position) :
    (chartCellBare a).value 2 l x = 0 := by
  simp [chartCellBare, chartBareGeometryAt_even a 0, chartBareGeometry]

/-- Both kinetic directions of the common bare readout vanish. -/
theorem chartCellBare_slope_zero (a s : ℝ) (ω e : Fin 2) :
    ((chartCellBare a).localReadout s).slope ω e = 0 := by
  simp [JetKernel.localReadout, JetKernel.symbol, chartCellBare_quadratic_zero]

end TiltedIsing.Impl.Reference.GMT17Native
