-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingPlaquette
import all TiltedIsing.Impl.Reference.GMT17NativePlaneBareKernels
import Mathlib.Tactic

/-! # Joint spatial reindexing of the original bare contours -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG

private theorem bareContour_sites_injective (e : BareEndpoint) : Function.Injective e.sites := by
  cases e with
  | plaquette => change Function.Injective plaquetteOffset; decide
  | contour b m => exact contourOffset_injective b (m + 3)

private theorem bareContour_placed_eq {e : BareEndpoint}
    {σ π : Equiv.Perm (Fin (2 * (e.degree + 1)))} {t u : Position}
    (h : ∀ i, t + e.sites (σ i) = u + e.sites (π i)) :
    t = u ∧ σ = π := by
  have hs := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Equiv.sum_comp] at hs
  have ht : t = u := nsmul_right_injective (by omega : 2 * (e.degree + 1) ≠ 0)
    (add_right_cancel hs)
  exact ⟨ht, Equiv.ext fun i => bareContour_sites_injective e
    (add_left_cancel (by simpa only [ht] using h i))⟩

private theorem bareContour_value_at_placement (a : ℝ) (e : BareEndpoint)
    (α : Fin (2 * (e.degree + 1)) → Fin 4)
    (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (t : Position)
    (h : ∀ i, chartSiteParity (t + e.sites (σ i)) = ((α i).val % 2 : ℕ)) :
    (printedPreparedBareTerm a e).value _ (fun i => (α i, JetMultiIndex.zero))
      (fun i => chartSiteCell (t + e.sites (σ i))) =
      e.activity a * (Equiv.Perm.sign σ : ℂ) *
        ∏ i, chartConstantSiteVector (t + e.sites (σ i)) (α i) := by
  classical
  rw [printedPreparedBareTerm_eq_translatedPermutations a e (bareContour_sites_injective e)]
  have hsite (i) : chartCellSite (α i) (chartSiteCell (t + e.sites (σ i))) = t + e.sites (σ i) :=
    chartCellSite_siteCell (h i)
  simp only [hsite]
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ σ)]
  · rw [tsum_eq_single t, ite_eq_left (fun _ => rfl), mul_one]
    · refine congrArg (e.activity a * (Equiv.Perm.sign σ : ℂ) * ·) ?_
      exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
    · intro u hu
      exact ite_eq_right (fun hh => hu (bareContour_placed_eq hh).1)
  · intro π _ hπ
    have hz (u : Position) : ¬ ∀ i, u + e.sites (π i) = t + e.sites (σ i) :=
      fun hh => hπ (bareContour_placed_eq hh).2
    simp only [hz, ite_false, tsum_zero, mul_zero]

/-- Reindex the full spatial sum of a family of original bare contours
as one joint sum over all contour permutations and physical translations.
At fixed charges the compatible translation and permutation are unique
at each tuple of occurrence positions. In particular a signed summable
chart row is transported without a new absolute majorant over
permutations or Wick pairings. -/
theorem printedPreparedBareBranch_spatial_hasSum_iff {r : ℕ} (a : ℝ)
    (children : Fin r → BareEndpoint)
    (α : (i : Fin r) → Fin (2 * ((children i).degree + 1)) → Fin 4)
    (B : ((i : Fin r) → Fin (2 * ((children i).degree + 1)) → Position) → ℂ) (value : ℂ) :
    let N := fun i => 2 * ((children i).degree + 1)
    let Z := ((i : Fin r) → Equiv.Perm (Fin (N i))) × (Fin r → Position)
    let site (z : Z) (i : Fin r) (j : Fin (N i)) := z.2 i + (children i).sites (z.1 i j)
    let x (z : Z) (i : Fin r) (j : Fin (N i)) := chartSiteCell (site z i j)
    HasSum (fun v : (i : Fin r) → Fin (N i) → Position =>
      (∏ i, (printedPreparedBareTerm a (children i)).value (N i)
        (fun j => (α i j, JetMultiIndex.zero)) (v i)) * B v) value ↔
      HasSum (fun z : Z =>
        (∏ i, (children i).activity a * (Equiv.Perm.sign (z.1 i) : ℂ) *
          ∏ j, chartConstantSiteVector (site z i j) (α i j)) * B (x z)) value := by
  intro N Z site x
  let P (z : Z) := ∀ i j, chartSiteParity (site z i j) = ((α i j).val % 2 : ℕ)
  let f (z : {z : Z // P z}) := x z.val
  let F (v : (i : Fin r) → Fin (N i) → Position) :=
    (∏ i, (printedPreparedBareTerm a (children i)).value (N i)
      (fun j => (α i j, JetMultiIndex.zero)) (v i)) * B v
  let H (z : Z) :=
    (∏ i, (children i).activity a * (Equiv.Perm.sign (z.1 i) : ℂ) *
      ∏ j, chartConstantSiteVector (site z i j) (α i j)) * B (x z)
  have hsite (z : {z : Z // P z}) (i j) : chartCellSite (α i j) (f z i j) = site z.val i j :=
    chartCellSite_siteCell (z.property i j)
  have hf : Function.Injective f := by
    intro z w h
    have hu (i : Fin r) : z.val.2 i = w.val.2 i ∧ z.val.1 i = w.val.1 i := by
      apply bareContour_placed_eq
      intro j
      change site z.val i j = site w.val i j
      rw [← hsite z i j, ← hsite w i j, h]
    exact Subtype.ext (Prod.ext (funext fun i => (hu i).2) (funext fun i => (hu i).1))
  have hF (v) (hv : v ∉ Set.range f) : F v = 0 := by
    have hbad : ∃ i, ¬ ∃ (σ : Equiv.Perm (Fin (N i))) (t : Position),
        ∀ j, t + (children i).sites (σ j) = chartCellSite (α i j) (v i j) := by
      by_contra h
      push Not at h
      choose π t ht using h
      let z : Z := (π, t)
      have hz : P z := fun i j =>
        (congrArg chartSiteParity (ht i j)).trans (chartCellSite_parity _ _)
      refine hv ⟨⟨z, hz⟩, funext fun i => funext fun j => ?_⟩
      change chartSiteCell (t i + (children i).sites (π i j)) = v i j
      rw [ht i j, chartSiteCell_cellSite]
    obtain ⟨i, hi⟩ := hbad
    have hz : (printedPreparedBareTerm a (children i)).value (N i)
        (fun j => (α i j, JetMultiIndex.zero)) (v i) = 0 := by
      rw [printedPreparedBareTerm_eq_translatedPermutations a (children i)
        (bareContour_sites_injective (children i))]
      have he (σ : Equiv.Perm (Fin (N i))) (t : Position) :
          ¬ ∀ j, t + (children i).sites (σ j) = chartCellSite (α i j) (v i j) :=
        fun h => hi ⟨σ, t, h⟩
      dsimp only [N] at he
      simp only [he, ite_false, tsum_zero, mul_zero, Finset.sum_const_zero, zero_mul]
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i) hz) _
  have hH (z) (hz : z ∉ Set.range (Subtype.val : {z : Z // P z} → Z)) : H z = 0 := by
    have hP : ¬ P z := fun h => hz ⟨⟨z, h⟩, rfl⟩
    obtain ⟨i, j, hij⟩ := not_forall.mp hP |>.imp fun i => not_forall.mp
    have hzero : chartConstantSiteVector (site z i j) (α i j) = 0 := ite_eq_right hij
    unfold H
    rw [Finset.prod_eq_zero (i := i) (Finset.mem_univ i) (by
      rw [Finset.prod_eq_zero (i := j) (Finset.mem_univ j) hzero, mul_zero]), zero_mul]
  have hmatch (z : {z : Z // P z}) : F (f z) = H z.val := by
    refine congrArg (· * B (x z.val)) (Finset.prod_congr rfl fun i _ => ?_)
    exact bareContour_value_at_placement a (children i) (α i) (z.val.1 i) (z.val.2 i) (z.property i)
  change HasSum F value ↔ HasSum H value
  rw [← hf.hasSum_iff hF, ← Subtype.val_injective.hasSum_iff hH]
  exact ⟨fun h => h.congr_fun fun z => (hmatch z).symm, fun h => h.congr_fun hmatch⟩

end TiltedIsing.Impl.Reference.GMT17Printed
