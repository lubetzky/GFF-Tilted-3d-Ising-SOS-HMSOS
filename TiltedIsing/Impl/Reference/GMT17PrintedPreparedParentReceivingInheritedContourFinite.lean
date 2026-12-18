-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareBranchSpatial
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareChargeRows
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingBareSector
import TiltedIsing.Impl.Reference.GMT17NativeChartSineShellControl
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelShellUnits
import Mathlib.Tactic

/-! # Finite anchored norms for a single bare contour -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open TiltedIsing.Impl.Grassmann
open scoped ENNReal InnerProductSpace

private theorem bareContour_pinned_support (a : ℝ) (e : BareEndpoint)
    (α : Fin (2 * (e.degree + 1)) → JetLeg) :
    (Function.support (fun x : {x : Fin (2 * (e.degree + 1)) → Position // x 0 = 0} =>
      (printedPreparedBareTerm a e).value (2 * (e.degree + 1)) α x.val)).Finite := by
  classical
  let y (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (i : Fin (2 * (e.degree + 1))) :=
    chartSiteCell (chartCellSite (α 0).1 0 - e.sites (σ 0) + e.sites (σ i))
  let Y (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) :
      {x : Fin (2 * (e.degree + 1)) → Position // x 0 = 0} :=
    ⟨y σ, by
      change chartSiteCell (chartCellSite (α 0).1 0 -
        e.sites (σ 0) + e.sites (σ 0)) = 0
      rw [sub_add_cancel, chartSiteCell_cellSite]⟩
  refine (Set.finite_range Y).subset ?_
  intro x hx
  have hm (i : Fin (2 * (e.degree + 1))) : (α i).2 = JetMultiIndex.zero := by
    by_contra hn
    apply hx
    change (printedPreparedBareTerm a e).value (2 * (e.degree + 1)) α x.val = 0
    have hn' : ¬ ∀ j, (α j).2 = JetMultiIndex.zero := fun h => hn (h i)
    simp [printedPreparedBareTerm, chartCellBare, hn']
  have he := printedPreparedBareTerm_eq_translatedPermutations a e (bareContour_sites_injective e) (fun i => (α i).1) x.val
  have hα : (fun i => ((α i).1, JetMultiIndex.zero)) = α :=
    funext fun i => Prod.ext rfl (hm i).symm
  dsimp only at he
  rw [hα] at he
  have ht : ∃ σ : Equiv.Perm (Fin (2 * (e.degree + 1))), ∃ t : Position,
      ∀ i, t + e.sites (σ i) = chartCellSite (α i).1 (x.val i) := by
    by_contra hn
    apply hx
    change (printedPreparedBareTerm a e).value (2 * (e.degree + 1)) α x.val = 0
    have hzero (σ : Equiv.Perm (Fin (2 * (e.degree + 1)))) (t : Position) :
        (if ∀ i : Fin (2 * (e.degree + 1)), t + e.sites (σ i) =
          chartCellSite (α i).1 (x.val i) then (1 : ℂ) else 0) = 0 :=
      ite_eq_right (fun H => hn ⟨σ, t, H⟩)
    rw [he]
    simp only [hzero, tsum_zero, mul_zero,
      Finset.sum_const_zero, zero_mul]
  obtain ⟨σ, t, ht⟩ := ht
  have h₀ : t = chartCellSite (α 0).1 0 - e.sites (σ 0) := by
    apply eq_sub_of_add_eq
    have h0 : x.val (0 : Fin (2 * (e.degree + 1))) = 0 := x.property
    have H := ht 0
    rw [h0] at H
    exact H
  refine ⟨σ, Subtype.ext (funext fun i => ?_)⟩
  change chartSiteCell (chartCellSite (α 0).1 0 - e.sites (σ 0) +
    e.sites (σ i)) = x.val i
  rw [← h₀, ht i, chartSiteCell_cellSite]

/-- An individual bare contour has finite norm at every receiving scale.
The sum over degrees has one sector and the pinned translations have finite support. -/
theorem printedPreparedBareTerm_finiteAt (a : ℝ) (e : BareEndpoint) (κ b s : ℝ) :
    (printedPreparedBareTerm a e).FiniteAt κ b s := by
  classical
  let K := printedPreparedBareTerm a e
  change K.normAt κ b s < ⊤
  rw [K.normAt_eq_coefficientMass, ENNReal.tsum_sigma', tsum_eq_single (2 * e.degree)]
  swap
  · intro n hn
    have hv (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Position) :
        K.value (n + 2) α x = 0 :=
      bareEndpoint_value_zero_of_ne_degree a e _ (by omega) α x
    simp [JetKernel.coefficientNormMass, hv]
  rw [ENNReal.tsum_prod', tsum_fintype]
  apply ENNReal.sum_lt_top.mpr
  intro α _
  have hdegree : 2 * e.degree + 2 = 2 * (e.degree + 1) := by omega
  let E : RGAnchoredPositionTuple (2 * e.degree + 1) ≃
      {x : Fin (2 * (e.degree + 1)) → Position // x 0 = 0} :=
    ⟨fun x => ⟨fun i => x.val (Fin.cast hdegree.symm i), x.property⟩,
      fun x => ⟨fun i => x.val (Fin.cast hdegree i), x.property⟩,
      fun x => Subtype.ext (funext fun i => congrArg x.val (Fin.ext rfl)),
      fun x => Subtype.ext (funext fun i => congrArg x.val (Fin.ext rfl))⟩
  let β (i : Fin (2 * (e.degree + 1))) := α (Fin.cast hdegree.symm i)
  have hs := (bareContour_pinned_support a e β).preimage E.injective.injOn
  let S := hs.toFinset
  rw [tsum_eq_sum (s := S)]
  · apply ENNReal.sum_lt_top.mpr
    intro x _
    unfold JetKernel.coefficientNormMass
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.inv_lt_top.mpr (by positivity))) ENNReal.ofReal_lt_top
  · intro x hx
    have hz : K.value (2 * (e.degree + 1)) β (E x).val = 0 := by
      simpa only [S, Set.Finite.mem_toFinset, Set.mem_preimage, Function.notMem_support] using hx
    have hcast := bareKernel_value_cast hdegree K β (E x).val
    have ha : (fun i => β (Fin.cast hdegree i)) = α := by funext i; simp [β]
    have hx' : (fun i => (E x).val (Fin.cast hdegree i)) = x.val := by funext i; simp [E]
    rw [ha, hx', hz] at hcast
    simp [JetKernel.coefficientNormMass, hcast]

end TiltedIsing.Impl.Reference.GMT17Printed
