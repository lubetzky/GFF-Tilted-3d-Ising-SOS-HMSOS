-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesChartCoverage
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkSpatialTails
import Mathlib.Tactic

/-! # One finite common index for bounded rooted torus tuples -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

open Lozenge

private theorem planarChart_mem_of_momentumNorm_le
    (B : ℤ) (v : HexVertex) (h : momentumNorm (v.1.1, v.1.2) ≤ B) :
    v ∈ ((Finset.Icc (-B) B).product (Finset.Icc (-B) B)).product
      (Finset.univ : Finset Bool) := by
  have hcoord (x y : ℝ) : |x| ≤ momentumNorm (x,y) := by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).2
    rw [sq_abs]
    nlinarith [sq_nonneg y]
  have hx := (abs_le.mp ((hcoord (v.1.1 : ℝ) (v.1.2 : ℝ)).trans h))
  have hy := abs_le.mp ((hcoord (v.1.2 : ℝ) (v.1.1 : ℝ)).trans
    (show momentumNorm (v.1.2,v.1.1) ≤ B by
      simpa only [momentumNorm, add_comm] using h))
  apply Finset.mem_product.mpr
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩, Finset.mem_univ _⟩
  · exact_mod_cast hx
  · exact_mod_cast hy

/-- A finite common planar family contains every torus piece with bounded
order, bounded inputs and bounded full footprint, for all sufficiently
large tori. The projection is one-to-one on the whole finite family.
The same chart includes the fixed sources (the proof of Theorem 5.15 [`thm:torus-first-step`]). -/
theorem torusFirstTrees_boundedRootedIndex_eventually_covered
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (T : ℕ → RGTorusShape) (hT : ∀ n, T n ∈ D.tori)
    (hscale : Tendsto (fun n => ((T n).scale : ℝ)) atTop atTop)
    {rootCoord : HexCoord} (rootColor : Bool) (source : Finset HexVertex)
    (R M : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    ∃ S : Finset (TorusFirstTreesPlanarRootedIndex rootColor rootCoord),
      ∀ᶠ n : ℕ in atTop,
        let Γ := rgPeriodLattice (T n).basis
        let π := quotientHex Γ
        let V := QuotientHexVertex Γ
        let P := RGTorusPattern (T n) ⊕ RGTorusEdgeOrbit (T n)
        let support : P → Finset V
          | .inl P => rgTorusPatternSupport P
          | .inr e => rgTorusEdgeOrbitSupport e
        ∃ hi : ∀ i ∈ S, Set.InjOn (QuotientAddGroup.mk' Γ) (i.positions source : Set HexCoord),
          Function.Injective (fun i : {i // i ∈ S} => i.val.project source (T n) (hi i.val i.property)) ∧
          ∀ (i : FirstTreeInputTupleIndex P) (U : Finset V),
            i.1 < R → π (rootCoord, rootColor) ∈ U →
            (∀ j Q, i.2 j = Sum.inl Q → rgTorusPatternSize Q ≤ M) →
            torusFirstTreesQuotientTreeLength Γ Prod.fst
              ((Finset.univ.biUnion fun j => support (i.2 j)) ∪ U) ≤ L →
            ∃ p : {p // p ∈ S}, p.val.project source (T n) (hi p.val p.property) = (i,U) := by
  let B : ℤ := ⌈4*L^2⌉
  have hB : 4*L^2 ≤ (B : ℝ) := Int.le_ceil _
  let base := ((Finset.Icc (-B) B).product (Finset.Icc (-B) B)).product
    (Finset.univ : Finset Bool)
  let W := base.image (translateHex rootCoord)
  let C := W ∪ source
  have hrootW : (rootCoord, rootColor) ∈ W := by
    apply Finset.mem_image.mpr
    refine ⟨(0, rootColor), ?_, by simp [translateHex]⟩
    apply planarChart_mem_of_momentumNorm_le
    have h : (0 : ℝ) ≤ 4*L^2 := by positivity
    simpa [momentumNorm] using h.trans hB
  let S := (torusFirstTrees_rootedIndex_finite_inChart
    (rootColor := rootColor) (rootCoord := rootCoord) C R).toFinset
  refine ⟨S, ?_⟩
  have hlarge : ∀ᶠ n in atTop, (M : ℝ) / D.cstar + 1 ≤ ((T n).scale : ℝ) :=
    tendsto_atTop.mp hscale _
  filter_upwards [torusFirstTrees_finiteRootedIndex_eventually_embeds D T hT hscale S source,
    torusFirstTrees_eventually_injective_planarPositions
      (torusFirstTreesAdmissibleTorusFamily D T hT hscale) (torusFirstTreesLiftChart C), hlarge]
    with n hS hchart hn
  intro Γ π V P support
  obtain ⟨hi, hi'⟩ := hS
  refine ⟨hi, hi', ?_⟩
  intro i U hR hroot hM hdiam
  let A := (Finset.univ.biUnion fun j => support (i.2 j)) ∪ U
  have hAroot : π (rootCoord, rootColor) ∈ A := Finset.mem_union_right _ hroot
  have hcover : A ⊆ C.image π := by
    intro x hx
    obtain ⟨z, hzx, hdist⟩ := torusFirstTrees_fullFootprint_in_projected_ball
      Γ A (rootCoord, rootColor) hAroot L hL hdiam x hx
    have hzW : z ∈ W := by
      apply Finset.mem_image.mpr
      refine ⟨(z.1 - rootCoord, z.2),
        planarChart_mem_of_momentumNorm_le B _ (hdist.trans hB), ?_⟩
      simp [translateHex]
    exact Finset.mem_image.mpr ⟨z, Finset.mem_union_left _ hzW, hzx⟩
  have hsmall j Q (h : i.2 j = Sum.inl Q) :
      (rgTorusPatternSize Q : ℝ) < D.cstar * ((T n).scale : ℝ) := by
    have hm : (rgTorusPatternSize Q : ℝ) ≤ M := by exact_mod_cast hM j Q h
    have hlarge' : (M : ℝ) / D.cstar < ((T n).scale : ℝ) :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le hn
    exact hm.trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ D.cstar_pos).mp hlarge')
  obtain ⟨p, horder, hout, hinput, hp, hproj⟩ :=
    torusFirstTrees_rootedIndex_surj_on_chart D (T n) (hT n) i U hroot C source
      Finset.subset_union_right (Finset.mem_union_left _ hrootW) hchart
      (fun _ hx => hcover (Finset.mem_union_right _ hx)) hsmall
      (fun j x hx => by
        have hxs : x ∈ support (i.2 j) := by
          cases h : i.2 j <;> simpa only [support, h] using hx
        exact hcover (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
          ⟨j, Finset.mem_univ _, hxs⟩)))
  have hpS : p ∈ S := (torusFirstTrees_rootedIndex_finite_inChart C R).mem_toFinset.mpr
    ⟨horder.trans_lt hR, hinput, hout⟩
  exact ⟨⟨p,hpS⟩, hproj⟩

/-- The finite-truncation form of Tannery's argument used in the proof of Theorem 5.15 [`thm:torus-first-step`].
The common finite carrier may be chosen from a joint order, size, spatial,
and Taylor-degree truncation. Local uniform convergence and uniform
absolute tails suffice even if the finite tori have different carriers. -/
theorem torusFirstTrees_tendstoUniformly_of_commonTruncations
    {I Y E : Type*} [NormedAddCommGroup E]
    (f : ℕ → Y → I → E) (g : I → E) (total : ℕ → Y → E) (bulk : E)
    (hlocal : ∀ i ε, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y, ‖f n y i - g i‖ < ε)
    (htail : ∀ ε, 0 < ε → ∃ S : Finset I,
      ‖(∑ i ∈ S, g i) - bulk‖ < ε ∧
      ∀ᶠ n : ℕ in atTop, ∀ y, ‖total n y - (∑ i ∈ S, f n y i)‖ < ε) :
    TendstoUniformly total (fun _ => bulk) atTop := by
  classical
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨S, hbulk, htorus⟩ := htail (ε/3) (by positivity)
  let tol := ε / (3 * (S.card + 1 : ℝ))
  have htol : 0 < tol := by dsimp [tol]; positivity
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ S, ∀ y, ‖f n y i - g i‖ < tol :=
    S.eventually_all.mpr fun i _ => hlocal i tol htol
  filter_upwards [htorus, hall] with n htorus hall
  intro y
  have hsum : ‖(∑ i ∈ S, f n y i) - (∑ i ∈ S, g i)‖ ≤ ε/3 := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ S, ‖f n y i - g i‖ := norm_sum_le _ _
      _ ≤ ∑ _i ∈ S, tol := Finset.sum_le_sum fun i hi => (hall i hi y).le
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        change (S.card : ℝ) * tol ≤ ε/3
        dsimp only [tol]
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0 : ℝ) < 3 * (S.card + 1))]
        nlinarith
  rw [dist_comm]
  have hdist := dist_triangle4 (total n y) (∑ i ∈ S, f n y i) (∑ i ∈ S, g i) bulk
  simp only [dist_eq_norm] at hdist ⊢
  linarith [htorus y]

end TiltedIsing.Impl.RG
