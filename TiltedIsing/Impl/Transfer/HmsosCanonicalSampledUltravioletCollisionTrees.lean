-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosCanonicalSampledUltravioletPlanarTails
import TiltedIsing.Impl.Transfer.LastModeMovingUltravioletFootprintWinding
import TiltedIsing.Impl.RG.FirstTreesLabelledParents
import Mathlib.Tactic

/-! # Winding in the positive planar support-tree sum -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Lozenge Grassmann
open scoped Classical ENNReal

private theorem sampledUVLabelledParent_eq_anchorParent {r : ℕ}
    (S : {S : Finset (ForestPair (Fin (r + 1))) // S ∈ wickSpanningTrees})
    (j : Fin r) :
    firstTreeLabelledParent S j =
      renormalizedAnchorParent (firstTreeWickGraph S.val) (wickSpanningTrees_isTree S.property).connected
        0 ⟨j.succ, Fin.succ_ne_zero j⟩ := by
  let G := firstTreeWickGraph S.val
  let hc : G.Connected := (wickSpanningTrees_isTree S.property).connected
  let u := renormalizedAnchorParent G hc 0 ⟨j.succ, Fin.succ_ne_zero j⟩
  have hu : s(j.succ, u) ∈ G.edgeFinset :=
    SimpleGraph.mem_edgeFinset.mpr ((SimpleGraph.mem_edgeSet G).mpr
      (renormalizedAnchorParent_adj G hc 0 ⟨j.succ, Fin.succ_ne_zero j⟩))
  rw [show G = firstTreeWickGraph S.val from rfl, ← firstTreeLabelledParent_edges S] at hu
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hu
  rcases Sym2.eq_iff.mp hi with h | h
  · obtain rfl := Fin.succ_injective _ h.1
    exact h.2
  · have h₁ := (firstTreeLabelledParent_spec S i).2
    have h₂ := renormalizedAnchorParent_decreases G hc 0 ⟨j.succ, Fin.succ_ne_zero j⟩
    change G.dist 0 (firstTreeLabelledParent S i) + 1 = G.dist 0 i.succ at h₁
    change G.dist u 0 < G.dist j.succ 0 at h₂
    rw [h.2, h.1, SimpleGraph.dist_comm (u := 0) (v := j.succ),
      SimpleGraph.dist_comm (u := 0) (v := u)] at h₁
    omega

/-- Every independent choice of endpoints of a positive support tree
on a colliding footprint spends the winding reserve. This permits
applying the Gram and tree estimates before bounding the collision
tail. The period and the selected rate are independent of the source
support and the twist (the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]). -/
theorem hmsosSampledUVPlanarCollision_supportTreeWeight_le
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    {T : RGTorusShape} (hT : T ∈ F.tori)
    {P : Type*} {r : ℕ} (pattern : P → RGPlanarPattern) (p : Fin (r + 1) → P)
    (hcollision : ¬ Set.InjOn (QuotientAddGroup.mk' (rgPeriodLattice T.basis))
      (((Finset.univ.biUnion (fun v => rgPlanarPatternSupportFinset (pattern (p v)))).image
        Prod.fst : Finset HexCoord) : Set HexCoord))
    (activity : P → ℝ≥0∞) (edge : HexVertex → HexVertex → ℝ≥0∞)
    (a : ℝ) (ha : 0 ≤ a) :
    let support P := rgPlanarPatternSupportFinset (pattern P)
    let port (x : HexVertex) := jetShellSite (torusFirstStepModeCoordinates (-x.1))
    let weight x y := ENNReal.ofReal (Real.exp (2 * a * Real.sqrt ‖port x - port y‖))
    let reserve P := ENNReal.ofReal (Real.exp (2 * a * (rgPlanarPatternSize (pattern P) : ℝ)))
    ENNReal.ofReal (Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant)))) *
      firstTreePatternTupleWeight support activity edge p ≤
      firstTreePatternTupleWeight support (fun P => reserve P * activity P)
        (fun x y => weight x y * edge x y) p := by
  intro support port weight reserve
  let rate := ENNReal.ofReal (Real.exp (a * Real.sqrt ((T.scale : ℝ) / (6 * F.shapeConstant))))
  obtain ⟨x, hx, y, hy, hq, hne⟩ :
      ∃ x ∈ (Finset.univ.biUnion (support ∘ p)).image Prod.fst,
        ∃ y ∈ (Finset.univ.biUnion (support ∘ p)).image Prod.fst,
          QuotientAddGroup.mk' (rgPeriodLattice T.basis) x =
            QuotientAddGroup.mk' (rgPeriodLattice T.basis) y ∧ x ≠ y := by
    by_contra h
    apply hcollision
    intro x hx y hy hq
    exact Classical.not_not.mp (fun hne => h ⟨x, hx, y, hy, hq, hne⟩)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hu
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hv
  change rate * _ ≤ _
  unfold firstTreePatternTupleWeight
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  unfold firstTreePatternUnrootedTerm
  rw [Finset.prod_mul_distrib, mul_left_comm rate,
    mul_comm (∏ x, reserve (p x)) (∏ x, activity (p x)),
    mul_assoc (∏ x, activity (p x))]
  apply mul_le_mul_of_nonneg_left _ bot_le
  let pairs (l : Fin r) := (support (p (firstTreeLabelledParent S l))).product (support (p l.succ))
  have hedges (k : HexVertex → HexVertex → ℝ≥0∞) :
      (∏ l : Fin r, firstTreeSupportEdge k (support (p (firstTreeLabelledParent S l)))
          (support (p l.succ))) =
        ∑ f ∈ Fintype.piFinset pairs, ∏ l : Fin r, k (f l).1 (f l).2 := by
    calc
      _ = ∏ l : Fin r, ∑ xy ∈ pairs l, k xy.1 xy.2 := by
        apply Finset.prod_congr rfl
        intro l _
        unfold firstTreeSupportEdge
        exact (Finset.sum_product (support (p (firstTreeLabelledParent S l))) (support (p l.succ))
          (fun xy : HexVertex × HexVertex => k xy.1 xy.2)).symm
      _ = _ := Finset.prod_univ_sum pairs (fun _ xy => k xy.1 xy.2)
  rw [hedges edge, hedges (fun x y => weight x y * edge x y), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro f hf
  have hmem (l : Fin r) := Finset.mem_product.mp (Fintype.mem_piFinset.mp hf l)
  let G := firstTreeWickGraph S.val
  let hc : G.Connected := (wickSpanningTrees_isTree S.property).connected
  let e : Fin r ≃ {l : Fin (r + 1) // l ≠ 0} :=
    Equiv.ofBijective (fun l => ⟨l.succ, Fin.succ_ne_zero l⟩) (by
      constructor
      · intro a b h
        exact Fin.succ_injective _ (congrArg Subtype.val h)
      · intro l
        have h : l.val ≠ 0 := l.property
        refine ⟨l.val.pred h, Subtype.ext ?_⟩
        exact Fin.succ_pred l.val h)
  let child (l : {l : Fin (r + 1) // l ≠ 0}) := port (f (e.symm l)).2
  let parent (l : {l : Fin (r + 1) // l ≠ 0}) := port (f (e.symm l)).1
  have he (l : {l : Fin (r + 1) // l ≠ 0}) : (e.symm l).succ = l.val :=
    congrArg Subtype.val (e.apply_symm_apply l)
  have hp (l : {l : Fin (r + 1) // l ≠ 0}) :
      firstTreeLabelledParent S (e.symm l) = renormalizedAnchorParent G hc 0 l := by
    rw [sampledUVLabelledParent_eq_anchorParent]
    congr 1
    exact Subtype.ext (he l)
  let Z : Fin (r + 1) → rgPeriodLattice T.basis := 0
  have hroot : ∃ x ∈ support (p 0), True := by
    obtain ⟨g, hg⟩ := (pattern (p 0)).nonempty
    have hg' : g ∈ rgPlanarPatternEdges (pattern (p 0)) :=
      (pattern (p 0)).property.1.mem_toFinset.mpr hg
    exact ⟨g.1, (TorusFirstTreesPlanarInput.edges_spec (.inl (pattern (p 0))) hg').2.2.1, trivial⟩
  obtain ⟨root, hroot, _⟩ := hroot
  have hwind := lastMode_movingVacuum_footprintWinding_le F hT G hc 0 (pattern ∘ p) Z
    (port root) child parent a ha
    ⟨root, hroot, by simp [port, Z]⟩
    (fun l => ⟨(f (e.symm l)).2, he l ▸ (hmem (e.symm l)).2, by simp [child, port, Z]⟩)
    (fun l => ⟨(f (e.symm l)).1, hp l ▸ (hmem (e.symm l)).1, by simp [parent, port, Z]⟩)
    i j u v hi hj (by simpa only [Z, Pi.zero_apply, AddSubgroup.coe_zero, add_zero,
      QuotientAddGroup.mk'_apply] using hq)
    (by simpa only [Z, Pi.zero_apply, AddSubgroup.coe_zero, add_zero] using hne)
  have hreindex :
      (∏ l : {l : Fin (r + 1) // l ≠ 0},
        Real.exp (2 * a * Real.sqrt ‖child l - parent l‖)) =
        ∏ l : Fin r, Real.exp (2 * a * Real.sqrt ‖port (f l).1 - port (f l).2‖) := by
    simp only [child, parent, norm_sub_rev (port (f _).2)]
    exact e.symm.prod_comp (fun l => Real.exp (2 * a * Real.sqrt ‖port (f l).1 - port (f l).2‖))
  rw [hreindex] at hwind
  have hrate : rate ≤ (∏ v, reserve (p v)) * ∏ l : Fin r, weight (f l).1 (f l).2 := by
    simp only [rate, reserve, weight, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _))]
    exact ENNReal.ofReal_le_ofReal hwind
  rw [Finset.prod_mul_distrib, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hrate bot_le

end TiltedIsing.Impl.Transfer

end
