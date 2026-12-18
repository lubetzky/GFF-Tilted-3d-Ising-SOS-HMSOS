-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import TiltedIsing.Impl.RG.ReferenceUVTorusShellHaarMass
import all TiltedIsing.Impl.RG.ReferenceUVSteinerWeight
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic

/-! # Planar representatives of a torus tree with its original edge lengths -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG SimpleGraph

private noncomputable def liftWalk (T : ℝ) [Fact (0 < T)]
    {V : Type*} (q : V → ReferenceUVSquareTorus T) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) : ℝ × ℝ :=
  match p with
  | .nil => 0
  | @SimpleGraph.Walk.cons _ _ u w _ _ p =>
    referenceUV_squareCellLift T (q u - q w) + liftWalk T q p

private theorem liftWalk_quotient (T : ℝ) [Fact (0 < T)]
    {V : Type*} (q : V → ReferenceUVSquareTorus T) {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) :
    referenceUV_toSquareTorus T (liftWalk T q p) = q u - q v := by
  induction p with
  | nil =>
    rw [liftWalk, sub_self]
    rfl
  | @cons u w v h p ih =>
    rw [liftWalk]
    change referenceUV_toSquareTorus T (referenceUV_squareCellLift T (q u - q w)) +
      referenceUV_toSquareTorus T (liftWalk T q p) = _
    rw [referenceUV_squareCellLift_quotient, ih]
    abel

/-- A rooted witness tree can be lifted edge by edge to the plane.
The pins differ from the given torus positions by the one root
translation, and the square-root length of each tree edge is preserved. -/
theorem exists_ordinarySteinerTree_lift
    (T : ℝ) [Fact (0 < T)] {V : Type*} (G : SimpleGraph V) (hG : G.IsTree)
    (q : V → ReferenceUVSquareTorus T) (pin : V) :
    ∃ y : V → ℝ × ℝ, y pin = 0 ∧
      (∀ u, referenceUV_toSquareTorus T (y u) = q u - q pin) ∧
      ∀ u v, G.Adj u v → dist (y u) (y v) = dist (q u) (q v) := by
  classical
  choose path hpath huniq using (hG.existsUnique_path · pin)
  refine ⟨fun u => liftWalk T q (path u), ?_, fun u => liftWalk_quotient T q (path u), ?_⟩
  · change liftWalk T q (path pin) = 0
    rw [← huniq pin .nil Walk.IsPath.nil, liftWalk]
  intro u v huv
  wlog h : (path v).length ≤ (path u).length generalizing u v
  · rw [dist_comm (liftWalk T q (path u)), dist_comm (q u)]
    exact this v u huv.symm (le_of_not_ge h)
  have hn : u ∉ (path v).support := by
    intro hm
    have ht : (path v).takeUntil u hm = .cons huv.symm .nil :=
      (hG.existsUnique_path v u).unique ((hpath v).takeUntil hm)
        (Walk.IsPath.nil.cons (by simpa using huv.ne.symm))
    have hdrop := huniq u ((path v).dropUntil u hm) ((hpath v).dropUntil hm)
    rw [← Walk.take_spec (path v) hm, Walk.length_append, ht, hdrop,
      Walk.length_cons, Walk.length_nil] at h
    omega
  have he := huniq u (.cons huv (path v)) ((hpath v).cons hn)
  change dist (liftWalk T q (path u)) (liftWalk T q (path v)) = dist (q u) (q v)
  conv_lhs => rw [← he, liftWalk]
  rw [dist_eq_norm, add_sub_cancel_right, dist_eq_norm (q u) (q v)]
  exact referenceUV_squareCellLift_norm T Fact.out _

/-- Every finite torus tuple admits a coherent relative planar lift
with cost within any positive additive reserve. The extension tree
can include vertices outside the observed tuple. -/
theorem exists_ordinarySteinerTuple_lift
    {I : Type*} [Fintype I] (T : ℝ) [Fact (0 < T)]
    (q : I → ReferenceUVSquareTorus T) (pin : I) (ε : ℝ) (hε : 0 < ε) :
    ∃ y : I → ℝ × ℝ, y pin = 0 ∧
      (∀ i, referenceUV_toSquareTorus T (y i) = q i - q pin) ∧
      referenceUV_steinerLength (Finset.univ.image y) <
        referenceUV_steinerLength (Finset.univ.image q) + ε := by
  classical
  let X := Finset.univ.image q
  have hX : X.Nonempty := ⟨q pin, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨_, ⟨Y, hXY, G, hG, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (steinerCosts_nonempty X hX)
    (lt_add_of_pos_right (referenceUV_steinerLength X) hε)
  let iY (i : I) : {z // z ∈ Y} := ⟨q i, hXY (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨y, hpin, hq, hEdge⟩ := exists_ordinarySteinerTree_lift T G hG Subtype.val (iY pin)
  have hy : Function.Injective y := by
    intro a b hab
    have he := congrArg (referenceUV_toSquareTorus T) hab
    rw [hq, hq] at he
    exact Subtype.ext (sub_left_injective he)
  let e := Equiv.ofInjective y hy
  let Z := Y.attach.image y
  let R (z : {z // z ∈ Z}) : Set.range y :=
    ⟨z.val, (Finset.mem_image.mp z.property).imp fun a ha => ha.2⟩
  let F : {z // z ∈ Y} ≃ {z // z ∈ Z} :=
    { toFun := fun z => ⟨y z, Finset.mem_image_of_mem _ (Finset.mem_attach _ _)⟩
      invFun := fun z => e.symm (R z)
      left_inv := by intro z; exact e.symm_apply_apply z
      right_inv := by
        intro z
        apply Subtype.ext
        change y (e.symm (R z)) = z.val
        exact congrArg (fun w : Set.range y => w.val) (e.apply_symm_apply (R z)) }
  let H := G.map F.toEmbedding
  have hH : H.IsTree := (SimpleGraph.Iso.map F G).isTree_iff.mp hG
  have hedge : treeEdges Z H = (treeEdges Y G).map F.toEmbedding.sym2Map := by
    apply Finset.coe_injective
    rw [coe_treeEdges, Finset.coe_map, coe_treeEdges, SimpleGraph.edgeSet_map]
  have hcost : referenceUV_steinerTreeCost Z H = referenceUV_steinerTreeCost Y G := by
    unfold referenceUV_steinerTreeCost
    rw [hedge, Finset.sum_map]
    apply Finset.sum_congr rfl
    intro ed hed
    induction ed using Sym2.inductionOn with
    | _ u v =>
      change Real.sqrt (dist (y u) (y v)) = Real.sqrt (dist u.val v.val)
      apply congrArg Real.sqrt
      have hed' : s(u,v) ∈ G.edgeSet := by
        rw [← coe_treeEdges]
        exact hed
      exact hEdge u v hed'
  refine ⟨y ∘ iY, hpin, (fun i => hq (iY i)), ?_⟩
  have hsub : Finset.univ.image (y ∘ iY) ⊆ Z := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact (F (iY i)).property
  have hbound := csInf_le (steinerCosts_bddBelow _) ⟨Z, hsub, H, hH, rfl⟩
  exact hbound.trans_lt (hcost.trans_lt hlt)

end TiltedIsing.Impl.Reference.Packet7R1
