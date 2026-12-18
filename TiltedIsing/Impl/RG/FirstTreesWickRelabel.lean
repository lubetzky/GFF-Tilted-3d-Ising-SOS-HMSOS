-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesSupportProducts
public import TiltedIsing.Impl.RG.FirstTreesInputRootTransport
import Mathlib.Tactic

/-! # Arbitrary re-rooting of the full labelled Wick-tree sum

Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Relabelling all inputs gives a bijection of the
actual spanning-tree carrier. The sum of the original undirected
tree products is symmetric, even though its parent representation
distinguishes label zero.
-/

@[expose] public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Relabel an unordered pair, restoring the canonical increasing
order. Neither orientation nor edge multiplicity is lost. -/
noncomputable def firstTreePairRelabel (σ : Equiv.Perm V) (e : ForestPair V) : ForestPair V :=
  forestPairOfNe (σ e.1.1) (σ e.1.2) (fun h => (ne_of_lt e.2) (σ.injective h))

theorem firstTreePairRelabel_endpoints (σ : Equiv.Perm V) (e : ForestPair V) :
    s((firstTreePairRelabel σ e).1.1,(firstTreePairRelabel σ e).1.2) =
      Sym2.map σ s(e.1.1,e.1.2) := forestPairOfNe_endpoints _ _ _

theorem firstTreePairRelabel_inverse (σ : Equiv.Perm V) (e : ForestPair V) :
    firstTreePairRelabel σ.symm (firstTreePairRelabel σ e) = e := by
  apply forestPair_endpoints_injective
  change s((firstTreePairRelabel σ.symm (firstTreePairRelabel σ e)).1.1,
    (firstTreePairRelabel σ.symm (firstTreePairRelabel σ e)).1.2) = s(e.1.1,e.1.2)
  rw [firstTreePairRelabel_endpoints,firstTreePairRelabel_endpoints]
  simp only [Sym2.map_mk,Equiv.symm_apply_apply]

/-- The pair relabelling is a bijection on the original pair carrier. -/
noncomputable def firstTreePairRelabelEquiv (σ : Equiv.Perm V) : ForestPair V ≃ ForestPair V where
  toFun := firstTreePairRelabel σ
  invFun := firstTreePairRelabel σ.symm
  left_inv := firstTreePairRelabel_inverse σ
  right_inv := firstTreePairRelabel_inverse σ.symm

/-- Relabel all edges of an actual unordered Wick tree. -/
noncomputable def firstTreeEdgeSetRelabel (σ : Equiv.Perm V)
    (S : Finset (ForestPair V)) : Finset (ForestPair V) :=
  S.image (firstTreePairRelabel σ)

theorem firstTreeEdgeSetRelabel_inverse (σ : Equiv.Perm V) (S : Finset (ForestPair V)) :
    firstTreeEdgeSetRelabel σ.symm (firstTreeEdgeSetRelabel σ S) = S := by
  simp only [firstTreeEdgeSetRelabel,Finset.image_image,Function.comp_def,
    firstTreePairRelabel_inverse,Finset.image_id']

/-- Exact graph isomorphism induced by the input permutation. -/
noncomputable def firstTreeEdgeSetRelabelIso (σ : Equiv.Perm V) (S : Finset (ForestPair V)) :
    forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S ≃g
      forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2)
        (firstTreeEdgeSetRelabel σ S) where
  toEquiv := σ
  map_rel_iff' := by
    intro x y
    change (forestEdgeSetGraph _ _ (firstTreeEdgeSetRelabel σ S)).Adj (σ x) (σ y) ↔
      (forestEdgeSetGraph _ _ S).Adj x y
    change s(σ x,σ y) ∈ (forestEdgeSetGraph _ _ (firstTreeEdgeSetRelabel σ S)).edgeSet ↔
      s(x,y) ∈ (forestEdgeSetGraph _ _ S).edgeSet
    rw [← SimpleGraph.mem_edgeFinset,← SimpleGraph.mem_edgeFinset,
      forestEdgeSetGraph_edgeFinset,forestEdgeSetGraph_edgeFinset]
    constructor
    · intro h
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he
      rw [firstTreePairRelabel_endpoints] at heq
      have h := congrArg (Sym2.map σ.symm) heq
      simp only [Sym2.map_mk,Equiv.symm_apply_apply] at h
      exact Finset.mem_image.mpr ⟨f,hf,h⟩
    · intro h
      obtain ⟨e,he,heq⟩ := Finset.mem_image.mp h
      refine Finset.mem_image.mpr ⟨firstTreePairRelabel σ e,
        Finset.mem_image.mpr ⟨e,he,rfl⟩,?_⟩
      rw [firstTreePairRelabel_endpoints,heq]
      rfl

/-- Membership in the Wick spanning-tree carrier is exactly the graph
tree property on a nonempty vertex carrier. -/
theorem firstTree_mem_wickSpanningTrees_iff [Nonempty V] (S : Finset (ForestPair V)) :
    S ∈ wickSpanningTrees ↔
      (forestEdgeSetGraph (fun e : ForestPair V => e.1.1) (fun e => e.1.2) S).IsTree := by
  constructor
  · exact wickSpanningTrees_isTree
  · intro h
    apply Finset.mem_filter.mpr
    refine ⟨(mem_forestEdgeSets _ _ _).mpr h.isAcyclic,?_⟩
    ext x y
    exact iff_of_true (h.connected x y) trivial

/-- The actual finite Wick spanning-tree set is invariant under every
input permutation, including permutations moving its root label. -/
theorem firstTreeEdgeSetRelabel_mem_iff [Nonempty V]
    (σ : Equiv.Perm V) (S : Finset (ForestPair V)) :
    firstTreeEdgeSetRelabel σ S ∈ wickSpanningTrees ↔ S ∈ wickSpanningTrees := by
  rw [firstTree_mem_wickSpanningTrees_iff,firstTree_mem_wickSpanningTrees_iff]
  exact (firstTreeEdgeSetRelabelIso σ S).isTree_iff.symm

/-- Exact change of tree summation variables for arbitrary re-rooting. -/
noncomputable def firstTreeWickRelabelEquiv [Nonempty V] (σ : Equiv.Perm V) :
    {S : Finset (ForestPair V) // S ∈ wickSpanningTrees} ≃
      {S : Finset (ForestPair V) // S ∈ wickSpanningTrees} where
  toFun S := ⟨firstTreeEdgeSetRelabel σ S.val,
    (firstTreeEdgeSetRelabel_mem_iff σ S.val).mpr S.property⟩
  invFun S := ⟨firstTreeEdgeSetRelabel σ.symm S.val,
    (firstTreeEdgeSetRelabel_mem_iff σ.symm S.val).mpr S.property⟩
  left_inv S := Subtype.ext (firstTreeEdgeSetRelabel_inverse σ S.val)
  right_inv S := Subtype.ext (firstTreeEdgeSetRelabel_inverse σ.symm S.val)

end TiltedIsing.Impl.RG
