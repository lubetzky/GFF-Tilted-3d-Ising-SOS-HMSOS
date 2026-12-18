-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ClusterExpansionGraphWeights

/-!
# Decomposition at the component of the marked vertex

The root is `none`. The free vertices outside its component form a distinguished subset.
A graph with that subset is the disjoint sum of an arbitrary graph on the subset and a
preconnected graph on the remaining vertices together with the root.
-/

@[expose] public section

noncomputable section

namespace TiltedIsing.Impl.ClusterExpansion

open SimpleGraph
open scoped BigOperators Classical

variable {P V : Type}

/-- Extend labels on the free vertices by the specified label at the root. -/
def rootLabels (r : P) (x : V → P) : Option V → P := fun o => o.elim r x

@[simp] theorem rootLabels_none (r : P) (x : V → P) : rootLabels r x none = r := rfl
@[simp] theorem rootLabels_some (r : P) (x : V → P) (a : V) :
    rootLabels r x (some a) = x a := rfl

private def outside [Fintype V] [DecidableEq V] (G : SimpleGraph (Option V)) : Finset V :=
  Finset.univ.filter fun a => ¬G.Reachable none (some a)

private theorem mem_outside [Fintype V] [DecidableEq V] (G : SimpleGraph (Option V)) (a : V) :
    a ∈ outside G ↔ ¬G.Reachable none (some a) := by simp [outside]

private def splitVertices [Fintype V] [DecidableEq V] (s : Finset V) : (↥s ⊕ Option ↥sᶜ) ≃ Option V where
  toFun := Sum.elim (fun a => some a.val) (Option.map Subtype.val)
  invFun
    | none => Sum.inr none
    | some a => if h : a ∈ s then Sum.inl ⟨a, h⟩
      else Sum.inr (some ⟨a, Finset.mem_compl.mpr h⟩)
  left_inv := by
    rintro (a | _ | a)
    · simp [a.property]
    · rfl
    · have ha := Finset.mem_compl.mp a.property
      simp [ha]
  right_inv := by
    rintro (_ | a)
    · rfl
    · by_cases ha : a ∈ s <;> simp [ha]

private def rightVertices [Fintype V] [DecidableEq V] (s : Finset V) : Option ↥sᶜ ↪ Option V :=
  Function.Embedding.inr.trans (splitVertices s).toEmbedding

private theorem rightVertices_range [Fintype V] [DecidableEq V] (G : SimpleGraph (Option V)) :
    Set.range (rightVertices (outside G)) = (G.connectedComponentMk none).supp := by
  ext a
  rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
  cases a with
  | none =>
    exact iff_of_true ⟨none, rfl⟩ (Reachable.refl _)
  | some a =>
    constructor
    · rintro ⟨_ | ⟨b, hb⟩, heq⟩
      · cases heq
      · have hab : b = a := Option.some.inj heq
        subst b
        apply Reachable.symm
        by_contra hn
        exact Finset.mem_compl.mp hb ((mem_outside G a).mpr hn)
    · intro ha
      have h : a ∈ (outside G)ᶜ := Finset.mem_compl.mpr (fun hm =>
        (mem_outside G a).mp hm ha.symm)
      exact ⟨some ⟨a, h⟩, rfl⟩

private theorem preconnected_comap_right [Fintype V] [DecidableEq V] (s : Finset V)
    (G : SimpleGraph (Option V)) (hs : outside G = s) :
    (G.comap (rightVertices s)).Preconnected := by
  subst s
  let e := (Embedding.comap (rightVertices (outside G)) G).isoInduceRange
  have hc : (G.induce (Set.range (rightVertices (outside G)))).Preconnected := by
    rw [rightVertices_range]
    exact (G.connectedComponentMk none).connected_toSimpleGraph.preconnected
  exact hc.map e.symm.toHom e.symm.surjective

private def joinGraphs [Fintype V] [DecidableEq V] (s : Finset V)
    (G : SimpleGraph ↥s) (H : SimpleGraph (Option ↥sᶜ)) : SimpleGraph (Option V) :=
  (G ⊕g H).comap (splitVertices s).symm

private def joinGraphsIso [Fintype V] [DecidableEq V] (s : Finset V)
    (G : SimpleGraph ↥s) (H : SimpleGraph (Option ↥sᶜ)) :
    joinGraphs s G H ≃g G ⊕g H :=
  Iso.comap (splitVertices s).symm (G ⊕g H)

private theorem outside_joinGraphs [Fintype V] [DecidableEq V] (s : Finset V)
    (G : SimpleGraph ↥s) (H : SimpleGraph (Option ↥sᶜ)) (hH : H.Preconnected) :
    outside (joinGraphs s G H) = s := by
  ext a
  rw [mem_outside]
  let e := (joinGraphsIso s G H).symm
  have hroot : e (Sum.inr none) = none := rfl
  by_cases ha : a ∈ s
  · have hev : e (Sum.inl ⟨a, ha⟩) = some a := rfl
    rw [← hroot, ← hev, Iso.reachable_iff (φ := e)]
    exact iff_of_true (fun h => not_reachable_sum_inl_inr (G := G) (H := H) _ _ h.symm) ha
  · have hev : e (Sum.inr (some ⟨a, Finset.mem_compl.mpr ha⟩)) = some a := rfl
    rw [← hroot, ← hev, Iso.reachable_iff (φ := e)]
    exact iff_of_false
      (not_not_intro ((hH _ _).map SimpleGraph.Embedding.sumInr.toHom)) ha

private theorem joinGraphs_comap [Fintype V] [DecidableEq V] (s : Finset V)
    (G : SimpleGraph (Option V)) (hs : outside G = s) :
    joinGraphs s (G.comap (fun a : ↥s => some a.val)) (G.comap (rightVertices s)) = G := by
  apply SimpleGraph.ext
  funext a b
  let e := splitVertices s
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  change ((G.comap (fun a : ↥s => some a.val) ⊕g G.comap (rightVertices s)).Adj
    (e.symm (e a)) (e.symm (e b))) = G.Adj (e a) (e b)
  rw [e.symm_apply_apply, e.symm_apply_apply]
  have hcross (u : ↥s) (v : Option ↥sᶜ) : ¬G.Adj (e (Sum.inl u)) (e (Sum.inr v)) := by
    have hu : ¬G.Reachable none (some u.val) := (mem_outside G _).mp (hs ▸ u.property)
    have hv : G.Reachable none (e (Sum.inr v)) := by
      cases v with
      | none => exact Reachable.refl _
      | some v =>
        have hnot : v.val ∉ outside G := hs.symm ▸ Finset.mem_compl.mp v.property
        by_contra hn
        exact hnot ((mem_outside G _).mpr hn)
    exact fun hadj => hu (hv.trans hadj.symm.reachable)
  rcases a with a | a <;> rcases b with b | b
  · rfl
  · simpa only [SimpleGraph.sum_adj] using (eq_false (hcross a b)).symm
  · simpa only [SimpleGraph.sum_adj] using (eq_false (hcross b a ∘ G.adj_symm)).symm
  · rfl

private def markedGraphsEquiv [Fintype V] [DecidableEq V] (s : Finset V) :
    SimpleGraph ↥s × {H : SimpleGraph (Option ↥sᶜ) // H.Preconnected} ≃
      {G : SimpleGraph (Option V) // outside G = s} where
  toFun GH := ⟨joinGraphs s GH.1 GH.2.val, outside_joinGraphs s GH.1 GH.2.val GH.2.property⟩
  invFun G := (G.val.comap (fun a : ↥s => some a.val),
    ⟨G.val.comap (rightVertices s), preconnected_comap_right s G.val G.property⟩)
  left_inv := by
    rintro ⟨G, H⟩
    apply Prod.ext
    · ext a b
      change (G ⊕g H.val).Adj ((splitVertices s).symm ((splitVertices s) (Sum.inl a)))
        ((splitVertices s).symm ((splitVertices s) (Sum.inl b))) ↔ G.Adj a b
      simp
    · apply Subtype.ext
      ext a b
      change (G ⊕g H.val).Adj ((splitVertices s).symm ((splitVertices s) (Sum.inr a)))
        ((splitVertices s).symm ((splitVertices s) (Sum.inr b))) ↔ H.val.Adj a b
      simp
  right_inv G := Subtype.ext (joinGraphs_comap s G.val G.property)

private theorem graphActivity_joinGraphs [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (r : P) (x : V → P) (s : Finset V)
    (G : SimpleGraph ↥s) (H : SimpleGraph (Option ↥sᶜ)) :
    polymerGraphActivity hI (rootLabels r x) (joinGraphs s G H) =
      polymerGraphActivity hI (fun a : ↥s => x a.val) G *
        polymerGraphActivity hI (rootLabels r fun a : ↥sᶜ => x a.val) H := by
  have he : (rootLabels r x ∘ splitVertices s) ∘ joinGraphsIso s G H = rootLabels r x := by
    funext a
    exact congrArg (rootLabels r x) ((splitVertices s).apply_symm_apply a)
  rw [← he, polymerGraphActivity_iso, polymerGraphActivity_sum]
  congr 1
  apply congrArg (fun y => polymerGraphActivity hI y H)
  funext a
  cases a <;> rfl

private theorem sum_markedGraphFiber [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (r : P) (x : V → P) (s : Finset V) :
    (∑ G : {G : SimpleGraph (Option V) // outside G = s},
      polymerGraphActivity hI (rootLabels r x) G.val) =
      (∑ G : SimpleGraph ↥s, polymerGraphActivity hI (fun a : ↥s => x a.val) G) *
        ∑ H : SimpleGraph (Option ↥sᶜ),
          if H.Preconnected then
            polymerGraphActivity hI (rootLabels r fun a : ↥sᶜ => x a.val) H else 0 := by
  classical
  let f := fun G : SimpleGraph ↥s => polymerGraphActivity hI (fun a : ↥s => x a.val) G
  let g := fun H : SimpleGraph (Option ↥sᶜ) =>
    polymerGraphActivity hI (rootLabels r fun a : ↥sᶜ => x a.val) H
  let weight := fun G : {G : SimpleGraph (Option V) // outside G = s} =>
    polymerGraphActivity hI (rootLabels r x) G.val
  change (∑ G, weight G) = (∑ G, f G) * ∑ H, if H.Preconnected then g H else 0
  have hg :
      (∑ H : {H : SimpleGraph (Option ↥sᶜ) // H.Preconnected}, g H.val) =
        ∑ H : SimpleGraph (Option ↥sᶜ), if H.Preconnected then g H else 0 := by
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (by simp) g).symm
  calc
    (∑ G, weight G) =
        ∑ GH : SimpleGraph ↥s × {H : SimpleGraph (Option ↥sᶜ) // H.Preconnected},
          f GH.1 * g GH.2.val := by
      apply Fintype.sum_equiv (markedGraphsEquiv s).symm
      intro G
      obtain ⟨GH, rfl⟩ := (markedGraphsEquiv s).surjective G
      rw [Equiv.symm_apply_apply]
      exact graphActivity_joinGraphs hI r x s GH.1 GH.2.val
    _ = (∑ G, f G) * ∑ H : {H : SimpleGraph (Option ↥sᶜ) // H.Preconnected}, g H.val := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := congrArg ((∑ G, f G) * ·) hg

/-- Fixing the free vertices outside the root component factors the graph-weight sum. -/
theorem sum_polymerGraphActivity_rootComponents [Fintype V] [DecidableEq V] {I : PolymerRel P}
    (hI : HardCore I) (r : P) (x : V → P) :
    (∑ G : SimpleGraph (Option V), polymerGraphActivity hI (rootLabels r x) G) =
      ∑ s : Finset V,
        (∑ G : SimpleGraph ↥s, polymerGraphActivity hI (fun a : ↥s => x a.val) G) *
          ∑ H : SimpleGraph (Option ↥sᶜ),
            if H.Preconnected then
              polymerGraphActivity hI (rootLabels r fun a : ↥sᶜ => x a.val) H else 0 := by
  classical
  let weight := fun G : SimpleGraph (Option V) => polymerGraphActivity hI (rootLabels r x) G
  calc
    (∑ G, weight G) = ∑ s : Finset V, ∑ G : {G // outside G = s}, weight G.val :=
      (Fintype.sum_fiberwise (fun G : SimpleGraph (Option V) => outside G) weight).symm
    _ = _ := Finset.sum_congr rfl fun s _ => sum_markedGraphFiber hI r x s

end TiltedIsing.Impl.ClusterExpansion
