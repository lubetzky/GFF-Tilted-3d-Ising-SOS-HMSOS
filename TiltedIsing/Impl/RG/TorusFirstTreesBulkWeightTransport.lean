-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstTreesLocalSpatialWeight
public import TiltedIsing.Impl.RG.TorusFirstTreesBulkOutputChart
import Mathlib.Tactic

/-! # Exact spatial weights in a common finite output chart -/

public section
open Classical Filter
open scoped Topology

namespace TiltedIsing.Impl.RG
open Lozenge

set_option backward.isDefEq.respectTransparency false in
/-- An injective relabelling of a support preserves its quotient tree
length when it preserves the position of each vertex. -/
theorem torusFirstTrees_quotientTreeLength_image {X Y : Type*} [DecidableEq Y]
    (Γ : AddSubgroup HexCoord) (pos : Y → HexCoord ⧸ Γ) (S : Finset X)
    (f : X → Y) (hf : Set.InjOn f (S : Set X)) :
    torusFirstTreesQuotientTreeLength Γ pos (S.image f) =
      torusFirstTreesQuotientTreeLength Γ (pos ∘ f) S := by
  let e : ↥S ≃ ↥(S.image f) :=
    Equiv.ofBijective
      (fun x : ↥S => ⟨f x.val, Finset.mem_image_of_mem _ x.property⟩) (by
        refine ⟨?_,?_⟩
        · intro x y h
          exact Subtype.ext (hf x.property y.property
            (congrArg (fun t : ↥(S.image f) => t.val) h))
        · intro y
          obtain ⟨x,hx,he⟩ := Finset.mem_image.mp y.property
          exact ⟨⟨x,hx⟩,Subtype.ext he⟩)
  have hcost (G : SimpleGraph ↥S) :
      torusFirstTreesQuotientTreeCost Γ pos (S.image f) (G.map e.toEmbedding) =
        torusFirstTreesQuotientTreeCost Γ (pos ∘ f) S G := by
    unfold torusFirstTreesQuotientTreeCost
    have hedge : ((G.edgeFinset.map e.toEmbedding.sym2Map : Finset (Sym2 ↥(S.image f))) :
        Set (Sym2 ↥(S.image f))) = (G.map e.toEmbedding).edgeSet := by
      rw [Finset.coe_map, SimpleGraph.coe_edgeFinset]
      exact (SimpleGraph.edgeSet_map e.toEmbedding G).symm
    have hs {B : Finset (Sym2 ↥(S.image f))}
        (hb : (B : Set (Sym2 ↥(S.image f))) = (G.map e.toEmbedding).edgeSet) :
        ∑ a ∈ B, Sym2.lift ⟨fun v w : ↥(S.image f) =>
          torusFirstTreesQuotientEdgeCost Γ (pos v.val) (pos w.val),
          fun v w => torusFirstTrees_quotientEdgeCost_comm Γ (pos v.val) (pos w.val)⟩ a =
        ∑ a ∈ G.edgeFinset, Sym2.lift ⟨fun v w : ↥S =>
          torusFirstTreesQuotientEdgeCost Γ ((pos ∘ f) v.val) ((pos ∘ f) w.val),
          fun v w => torusFirstTrees_quotientEdgeCost_comm Γ ((pos ∘ f) v.val) ((pos ∘ f) w.val)⟩ a := by
      have hB : B = G.edgeFinset.map e.toEmbedding.sym2Map :=
        Finset.coe_injective (hb.trans hedge.symm)
      rw [hB, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro a _
      induction a using Sym2.inductionOn with
      | hf x y => rfl
    apply hs
    exact @SimpleGraph.coe_edgeFinset _ (G.map e.toEmbedding)
      (@SimpleGraph.fintypeEdgeSet _ (G.map e.toEmbedding) _ (fun _ _ => Classical.propDecidable _))
  unfold torusFirstTreesQuotientTreeLength
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨G,hG,rfl⟩
    have hmap : (G.map e.symm.toEmbedding).map e.toEmbedding = G := by
      rw [SimpleGraph.map_map]
      have he' : ((e.toEmbedding : ↥S → ↥(S.image f)) ∘ e.symm.toEmbedding) = id := by
        funext x
        exact e.apply_symm_apply x
      rw [he',SimpleGraph.map_id]
    refine ⟨G.map e.symm.toEmbedding,(SimpleGraph.Iso.map e.symm G).isTree_iff.mp hG,?_⟩
    rw [← hcost,hmap]
  · rintro ⟨G,hG,rfl⟩
    exact ⟨G.map e.toEmbedding,(SimpleGraph.Iso.map e G).isTree_iff.mp hG,(hcost G).symm⟩

/-- The physical displacement in the chart is an isometric reflection
of the planar coordinate displacement. -/
private theorem bulkOutput_distance {d : ℕ} (site : Fin d → HexCoord)
    (i j : Fin (2*d)) :
    momentumNorm
      (((torusFirstTreesBulkOutput site i).1-(torusFirstTreesBulkOutput site j).1).1,
       ((torusFirstTreesBulkOutput site i).1-(torusFirstTreesBulkOutput site j).1).2) =
    momentumNorm
      (((firstTreeOutputCoordinate site i)-(firstTreeOutputCoordinate site j)).1,
       ((firstTreeOutputCoordinate site i)-(firstTreeOutputCoordinate site j)).2) := by
  let x := firstTreeOutputCoordinate site i
  let y := firstTreeOutputCoordinate site j
  unfold momentumNorm
  congr 1
  unfold torusFirstTreesBulkOutput torusFirstTreesPlanarChartOutput torusFirstStepModeCoordinates
  change (((-x.1 - -y.1 : ℤ) : ℝ) ^ 2 + ((-(-x.2) - -(-y.2) : ℤ) : ℝ) ^ 2) =
    (((x.1-y.1 : ℤ) : ℝ) ^ 2 + ((x.2-y.2 : ℤ) : ℝ) ^ 2)
  push_cast
  ring

private theorem quotientTreeLength_congr_pos {X : Type*}
    (Γ : AddSubgroup HexCoord) (pos₁ pos₂ : X → HexCoord ⧸ Γ) (U : Finset X)
    (h : ∀ i ∈ U, ∀ j ∈ U,
      torusFirstTreesQuotientEdgeCost Γ (pos₁ i) (pos₁ j) =
        torusFirstTreesQuotientEdgeCost Γ (pos₂ i) (pos₂ j)) :
    torusFirstTreesQuotientTreeLength Γ pos₁ U =
      torusFirstTreesQuotientTreeLength Γ pos₂ U := by
  have hcost (G : SimpleGraph ↥U) :
      torusFirstTreesQuotientTreeCost Γ pos₁ U G =
        torusFirstTreesQuotientTreeCost Γ pos₂ U G := by
    unfold torusFirstTreesQuotientTreeCost
    apply Finset.sum_congr rfl
    intro a _
    induction a using Sym2.inductionOn with
    | hf i j => exact h i.val i.property j.val j.property
  unfold torusFirstTreesQuotientTreeLength
  apply congrArg sInf
  ext r
  simp only [Set.mem_setOf_eq,hcost]

/-- Quotient and planar tree lengths are eventually equal on each fixed
ordered output window. Equality is on the actual quotient support. -/
theorem torusFirstTrees_bulkOutput_weight_eventually
    (T : FirstStepTorusFamily) {d : ℕ} (site : Fin d → HexCoord)
    (labels : Fin (2*d) → FieldOccurrence)
    (hlabels : Function.Injective labels)
    (hpos : ∀ j, (labels j).2 = firstTreeOutputCoordinate site j)
    (U : Finset (Fin (2*d))) :
    ∀ᶠ n : ℕ in atTop,
      Set.InjOn (quotientHex (T.lattice n) ∘ torusFirstTreesBulkOutput site)
        (U : Set (Fin (2*d))) →
      torusFirstTreesQuotientTreeLength (T.lattice n) Prod.fst
        (U.image (quotientHex (T.lattice n) ∘ torusFirstTreesBulkOutput site)) =
      anchoredTreeLength (U.image labels) := by
  let p := torusFirstTreesBulkOutput site
  have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ U, ∀ j ∈ U,
      torusFirstTreesQuotientEdgeCost (T.lattice n) (↑(p i).1) (↑(p j).1) =
        torusFirstTreesQuotientEdgeCost (T.lattice n) (↑(labels i).2) (↑(labels j).2) := by
    apply U.eventually_all.mpr
    intro i hi
    apply U.eventually_all.mpr
    intro j hj
    filter_upwards [torusFirstTrees_eventually_distance_eq T ((p i).1-(p j).1),
      torusFirstTrees_eventually_distance_eq T ((labels i).2-(labels j).2)] with n h₁ h₂
    unfold torusFirstTreesQuotientEdgeCost
    rw [← QuotientAddGroup.mk_sub,← QuotientAddGroup.mk_sub,h₁,h₂,hpos,hpos]
    exact congrArg (fun v : ℝ => Real.sqrt (1+v)) (bulkOutput_distance site i j)
  have hp : ∀ᶠ n : ℕ in atTop,
      torusFirstTreesQuotientTreeLength (T.lattice n)
        (fun j => (↑(p j).1 : HexCoord ⧸ T.lattice n)) U =
      torusFirstTreesQuotientTreeLength (T.lattice n)
        (fun j => (↑(labels j).2 : HexCoord ⧸ T.lattice n)) U := by
    filter_upwards [he] with n hn
    exact quotientTreeLength_congr_pos (T.lattice n) _ _ U hn
  have hw := torusFirstTrees_eventually_chartTreeLength_eq T (U.image labels)
  filter_upwards [hp,hw] with n hn hlen
  intro hproj
  let Γ := T.lattice n
  let q : Fin (2*d) → QuotientHexVertex Γ := quotientHex Γ ∘ p
  have hq : Set.InjOn q (U : Set (Fin (2*d))) := hproj
  have himage := torusFirstTrees_quotientTreeLength_image Γ
    (Y := QuotientHexVertex Γ) Prod.fst U q hq
  have hlabels' := torusFirstTrees_quotientTreeLength_image Γ
    (fun x : FieldOccurrence => (↑x.2 : HexCoord ⧸ Γ)) U labels hlabels.injOn
  change torusFirstTreesQuotientTreeLength Γ Prod.fst (U.image q) = _
  rw [himage]
  change torusFirstTreesQuotientTreeLength Γ (fun j => ↑(p j).1) U = _
  rw [hn]
  exact hlabels'.symm.trans hlen

end TiltedIsing.Impl.RG
