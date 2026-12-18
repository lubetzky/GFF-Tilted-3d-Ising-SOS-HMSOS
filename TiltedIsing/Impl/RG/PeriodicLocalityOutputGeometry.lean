-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputData

/-! # Connectedness of the actual planar output lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]: the chosen finite output is a connected partial
matching in the planar reference. Its paths stay in its triangle support.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge SimpleGraph
noncomputable section

/-- The cyclic physical rotation preserves actual honeycomb adjacency. -/
theorem sortingRotateHex_adj {u v : HexVertex} (h : honeycomb.Adj u v) :
    honeycomb.Adj (sortingRotateHex u) (sortingRotateHex v) := by
  rcases u with ⟨p,c⟩
  cases c
  · obtain ⟨i,rfl⟩ := (honeycomb_adj_white_iff p v).mp h
    change honeycomb.Adj (whiteVertex _) (blackVertex _)
    apply (honeycomb_adj_white_iff _ _).mpr
    refine ⟨footprintSortAxis i,?_⟩
    fin_cases i <;> ext <;> simp [sortingRotateHex,whiteVertex,blackVertex,
      honeycombWhiteNeighborCoord,footprintSortAxis] <;> omega
  · obtain ⟨i,rfl⟩ := (honeycomb_adj_black_iff p v).mp h
    change honeycomb.Adj (blackVertex _) (whiteVertex _)
    apply (honeycomb_adj_black_iff _ _).mpr
    refine ⟨footprintSortAxis i,?_⟩
    fin_cases i <;> ext <;> simp [sortingRotateHex,whiteVertex,blackVertex,
      honeycombNeighborCoord,footprintSortAxis] <;> omega

/-- Triangle support commutes with applying an injective vertex map to
both ordered endpoints. -/
theorem triangleSupport_image_endpoints (f : HexVertex → HexVertex)
    (T : Finset (HexVertex × HexVertex)) :
    triangleSupport (T.image (fun e => (f e.1,f e.2))) = (triangleSupport T).image f := by
  classical
  ext v
  constructor
  · intro hv
    obtain ⟨e,he,hve⟩ := (mem_triangleSupport_iff _ _).mp hv
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    rcases hve with rfl | rfl
    · exact Finset.mem_image.mpr ⟨a.1,(mem_triangleSupport_iff _ _).mpr ⟨a,ha,Or.inl rfl⟩,rfl⟩
    · exact Finset.mem_image.mpr ⟨a.2,(mem_triangleSupport_iff _ _).mpr ⟨a,ha,Or.inr rfl⟩,rfl⟩
  · intro hv
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨a,ha,hua⟩ := (mem_triangleSupport_iff _ _).mp hu
    exact (mem_triangleSupport_iff _ _).mpr
      ⟨_,Finset.mem_image.mpr ⟨a,ha,rfl⟩,hua.elim (fun h => Or.inl (congrArg f h))
        (fun h => Or.inr (congrArg f h))⟩

/-- A finite connected honeycomb support remains connected under any
adjacency-preserving vertex map, using its actual image support. -/
theorem connected_support_image (V : Finset HexVertex)
    (hV : (honeycomb.induce (V : Set HexVertex)).Connected)
    (f : HexVertex → HexVertex) (hf : ∀ u v, honeycomb.Adj u v → honeycomb.Adj (f u) (f v)) :
    (honeycomb.induce ((V.image f) : Set HexVertex)).Connected := by
  classical
  let g : (honeycomb.induce (V : Set HexVertex)) →g
      (honeycomb.induce ((V.image f) : Set HexVertex)) :=
    { toFun := fun v => ⟨f v.val,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩
      map_rel' := fun h => hf _ _ h }
  apply hV.map g
  intro v
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp v.property
  exact ⟨⟨u,hu⟩,Subtype.ext he⟩

/-- The constructed sorting-coordinate output is the connected planar
lift of the source torus pattern. -/
theorem LocalityOutputChart.pattern_connected {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂} {P : Finset (PeriodicTile n Θ₁ Θ₂)}
    (c : LocalityOutputChart φ P)
    (hP : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    (honeycomb.induce (triangleSupport c.pattern : Set HexVertex)).Connected := by
  have hc := physicalOutputLift_connected φ P c.occurs c.center c.radius c.period
    c.diameter c.center_mem hP
  change (honeycomb.induce (triangleSupport ((physicalOutputLift φ P c.center (c.radius+1)).image
    (fun e => sortingRotateEdge (sortingRotateEdge e))) : Set HexVertex)).Connected
  have he : (fun e : HexVertex × HexVertex => sortingRotateEdge (sortingRotateEdge e)) =
      (fun e => (sortingRotateHex (sortingRotateHex e.1),sortingRotateHex (sortingRotateHex e.2))) := rfl
  rw [he]
  rw [triangleSupport_image_endpoints (fun v => sortingRotateHex (sortingRotateHex v))
    (physicalOutputLift φ P c.center (c.radius+1))]
  exact connected_support_image _ hc _ (fun _ _ h => sortingRotateHex_adj (sortingRotateHex_adj h))

end
end TiltedIsing.Impl.RG

