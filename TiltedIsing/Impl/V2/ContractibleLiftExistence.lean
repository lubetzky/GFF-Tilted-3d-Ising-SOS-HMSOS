-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.TorusFirstStepImageMI2Fibre
public import TiltedIsing.Impl.RG.TorusFirstStepPatternSystole
import TiltedIsing.Impl.Interface.InterfacePlanarLift

/-! # Contractible torus patterns lifted through a prescribed triangle -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Interface

/-- A contractible torus pattern lifts through any preimage of a support triangle
(§1 [`sec:intro`]; the proof of Theorem 2 [`thm:rg-typical`]). -/
theorem rgTorusPattern_exists_planarLift_at_of_contractible {T : RGTorusShape} :
    ∀ (P : RGTorusPattern T), ¬ rgTorusPatternNoncontractible P →
      ∀ v ∈ rgTorusPatternSupport P,
        ∀ v' : HexVertex, quotientHex (rgPeriodLattice T.basis) v' = v →
          ∃ Q : RGPlanarPattern, torusFirstStepPlanarPatternProjection T Q = some P ∧
            v' ∈ rgPlanarPatternSupport Q.1 := by
  classical
  intro P hP v hv v' hv'
  let L := rgPeriodLattice T.basis
  let π := quotientHex L
  let S : Set (QuotientHexVertex L) := ↑(rgTorusPatternSupport P)
  let C := planarComponent L S v'
  have hroot : v' ∈ planarPreimage L S := by
    change quotientHex L v' ∈ S
    rw [hv']
    exact hv
  have hrootC : v' ∈ C := self_mem_planarComponent hroot
  have hpre {x : HexVertex} (hx : x ∈ C) : π x ∈ S :=
    mem_planarPreimage_of_mem_planarComponent hx
  have hstep {x y : HexVertex} (hx : x ∈ C) (hy : π y ∈ S) (hxy : honeycomb.Adj x y) :
      y ∈ C :=
    ⟨hroot, hx.2.tail ⟨hpre hx, hy, hxy⟩⟩
  have hreach (x : C) : (honeycomb.induce C).Reachable ⟨v', hrootC⟩ x := by
    obtain ⟨x, hx⟩ := x
    have hpath := hx.2
    induction hpath with
    | refl => exact SimpleGraph.Reachable.rfl
    | @tail a b ha hab ih =>
      exact (ih ⟨hroot, ha⟩).trans
        (SimpleGraph.Adj.reachable (G := honeycomb.induce C) hab.2.2)
  let embed : honeycomb.induce C →g honeycomb.induce (planarPreimage L S) :=
    { toFun := fun x => ⟨x, hpre x.property⟩
      map_rel' := fun h => h }
  have hinj : Set.InjOn π C := by
    intro x hx y hy hxy
    by_contra hne
    have hp := (hreach ⟨x, hx⟩).symm.trans (hreach ⟨y, hy⟩)
    exact hP ⟨embed ⟨x, hx⟩, embed ⟨y, hy⟩, fun h => hne (congrArg Subtype.val h),
      hxy, hp.map embed⟩
  have himage : π '' C = S := by
    apply quotientHex_image_planarComponent _ hroot
    intro a ha b hb
    have h := P.2.2.2.preconnected ⟨a, ha⟩ ⟨b, hb⟩
    rw [SimpleGraph.reachable_eq_reflTransGen] at h
    exact Relation.ReflTransGen.lift Subtype.val
      (fun x y hxy => ⟨x.property, y.property, hxy⟩) _ _ h
  let E : Set (HexVertex × HexVertex) := {e |
    e.1 ∈ C ∧ e.2 ∈ C ∧ honeycomb.Adj e.1 e.2 ∧ e.1.2 = true ∧ rgPlanarEdgeOrbit T e ∈ P.1}
  have hedge {e : RGTorusEdgeOrbit T} (he : e ∈ P.1) :
      ∃ f ∈ E, rgPlanarEdgeOrbit T f = e := by
    have hbS : e.1.val ∈ S :=
      Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩
    have hwS : rgTorusEdgeWhiteEndpoint e ∈ S :=
      Finset.mem_biUnion.mpr ⟨e, he, by simp [rgTorusEdgeOrbitSupport]⟩
    obtain ⟨b, hb, hbq⟩ := (Set.mem_image _ _ _).mp (himage ▸ hbS)
    have hblack : b.2 = true := (congrArg Prod.snd hbq).trans e.1.property
    obtain ⟨p, c⟩ := b
    change c = true at hblack
    subst c
    let b := blackVertex p
    let w := lozengeNeighbor b e.2
    have hadj : honeycomb.Adj b w :=
      (honeycomb_adj_black_iff p _).mpr ⟨e.2, rfl⟩
    have hwq : π w = rgTorusEdgeWhiteEndpoint e := by
      change quotientHex L (lozengeNeighbor b e.2) = quotientNeighbor L e.1.val e.2
      rw [← quotientNeighbor_mk]
      exact congrArg (fun u => quotientNeighbor L u e.2) hbq
    have hproj : rgPlanarEdgeOrbit T (b, w) = e := by
      apply Prod.ext
      · apply Subtype.ext
        exact hbq
      · exact edgeOrientation_blackNeighbor p e.2
    exact ⟨(b, w), ⟨hb, hstep hb (hwq.symm ▸ hwS) hadj, hadj, rfl, hproj.symm ▸ he⟩, hproj⟩
  let F : LozengePattern := ⟨E, fun _ he => he.2.2.1, by
    intro e he f hf hshare
    have hes : rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T e) = {π e.1, π e.2} :=
      torusFirstTrees_projectedEdge_support T e he.2.2.1
    have hfs : rgTorusEdgeOrbitSupport (rgPlanarEdgeOrbit T f) = {π f.1, π f.2} :=
      torusFirstTrees_projectedEdge_support T f hf.2.2.1
    have horbit : rgPlanarEdgeOrbit T e = rgPlanarEdgeOrbit T f := by
      by_contra hne
      have hd := P.2.2.1 _ he.2.2.2.2 _ hf.2.2.2.2 hne
      rw [hes, hfs, Finset.disjoint_left] at hd
      rcases hshare with h | h | h | h
      · exact hd (a := π e.1) (by simp) (by simp [h])
      · exact hd (a := π e.1) (by simp) (by simp [h])
      · exact hd (a := π e.2) (by simp) (by simp [h])
      · exact hd (a := π e.2) (by simp) (by simp [h])
    have hb : e.1 = f.1 := by
      apply hinj he.1 hf.1
      simpa only [rgPlanarEdgeOrbit, he.2.2.2.1, hf.2.2.2.1, ite_true] using
        congrArg (fun z : RGTorusEdgeOrbit T => z.1.val) horbit
    have hi : edgeOrientation e.1 e.2 = edgeOrientation f.1 f.2 := congrArg Prod.snd horbit
    refine Prod.ext hb ?_
    rw [← lozengeNeighbor_edgeOrientation he.2.2.1, hi, hb,
      lozengeNeighbor_edgeOrientation hf.2.2.1]⟩
  have hsupp : rgPlanarPatternSupport F = C := by
    ext x
    constructor
    · rintro ⟨e, he, rfl | rfl⟩
      · exact he.1
      · exact he.2.1
    · intro hx
      obtain ⟨e, he, hmem⟩ := Finset.mem_biUnion.mp (hpre hx)
      obtain ⟨f, hf, hproj⟩ := hedge he
      rw [← hproj, torusFirstTrees_projectedEdge_support T f hf.2.2.1] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      exact ⟨f, hf, hmem.imp (fun h => hinj hf.1 hx h.symm) (fun h => hinj hf.2.1 hx h.symm)⟩
  have hfin : C.Finite := planarComponent_finite_of_injOn (Finset.finite_toSet _) hinj
  let Q : RGPlanarPattern := ⟨F, (hfin.prod hfin).subset (fun _ he => ⟨he.1, he.2.1⟩),
    fun _ he => he.2.2.2.1, by
      rw [hsupp]
      exact
        { preconnected := fun x y => (hreach x).symm.trans (hreach y)
          nonempty := ⟨⟨v', hrootC⟩⟩ }⟩
  have hi : Set.InjOn π (rgPlanarPatternSupportFinset Q : Set HexVertex) := by
    rwa [rgPlanarPatternSupportFinset_coe, hsupp]
  refine ⟨Q, (torusFirstStepPlanarPatternProjection_eq_some_iff T Q P).mpr ⟨hi, ?_⟩,
    hsupp.symm ▸ hrootC⟩
  apply Subtype.ext
  rw [torusFirstStep_projectPlanarPattern_edges]
  ext e
  simp only [Finset.mem_image, rgPlanarPatternEdges, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨f, hf, hproj⟩ => hproj ▸ hf.2.2.2.2, hedge⟩

end TiltedIsing.Impl.RG
