-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPlanarCompatibility

/-! # Connected candidate supports in one embedded chart

See the proof of Lemma 4.10 [`lem:periodic-locality`]: paths in a periodic candidate lift cannot leave the
selected finite support through its unchanged embedded collar. The
connectedness predicate is the actual one used by the periodic coefficient.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
local instance planarCandidateSiteEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- A star-neighbor of a chart support, if in its full periodic lift,
is already in the finite support. -/
theorem EmbeddedSupportChart.star_mem_support {Q : FiniteTransverseQuotient}
    {S : Finset Square} (hS : EmbeddedSupportChart Q S) {x y : Square}
    (hx : x ∈ S) (hy : QuotientAddGroup.mk (s := Q.periods) y ∈
      (QuotientAddGroup.mk (s := Q.periods)) '' (S : Set Square))
    (hxy : SqStarAdj x y) : y ∈ S := by
  have hyN : y ∈ nbhd1 (S : Set Square) :=
    nbhd1_of_eq_or_star S hx (Or.inr (show sqStarGraph.Adj _ _ from hxy).symm)
  exact (hS.mem_image_iff hyN).mp hy

/-- A walk in the full periodic support starting in the selected chart
has every endpoint in that chart and gives a path inside the support. -/
theorem EmbeddedSupportChart.periodicWalk_internal {n Θ₁ Θ₂ : ℕ+}
    {S : Finset Square}
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    {a b : periodicSupportLift
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))}
    (p : (sqStarGraph.induce (periodicSupportLift
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))))).Walk a b)
    (ha : a.val ∈ S) :
    b.val ∈ S ∧ Relation.ReflTransGen
      (fun x y : Square => x ∈ S ∧ y ∈ S ∧ SqStarAdj x y) a.val b.val := by
  induction p with
  | nil => exact ⟨ha, .refl⟩
  | @cons a b c hab p ih =>
    have hbimage : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) b.val ∈
        (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)) '' (S : Set Square) := by
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp b.property
      exact ⟨x,hx,he⟩
    have hb := hS.star_mem_support ha hbimage hab
    obtain ⟨hc, hp⟩ := ih hb
    exact ⟨hc, (Relation.ReflTransGen.single ⟨ha,hb,hab⟩).trans hp⟩

/-- The periodic connectedness clause implies planar connectedness of the
unique lifted support, using paths inside that support throughout. -/
theorem isPlanarDefectSupport_of_periodicSupportConnected {n Θ₁ Θ₂ : ℕ+}
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S)
    (hc : PeriodicSupportConnected
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂)))) :
    IsPlanarDefectSupport S := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x,hx⟩ := hc.1
    obtain ⟨y,hy,_⟩ := Finset.mem_image.mp hx
    exact ⟨y,hy⟩
  · intro a b ha hb
    let a' : periodicSupportLift
        (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :=
      ⟨a, Finset.mem_image.mpr ⟨a,ha,rfl⟩⟩
    let b' : periodicSupportLift
        (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) :=
      ⟨b, Finset.mem_image.mpr ⟨b,hb,rfl⟩⟩
    obtain ⟨c,hcb,⟨p⟩⟩ := hc.2 a' b'
    obtain ⟨hcmem,hpath⟩ := hS.periodicWalk_internal p ha
    have he : c.val = b := hS.injOn_support hcmem hb hcb
    simpa only [he, a', Finset.mem_coe] using hpath

/-- Every planar connected support projects to a connected periodic
candidate. The path is translated by one common physical period so it
starts at the prescribed lift, rather than joining ambient vertices. -/
theorem periodicSupportConnected_image_of_planar {n Θ₁ Θ₂ : ℕ+}
    (S : Finset Square) (hS : IsPlanarDefectSupport S) :
    PeriodicSupportConnected
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) := by
  let D := S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))
  refine ⟨?_, ?_⟩
  · obtain ⟨x,hx⟩ := hS.1
    exact ⟨QuotientAddGroup.mk x, Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩
  · intro a b
    obtain ⟨u,hu,heua⟩ := Finset.mem_image.mp a.property
    obtain ⟨v,hv,hevb⟩ := Finset.mem_image.mp b.property
    let t : Square := a.val-u
    have ht : QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) t = 0 := by
      change QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (a.val-u) = 0
      rw [QuotientAddGroup.mk_sub, heua, sub_self]
    let f : (sqStarGraph.induce (S : Set Square)) →g
        (sqStarGraph.induce (periodicSupportLift D)) :=
      { toFun := fun x => ⟨x.val+t, by
          change QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (x.val+t) ∈ D
          rw [QuotientAddGroup.mk_add, ht, add_zero]
          exact Finset.mem_image.mpr ⟨x.val,x.property,rfl⟩⟩
        map_rel' := by
          intro x y hxy
          change SqStarAdj (x.val+t) (y.val+t)
          change SqStarAdj x.val y.val at hxy
          constructor
          · exact fun he => hxy.1 (add_right_cancel he)
          · simpa only [Prod.fst_add, Prod.snd_add, add_sub_add_right_eq_sub] using hxy.2 }
    have hwalk {x y : Square}
        (p : Relation.ReflTransGen
          (fun x y : Square => x ∈ S ∧ y ∈ S ∧ SqStarAdj x y) x y) :
        ∀ (hx : x ∈ S) (hy : y ∈ S), Nonempty
          ((sqStarGraph.induce (periodicSupportLift D)).Walk (f ⟨x,hx⟩) (f ⟨y,hy⟩)) := by
      induction p with
      | refl => intro hx hy; exact ⟨.nil⟩
      | @tail y z p hyz ih =>
        intro hx hz
        obtain ⟨w⟩ := ih hx hyz.1
        exact ⟨w.append (.cons (f.map_adj (show (sqStarGraph.induce (S : Set Square)).Adj
          ⟨y,hyz.1⟩ ⟨z,hz⟩ from hyz.2.2)) .nil)⟩
    have hstart : f ⟨u,hu⟩ = a := by
      apply Subtype.ext
      change u+(a.val-u) = a.val
      abel
    refine ⟨f ⟨v,hv⟩, ?_, ?_⟩
    · change QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂) (v+t) = _
      rw [QuotientAddGroup.mk_add, ht, add_zero]
      exact hevb
    · rw [← hstart]
      exact hwalk (hS.2 hu hv) hu hv

/-- The actual support-connectedness tests used in the planar and periodic
coefficient definitions are equivalent on an embedded chart. -/
theorem periodicSupportConnected_image_iff {n Θ₁ Θ₂ : ℕ+}
    (S : Finset Square)
    (hS : EmbeddedSupportChart (periodicFootprintQuotient n Θ₁ Θ₂) S) :
    PeriodicSupportConnected
      (S.image (QuotientAddGroup.mk (s := transverseLattice n Θ₁ Θ₂))) ↔
      IsPlanarDefectSupport S :=
  ⟨isPlanarDefectSupport_of_periodicSupportConnected S hS,
    periodicSupportConnected_image_of_planar S⟩

end
end TiltedIsing.Impl.RG

