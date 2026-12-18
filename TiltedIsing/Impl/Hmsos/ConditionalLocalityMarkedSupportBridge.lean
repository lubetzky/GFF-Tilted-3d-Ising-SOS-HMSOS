-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityBadCase
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityMarkedCopyComponents

/-! # Projecting marked overlap graphs to support geometry

The switching carrier retains the full marked defect at each copy-tagged vertex.  The geometric
bad-case theorem uses only copy tags and quotient supports, so this module records the projection
and support-union identities needed to connect those carriers (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical

/-- Forget the internal state mark while retaining the independent-copy label. -/
def hmsosMarkedCopyVertexToSupport {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (v : HmsosMarkedCopyVertex φ) : HmsosTwoCopyDefect n Θ₁ Θ₂ :=
  (v.1, v.2.support)

/-- Marked incompatibility is exactly support overlap or quotient star-adjacency. -/
theorem hmsosPeriodicMarkedDefectsCompatible_iff_not_supportTouch
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (d e : HmsosPeriodicMarkedDefect φ) :
    hmsosPeriodicMarkedDefectsCompatible d e ↔
      ¬ hmsosTwoCopySupportsTouch d.support e.support := by
  classical
  simp [hmsosPeriodicMarkedDefectsCompatible, hmsosTwoCopySupportsTouch]

/-- On vertices with different copy tags, marked-graph adjacency is the source support-graph
adjacency. The `v ≠ w` condition remains explicit because marks are not identified by their
supports outside an occupied gas family. -/
theorem hmsosMarkedCopyOverlapGraph_adj_iff_supportTouch
    {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (v w : HmsosMarkedCopyVertex φ) :
    (hmsosMarkedCopyOverlapGraph φ).Adj v w ↔
      v ≠ w ∧ hmsosTwoCopySupportsTouch v.2.support w.2.support := by
  simp [hmsosMarkedCopyOverlapGraph,
    hmsosPeriodicMarkedDefectsCompatible_iff_not_supportTouch]

/-- The projected present set forgets each mark but keeps both occurrences and copy tags. -/
noncomputable def hmsosMarkedCopySupportPresent {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ)) :
    Finset (HmsosTwoCopyDefect n Θ₁ Θ₂) :=
  (hmsosMarkedCopyPresent F G).image hmsosMarkedCopyVertexToSupport

/-- Projecting the marked present set is the union of the two support families, with copy labels
retained. -/
theorem hmsosMarkedCopySupportPresent_eq
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ)) :
    hmsosMarkedCopySupportPresent F G =
      (F.image fun d => ((0 : Fin 2), d.support)) ∪
        (G.image fun d => ((1 : Fin 2), d.support)) := by
  classical
  unfold hmsosMarkedCopySupportPresent hmsosMarkedCopyPresent
  rw [Finset.image_union, Finset.image_image, Finset.image_image]
  rfl

/-- The support union of the projected marked present set is exactly the union of the two
sampled support families. -/
theorem hmsosMarkedCopySupportPresent_unionSupport
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ)) :
    (hmsosMarkedCopySupportPresent F G).biUnion Prod.snd =
      F.biUnion (fun d => d.support) ∪ G.biUnion (fun d => d.support) := by
  classical
  rw [hmsosMarkedCopySupportPresent_eq]
  rw [Finset.union_biUnion, Finset.image_biUnion, Finset.image_biUnion]

/-- A present tagged marked defect projects to the corresponding tagged support. -/
theorem hmsosMarkedCopySupportPresent_mem_of_mem
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {v : HmsosMarkedCopyVertex φ} (hv : v ∈ hmsosMarkedCopyPresent F G) :
    hmsosMarkedCopyVertexToSupport v ∈ hmsosMarkedCopySupportPresent F G := by
  unfold hmsosMarkedCopySupportPresent
  exact Finset.mem_image.mpr ⟨v, hv, rfl⟩

/-- Every tagged support in the projected present set comes from a present marked occurrence. -/
theorem hmsosMarkedCopySupportPresent_exists
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {d : HmsosTwoCopyDefect n Θ₁ Θ₂}
    (hd : d ∈ hmsosMarkedCopySupportPresent F G) :
    ∃ v ∈ hmsosMarkedCopyPresent F G, hmsosMarkedCopyVertexToSupport v = d := by
  unfold hmsosMarkedCopySupportPresent at hd
  exact Finset.mem_image.mp hd

/-- Within each compatible sample, no two distinct marks can share a support. Therefore the
projection to copy-tagged supports is injective on the actual present set. -/
theorem hmsosMarkedCopyVertexToSupport_injective_on_present
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    {v w : HmsosMarkedCopyVertex φ}
    (hv : v ∈ hmsosMarkedCopyPresent F G)
    (hw : w ∈ hmsosMarkedCopyPresent F G)
    (hvw : hmsosMarkedCopyVertexToSupport v = hmsosMarkedCopyVertexToSupport w) :
    v = w := by
  classical
  rcases v with ⟨i, d⟩
  rcases w with ⟨j, e⟩
  change ((i, d).1, d.support) = ((j, e).1, e.support) at hvw
  have htag : i = j := congrArg Prod.fst hvw
  have hsupp : d.support = e.support := congrArg Prod.snd hvw
  subst j
  have hde : d = e := by
    by_contra hne
    have hnot : ¬ hmsosPeriodicMarkedDefectsCompatible d e := by
      intro hcompat
      have hself : hmsosPeriodicMarkedDefectsCompatible d d := by
        intro x hx y hy hadj
        exact hcompat x hx y (by simpa [hsupp] using hy) hadj
      exact hmsosPeriodicMarkedDefect_not_compatible_self φ d hself
    fin_cases i
    · have hdF : d ∈ F := by simpa [hmsosMarkedCopyPresent] using hv
      have heF : e ∈ F := by simpa [hmsosMarkedCopyPresent] using hw
      exact hnot (hF hdF heF hne)
    · have hdG : d ∈ G := by simpa [hmsosMarkedCopyPresent] using hv
      have heG : e ∈ G := by simpa [hmsosMarkedCopyPresent] using hw
      exact hnot (hG hdG heG hne)
  subst e
  rfl

/-- The graph on occupied copy-tagged marks is isomorphic to the source graph on occupied
copy-tagged supports. The compatible-family hypotheses ensure the support projection is
one-to-one within each sample. -/
noncomputable def hmsosMarkedCopySupportGraphIso
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible) :
    ((hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)).induce
      (hmsosMarkedCopyPresent F G : Set (HmsosMarkedCopyVertex φ))) ≃g
    hmsosTwoCopyOverlapGraph (hmsosMarkedCopySupportPresent F G) := by
  classical
  let P := hmsosMarkedCopyPresent F G
  let S := hmsosMarkedCopySupportPresent F G
  let f : {v : HmsosMarkedCopyVertex φ // v ∈ P} ≃
      {v : HmsosTwoCopyDefect n Θ₁ Θ₂ // v ∈ S} :=
    Equiv.ofBijective
      (fun v => ⟨hmsosMarkedCopyVertexToSupport v.1,
        Finset.mem_image.mpr ⟨v.1, v.2, rfl⟩⟩)
      ⟨by
        intro v w hvw
        apply Subtype.ext
        apply hmsosMarkedCopyVertexToSupport_injective_on_present F G hF hG v.2 w.2
        exact congrArg Subtype.val hvw,
        by
          intro v
          obtain ⟨w, hw, hproj⟩ := Finset.mem_image.mp v.2
          refine ⟨⟨w, hw⟩, ?_⟩
          apply Subtype.ext
          exact hproj⟩
  refine { toEquiv := f, map_rel_iff' := ?_ }
  intro a b
  simp only [SimpleGraph.induce_adj, hmsosTwoCopyOverlapGraph,
    hmsosMarkedCopyPresentGraph]
  change ((f a).1 ≠ (f b).1 ∧
      hmsosTwoCopySupportsTouch (f a).1.2 (f b).1.2) ↔
    (a.1 ≠ b.1 ∧ a.1 ∈ P ∧ b.1 ∈ P ∧
      ¬ hmsosPeriodicMarkedDefectsCompatible a.1.2 b.1.2)
  constructor
  · rintro ⟨hne, htouch⟩
    refine ⟨?_, a.2, b.2, ?_⟩
    · intro heq
      exact hne (congrArg Subtype.val (congrArg f (Subtype.ext heq)))
    · intro hcompatible
      exact (hmsosPeriodicMarkedDefectsCompatible_iff_not_supportTouch φ
        a.1.2 b.1.2).mp hcompatible htouch
  · rintro ⟨hne, -, -, hnot⟩
    refine ⟨?_, ?_⟩
    · intro heq
      exact hne (congrArg Subtype.val (f.injective (Subtype.ext heq)))
    · have htouch : hmsosTwoCopySupportsTouch a.1.2.support b.1.2.support := by
        by_contra hnotTouch
        exact hnot ((hmsosPeriodicMarkedDefectsCompatible_iff_not_supportTouch φ
          a.1.2 b.1.2).2 hnotTouch)
      simpa [f, hmsosMarkedCopyVertexToSupport] using htouch

private theorem hmsosMarkedCopyReachable_induce
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {a b : HmsosMarkedCopyVertex φ}
    (ha : a ∈ hmsosMarkedCopyPresent F G)
    (hreach : (hmsosMarkedCopyPresentGraph φ
      (hmsosMarkedCopyPresent F G)).Reachable a b) :
    ∃ hb : b ∈ hmsosMarkedCopyPresent F G,
      ((hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G)).induce
        (hmsosMarkedCopyPresent F G : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
  rcases hreach with ⟨p⟩
  induction p with
  | nil => exact ⟨ha, .rfl⟩
  | @cons a b c hab p ih =>
    have hb : b ∈ hmsosMarkedCopyPresent F G := hab.2.2.1
    obtain ⟨hc, hpath⟩ := ih hb
    have hstep : ((hmsosMarkedCopyPresentGraph φ
        (hmsosMarkedCopyPresent F G)).induce
          (hmsosMarkedCopyPresent F G : Set _)).Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
      rw [SimpleGraph.induce_adj]
      exact hab
    exact ⟨hc, hstep.reachable.trans hpath⟩

private theorem hmsosMarkedCopyReachable_base_of_induce
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    {a b : HmsosMarkedCopyVertex φ}
    {ha : a ∈ hmsosMarkedCopyPresent F G}
    {hb : b ∈ hmsosMarkedCopyPresent F G}
    (hreach : ((hmsosMarkedCopyPresentGraph φ
      (hmsosMarkedCopyPresent F G)).induce
        (hmsosMarkedCopyPresent F G : Set _)).Reachable ⟨a, ha⟩ ⟨b, hb⟩) :
    (hmsosMarkedCopyPresentGraph φ
      (hmsosMarkedCopyPresent F G)).Reachable a b := by
  let f : (hmsosMarkedCopyPresentGraph φ
      (hmsosMarkedCopyPresent F G)).induce
        (hmsosMarkedCopyPresent F G : Set _) →g
      hmsosMarkedCopyPresentGraph φ (hmsosMarkedCopyPresent F G) := {
    toFun := Subtype.val
    map_rel' := by intro x y h; exact h }
  exact hreach.map f

/-- The copy-tagged marked component and the source support component contain the same
geometric vertices after forgetting marks. This is the carrier bridge for applying the bad-case
geometry to components of the actual marked gas. -/
theorem hmsosMarkedCopyComponent_mem_iff_supportBoundaryComponent_mem
    {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicFootprintReference n Θ₁ Θ₂}
    (F G : Finset (HmsosPeriodicMarkedDefect φ))
    (hF : (F : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (hG : (G : Set (HmsosPeriodicMarkedDefect φ)).Pairwise
      hmsosPeriodicMarkedDefectsCompatible)
    (root : {v : HmsosMarkedCopyVertex φ //
      v ∈ hmsosMarkedCopyPresent F G})
    {v : HmsosMarkedCopyVertex φ} (hv : v ∈ hmsosMarkedCopyPresent F G) :
    v ∈ hmsosMarkedCopyComponent φ (hmsosMarkedCopyPresent F G) root ↔
      hmsosMarkedCopyVertexToSupport v ∈
        hmsosBoundaryComponent (hmsosMarkedCopySupportPresent F G)
          ⟨hmsosMarkedCopyVertexToSupport root.1,
            Finset.mem_image.mpr ⟨root.1, root.2, rfl⟩⟩ := by
  classical
  let P := hmsosMarkedCopyPresent F G
  let S := hmsosMarkedCopySupportPresent F G
  let e := hmsosMarkedCopySupportGraphIso F G hF hG
  let root' : {w : HmsosTwoCopyDefect n Θ₁ Θ₂ // w ∈ S} :=
    ⟨hmsosMarkedCopyVertexToSupport root.1,
      Finset.mem_image.mpr ⟨root.1, root.2, rfl⟩⟩
  have he_root : e ⟨root.1, root.2⟩ = root' := by
    apply Subtype.ext
    rfl
  constructor
  · intro hvComp
    simp only [hmsosMarkedCopyComponent, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach] at hvComp
    obtain ⟨q, hqmem, hval⟩ := hvComp
    rcases hqmem with ⟨_, hqreach⟩
    have ⟨_, hreachInduce⟩ := hmsosMarkedCopyReachable_induce F G root.2 hqreach
    have hreachSupport := hreachInduce.map e.toHom
    have htarget : e q =
        ⟨hmsosMarkedCopyVertexToSupport v,
          Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩ := by
      apply Subtype.ext
      change hmsosMarkedCopyVertexToSupport q.1 =
        hmsosMarkedCopyVertexToSupport v
      exact congrArg hmsosMarkedCopyVertexToSupport hval
    simp only [hmsosBoundaryComponent, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    have hreachSupport' :
        (hmsosTwoCopyOverlapGraph S).Reachable root' (e q) := by
      rw [← he_root]
      exact hreachSupport
    exact ⟨e q, hreachSupport', congrArg Subtype.val htarget⟩
  · intro hvComp
    simp only [hmsosBoundaryComponent, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and] at hvComp
    obtain ⟨q, hqreach, hqval⟩ := hvComp
    have hqEq : q = e ⟨v, hv⟩ := by
      apply Subtype.ext
      exact hqval
    subst q
    have hreachInduce := hqreach.map e.symm.toHom
    have hrootInduce :
        ((hmsosMarkedCopyPresentGraph φ P).induce (P : Set _)).Reachable
          ⟨root.1, root.2⟩ ⟨v, hv⟩ := by
      change ((hmsosMarkedCopyPresentGraph φ P).induce (P : Set _)).Reachable
        (e.symm root') (e.symm (e ⟨v, hv⟩)) at hreachInduce
      rw [← he_root] at hreachInduce
      simpa only [RelIso.symm_apply_apply] using hreachInduce
    have hreachBase := hmsosMarkedCopyReachable_base_of_induce F G hrootInduce
    simp only [hmsosMarkedCopyComponent, Finset.mem_image, Finset.mem_filter,
      Finset.mem_attach]
    exact ⟨⟨v, hv⟩, ⟨True.intro, hreachBase⟩, rfl⟩

end TiltedIsing.Impl.Hmsos

end
