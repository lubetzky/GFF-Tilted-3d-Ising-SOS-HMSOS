-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSurface

/-!
# Period maps on a lifted pattern component

Face labels and the stabilizer of a connected planar lift, as in
the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]. Patterns retain their orientation labels,
so the definitions also make sense when a quotient has parallel labeled edges.
All triangle adjacency is inherited from the honeycomb.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- A finite partial matching on the quotient, recorded at both triangle
endpoints with its face orientation (Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]; the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
structure TorusPartialMatching (L : AddSubgroup HexCoord) where
  labels : Finset (QuotientHexVertex L × Fin 3)
  unique_label : ∀ v i j, (v,i) ∈ labels → (v,j) ∈ labels → i = j
  paired : ∀ v i, (v,i) ∈ labels → (quotientNeighbor L v i,i) ∈ labels

/-- The triangle support `S(P)` of a quotient partial matching. -/
def TorusPartialMatching.support {L : AddSubgroup HexCoord} (P : TorusPartialMatching L) :
    Set (QuotientHexVertex L) := {v | ∃ i, (v,i) ∈ P.labels}

/-- Containment means that every labeled face of the partial matching occurs
in the plane lift of the full matching. -/
def TorusPartialMatching.ContainedIn {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (M : PeriodicHoneycombMatching L) : Prop :=
  ∀ v i, (quotientHex L v,i) ∈ P.labels → M.val v = i

/-- The full planar lift of the triangle support; no fundamental-domain cut
is imposed (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
def TorusPartialMatching.liftSupport {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) : Set HexVertex := quotientHex L ⁻¹' P.support

/-- A connected component of the planar support, specified by a root triangle
in that support (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]). -/
def TorusPartialMatching.liftComponent {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport) : Set HexVertex :=
  {v | ∃ hv : v ∈ P.liftSupport,
    (honeycomb.induce P.liftSupport).Reachable root ⟨v,hv⟩}

/-- The period stabilizer `H_P` of the specified planar component, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].
This is the stabilizer of the entire component, rather than its chosen root. -/
def TorusPartialMatching.componentStabilizer {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (root : P.liftSupport) : AddSubgroup L where
  carrier := {t | ∀ v, translateHex t.val v ∈ P.liftComponent root ↔
    v ∈ P.liftComponent root}
  zero_mem' := by intro v; simp [translateHex]
  add_mem' := by
    intro t u ht hu v
    have he : translateHex (t+u).val v = translateHex t.val (translateHex u.val v) := by
      ext <;> simp [translateHex] <;> abel
    rw [he, ht, hu]
  neg_mem' := by
    intro t ht v
    have h := ht (translateHex (-t).val v)
    simpa [translateHex] using h.symm

private theorem matchingHeight_difference_black_neighbor {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) (p : HexCoord) (i : Fin 3)
    (hb : M.val (blackVertex p) = N.val (blackVertex p))
    (hw : M.val (whiteVertex (honeycombNeighborCoord p i)) =
      N.val (whiteVertex (honeycombNeighborCoord p i))) :
    matchingHeight M p - matchingHeight N p =
      matchingHeight M (honeycombNeighborCoord p i) -
        matchingHeight N (honeycombNeighborCoord p i) := by
  fin_cases i
  · have hm := matchingHeight_north M (p-(0,1))
    have hn := matchingHeight_north N (p-(0,1))
    change M.val (whiteVertex (p-(0,1))) = N.val (whiteVertex (p-(0,1))) at hw
    change matchingHeight M p - matchingHeight N p =
      matchingHeight M (p-(0,1)) - matchingHeight N (p-(0,1))
    have he : p-(0,1)+(0,1) = p := sub_add_cancel _ _
    rw [he] at hm hn
    simp only [matchingNorthStep, hw] at hm hn
    omega
  · have hm := matchingHeight_east M p
    have hn := matchingHeight_east N p
    simp only [matchingEastStep, hb] at hm hn
    change matchingHeight M p - matchingHeight N p =
      matchingHeight M (p+(1,0)) - matchingHeight N (p+(1,0))
    omega
  · simp [honeycombNeighborCoord]

/-- Face labels at neighboring triangles fix their relative height increments. -/
theorem matchingHeight_difference_of_adj {L : AddSubgroup HexCoord}
    (M N : PeriodicHoneycombMatching L) {v w : HexVertex} (hvw : honeycomb.Adj v w)
    (hv : M.val v = N.val v) (hw : M.val w = N.val w) :
    matchingHeight M v.1 - matchingHeight N v.1 =
      matchingHeight M w.1 - matchingHeight N w.1 := by
  change honeycombForward v w ∨ honeycombForward w v at hvw
  rcases hvw with h | h
  · rcases h with ⟨hv',hw',i,hi⟩
    have he : v = blackVertex v.1 := Prod.ext rfl hv'
    have hf : w = whiteVertex (honeycombNeighborCoord v.1 i) := Prod.ext hi hw'
    rw [he] at hv
    rw [hf] at hw
    simpa only [← hi] using matchingHeight_difference_black_neighbor M N v.1 i hv hw
  · rcases h with ⟨hw',hv',i,hi⟩
    have he : w = blackVertex w.1 := Prod.ext rfl hw'
    have hf : v = whiteVertex (honeycombNeighborCoord w.1 i) := Prod.ext hi hv'
    rw [he] at hw
    rw [hf] at hv
    simpa only [← hi] using (matchingHeight_difference_black_neighbor M N w.1 i hw hv).symm

/-- Once one lift is aligned, the height difference is constant on its whole
connected component. This includes components unbounded in the plane. -/
theorem TorusPartialMatching.height_difference_on_component {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport)
    {v : HexVertex} (hv : v ∈ P.liftComponent root) :
    matchingHeight M root.val.1 - matchingHeight N root.val.1 =
      matchingHeight M v.1 - matchingHeight N v.1 := by
  obtain ⟨hv,⟨walk⟩⟩ := hv
  have hagree (w : P.liftSupport) : M.val w.val = N.val w.val := by
    obtain ⟨i,hi⟩ := w.property
    exact (hM w i hi).trans (hN w i hi).symm
  have hwalk : ∀ (a b : P.liftSupport) (_ : (honeycomb.induce P.liftSupport).Walk a b),
      matchingHeight M a.val.1 - matchingHeight N a.val.1 =
        matchingHeight M b.val.1 - matchingHeight N b.val.1 := by
    intro a b w
    induction w with
    | nil => rfl
    | @cons a b c hab w ih =>
        exact (matchingHeight_difference_of_adj M N hab (hagree a) (hagree b)).trans ih
  exact hwalk _ _ walk

/-- `lem:interface-perturbed-anchored-lifting#period-map-stabilizer`,
the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]: matchings containing a partial matching have the same period
homomorphism on the stabilizer of any one connected planar lift. The proof
does not require connectivity between different lifted components, or even
connectivity of the quotient support. -/
theorem periodMapStabilizer {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (_hP : ((quotientHoneycomb L).induce P.support).Connected)
    (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport) :
    ∀ t : P.componentStabilizer root, matchingPeriodHom M t.val = matchingPeriodHom N t.val := by
  intro t
  have hr : root.val ∈ P.liftComponent root := ⟨root.property, .rfl⟩
  have ht : translateHex t.val.val root.val ∈ P.liftComponent root :=
    (t.property root.val).mpr hr
  have hd := P.height_difference_on_component M N hM hN root ht
  have hm := matchingHeight_translate M t.val.val t.val.property root.val.1
  have hn := matchingHeight_translate N t.val.val t.val.property root.val.1
  change matchingHeight M root.val.1 - matchingHeight N root.val.1 =
    matchingHeight M (root.val.1+t.val.val) - matchingHeight N (root.val.1+t.val.val) at hd
  rw [hm,hn] at hd
  have he : matchingHeight M t.val.val = matchingHeight N t.val.val := by omega
  change (_,_,_) = (_,_,_)
  simp only [he]

end TiltedIsing.Impl.Lozenge

end

/-!
## PeriodMapStabilizer

```lean
theorem periodMapStabilizer {L : AddSubgroup HexCoord}
    (P : TorusPartialMatching L) (_hP : ((quotientHoneycomb L).induce P.support).Connected)
    (M N : PeriodicHoneycombMatching L)
    (hM : P.ContainedIn M) (hN : P.ContainedIn N) (root : P.liftSupport) :
    ∀ t : P.componentStabilizer root, matchingPeriodHom M t.val = matchingPeriodHom N t.val
```

Source: Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]#period-map-stabilizer, the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`].
- Connected partial matching P: `P : TorusPartialMatching L` and `_hP`; its labels are unique at each triangle and paired across the selected honeycomb edge.
- One connected component of its complete planar lift: `root : P.liftSupport` and `P.liftComponent root` in the definition of `componentStabilizer`.
- Two matchings containing P: `M N`, `hM`, and `hN`.
- Stabilizer H_P: `t : P.componentStabilizer root`, defined by invariance of the entire component under translation.
- Equality of their period homomorphisms on H_P: `matchingPeriodHom M t.val = matchingPeriodHom N t.val`.
- Face labels fixing increments is proved by `matchingHeight_difference_of_adj` and `height_difference_on_component`; no path-independence premise is added.
-/
