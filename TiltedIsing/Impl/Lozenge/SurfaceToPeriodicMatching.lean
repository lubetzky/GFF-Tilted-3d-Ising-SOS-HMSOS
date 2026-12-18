-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusMatching
public import TiltedIsing.Impl.Lozenge.Projection
public import TiltedIsing.Impl.Tetris.Sorting

/-!
# Recovering a periodic honeycomb matching from a stepped surface

The reverse surface-to-tiling map used by `prop:history-rooting#unique-lift-bijection`,
§6.2.3 [`sec:hmsos-rooting`]. A monotone stepped surface gives a perfect set of
projected plaquettes; translation invariance of that set makes the matching descend to the
quotient honeycomb.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Translate a honeycomb edge by a triangular-lattice vector. -/
def translateSurfaceEdge (t : HexCoord) (e : HexVertex × HexVertex) :
    HexVertex × HexVertex :=
  (translateHex t e.1, translateHex t e.2)

/-- The unique surface edge incident to a triangle. -/
noncomputable def surfaceEdgeAt (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) : HexVertex × HexVertex :=
  Classical.choose (hS.2 v)

theorem surfaceEdgeAt_spec (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) :
    surfaceEdgeAt S hS v ∈ S ∧
      (v = (surfaceEdgeAt S hS v).1 ∨ v = (surfaceEdgeAt S hS v).2) :=
  (Classical.choose_spec (hS.2 v)).1

/-- The other endpoint of the unique surface edge incident to a triangle. -/
def surfaceOtherEndpoint (v : HexVertex) (e : HexVertex × HexVertex) : HexVertex :=
  if v = e.1 then e.2 else e.1

theorem surfaceOtherEndpoint_is_endpoint {v : HexVertex} (e : HexVertex × HexVertex)
    (hv : v = e.1 ∨ v = e.2) :
    surfaceOtherEndpoint v e = e.1 ∨ surfaceOtherEndpoint v e = e.2 := by
  rcases hv with hv | hv
  · simp [surfaceOtherEndpoint, hv]
  · simp [surfaceOtherEndpoint, hv]

theorem surfaceOtherEndpoint_adj {v : HexVertex} (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) (hv : v = e.1 ∨ v = e.2) :
    honeycomb.Adj v (surfaceOtherEndpoint v e) := by
  rcases hv with hv | hv
  · simp [surfaceOtherEndpoint, hv, he]
  · have hneq : e.2 ≠ e.1 := by
      intro heq
      have he' : e.1 = e.2 := heq.symm
      rw [he'] at he
      exact honeycomb.loopless.1 e.2 he
    simp [surfaceOtherEndpoint, hv, hneq, he.symm]

theorem surfaceOtherEndpoint_involution {v : HexVertex} (e : HexVertex × HexVertex)
    (hv : v = e.1 ∨ v = e.2) :
    surfaceOtherEndpoint (surfaceOtherEndpoint v e) e = v := by
  rcases hv with hv | hv
  · simp [surfaceOtherEndpoint, hv]
  · simp [surfaceOtherEndpoint, hv]

theorem surfaceOtherEndpoint_orientation {v : HexVertex} (e : HexVertex × HexVertex)
    (he : honeycomb.Adj e.1 e.2) (hv : v = e.1 ∨ v = e.2) :
    edgeOrientation v (surfaceOtherEndpoint v e) = edgeOrientation e.1 e.2 := by
  rcases hv with hv | hv
  · simp [surfaceOtherEndpoint, hv]
  · subst v
    have hneq : e.2 ≠ e.1 := by
      intro heq
      have he' : e.1 = e.2 := heq.symm
      rw [he'] at he
      exact honeycomb.loopless.1 e.2 he
    simpa [surfaceOtherEndpoint, hneq] using (edgeOrientation_symm he).symm

noncomputable def surfaceMate (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) : HexVertex :=
  surfaceOtherEndpoint v (surfaceEdgeAt S hS v)

theorem surfaceMate_adj (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) :
    honeycomb.Adj v (surfaceMate S hS v) := by
  exact surfaceOtherEndpoint_adj (surfaceEdgeAt S hS v)
    (hS.1 _ (surfaceEdgeAt_spec S hS v).1) (surfaceEdgeAt_spec S hS v).2

theorem surfaceMate_orientation (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) :
    edgeOrientation v (surfaceMate S hS v) =
      edgeOrientation (surfaceEdgeAt S hS v).1 (surfaceEdgeAt S hS v).2 := by
  exact surfaceOtherEndpoint_orientation (surfaceEdgeAt S hS v)
    (hS.1 _ (surfaceEdgeAt_spec S hS v).1) (surfaceEdgeAt_spec S hS v).2

theorem surfaceMate_is_involution (S : Set (HexVertex × HexVertex))
    (hS : IsPerfectHoneycombMatching S) (v : HexVertex) :
    surfaceMate S hS (surfaceMate S hS v) = v := by
  let e := surfaceEdgeAt S hS v
  let w := surfaceMate S hS v
  have hv := (surfaceEdgeAt_spec S hS v).2
  have hw : w = e.1 ∨ w = e.2 := by
    exact surfaceOtherEndpoint_is_endpoint e hv
  have heAtW : surfaceEdgeAt S hS w = e := by
    exact ((Classical.choose_spec (hS.2 w)).2 e
      ⟨(surfaceEdgeAt_spec S hS v).1, hw⟩).symm
  change surfaceOtherEndpoint w (surfaceEdgeAt S hS w) = v
  rw [heAtW]
  exact surfaceOtherEndpoint_involution e hv

theorem lozengeNeighbor_translateHex (t : HexCoord) (v : HexVertex) (i : Fin 3) :
    lozengeNeighbor (translateHex t v) i = translateHex t (lozengeNeighbor v i) := by
  rcases t with ⟨tx, ty⟩
  rcases v with ⟨⟨vx, vy⟩, b⟩
  cases b <;> fin_cases i <;>
    simp [lozengeNeighbor, translateHex, honeycombNeighborCoord,
      honeycombWhiteNeighborCoord, blackVertex, whiteVertex] <;> abel

theorem lozengeNeighbor_injective (v : HexVertex) :
    Function.Injective (lozengeNeighbor v) := by
  rcases v with ⟨⟨x, y⟩, b⟩
  cases b <;> intro i j hij <;> fin_cases i <;> fin_cases j <;>
    simp [lozengeNeighbor, honeycombNeighborCoord,
      honeycombWhiteNeighborCoord, blackVertex, whiteVertex] at hij ⊢ <;> omega

private theorem honeycombNeighborCoord_translate (p t : HexCoord) (i : Fin 3) :
    honeycombNeighborCoord (p + t) i = honeycombNeighborCoord p i + t := by
  fin_cases i <;> ext <;> simp [honeycombNeighborCoord, Prod.add_def] <;> abel

theorem translateHex_injective (t : HexCoord) : Function.Injective (translateHex t) := by
  intro v w h
  have hxy : v.1 + t = w.1 + t := by
    simpa [translateHex] using congrArg Prod.fst h
  have hcolor : v.2 = w.2 := by
    simpa [translateHex] using congrArg Prod.snd h
  exact Prod.ext (add_right_cancel hxy) hcolor

theorem surfaceOtherEndpoint_translate (t : HexCoord) (v : HexVertex)
    (e : HexVertex × HexVertex) (hv : v = e.1 ∨ v = e.2) :
    surfaceOtherEndpoint (translateHex t v) (translateSurfaceEdge t e) =
      translateHex t (surfaceOtherEndpoint v e) := by
  by_cases hve : v = e.1
  · simp [surfaceOtherEndpoint, translateSurfaceEdge, hve]
  · have hve' : v = e.2 := hv.resolve_left hve
    have hneq : e.2 ≠ e.1 := by
      intro heq
      exact hve (hve'.trans heq)
    have hneqT : translateHex t e.2 ≠ translateHex t e.1 :=
      fun heq => hneq (translateHex_injective t heq)
    simp [surfaceOtherEndpoint, translateSurfaceEdge, hve, hve', hneq, hneqT]

theorem edgeOrientation_translateSurfaceEdge (t : HexCoord)
    (v w : HexVertex) :
    edgeOrientation (translateHex t v) (translateHex t w) = edgeOrientation v w := by
  rcases v with ⟨p, bv⟩
  rcases w with ⟨q, bw⟩
  rcases t with ⟨tx, ty⟩
  cases bv <;>
    simp [edgeOrientation, translateHex, honeycombNeighborCoord_translate,
      add_right_cancel_iff]

/-- A translation-invariant perfect surface matching descends to the honeycomb quotient. -/
noncomputable def periodicMatchingOfSurface (L : AddSubgroup HexCoord)
    (S : Set (HexVertex × HexVertex)) (hS : IsPerfectHoneycombMatching S)
    (hperiod : ∀ t ∈ L, ∀ e, e ∈ S ↔ translateSurfaceEdge t e ∈ S) :
    PeriodicHoneycombMatching L := by
  classical
  refine ⟨fun v => edgeOrientation v (surfaceMate S hS v), ?_, ?_⟩
  · intro v w h
    obtain ⟨hcoord, hcolor⟩ := (quotientHex_eq_iff L v w).mp h
    let t : HexCoord := w.1 - v.1
    have ht : t ∈ L := by
      change w.1 - v.1 ∈ L
      have hneg : -(v.1 - w.1) ∈ L := L.neg_mem hcoord
      convert hneg using 1 <;> ext <;> simp [Prod.sub_def] <;> ring
    have hvw : translateHex t v = w := by
      have hxy : v.1 + t = w.1 := by
        dsimp [t]
        calc
          v.1 + (w.1 - v.1) = (w.1 - v.1) + v.1 := add_comm _ _
          _ = w.1 := sub_add_cancel _ _
      apply Prod.ext
      · exact hxy
      · exact hcolor
    let e := surfaceEdgeAt S hS v
    let et := translateSurfaceEdge t e
    have het : et ∈ S := (hperiod t ht e).mp (surfaceEdgeAt_spec S hS v).1
    have hinc : w = et.1 ∨ w = et.2 := by
      rw [← hvw]
      dsimp [et, translateSurfaceEdge]
      rcases (surfaceEdgeAt_spec S hS v).2 with hv | hv
      · exact Or.inl (congrArg (translateHex t) hv)
      · exact Or.inr (congrArg (translateHex t) hv)
    have heq : surfaceEdgeAt S hS w = et := by
      exact ((Classical.choose_spec (hS.2 w)).2 et ⟨het, hinc⟩).symm
    have hmate : surfaceMate S hS w = translateHex t (surfaceMate S hS v) := by
      change surfaceOtherEndpoint w (surfaceEdgeAt S hS w) = _
      rw [heq, ← hvw]
      exact surfaceOtherEndpoint_translate t v e (surfaceEdgeAt_spec S hS v).2
    change edgeOrientation v (surfaceMate S hS v) =
      edgeOrientation w (surfaceMate S hS w)
    calc
      _ = edgeOrientation (translateHex t v) (translateHex t (surfaceMate S hS v)) :=
        (edgeOrientation_translateSurfaceEdge t v (surfaceMate S hS v)).symm
      _ = _ := by rw [hvw, ← hmate]
  · intro v
    have hmate := surfaceMate_is_involution S hS v
    have hAdj := surfaceMate_adj S hS v
    have hneighbor := lozengeNeighbor_eq_of_adj v (surfaceMate S hS v) hAdj
    change edgeOrientation
      (lozengeNeighbor v (edgeOrientation v (surfaceMate S hS v)))
      (surfaceMate S hS (lozengeNeighbor v (edgeOrientation v (surfaceMate S hS v)))) = _
    rw [hneighbor, hmate]
    exact edgeOrientation_symm hAdj.symm

/-- Every monotone surface with occupied and vacant ends projects to an actual perfect
honeycomb matching, and a translation-invariant plaquette set makes that matching periodic.
The geometric input is the surface-to-matching theorem
`monotoneSurface_isPerfectMatching` (§6.2.3 [`sec:hmsos-rooting`]). -/
noncomputable def periodicMatchingOfMonotoneSurface (L : AddSubgroup HexCoord)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (hends : ∀ i : Fin 3, HasFiberEnds i σ)
    (hperiod : ∀ t ∈ L, ∀ e,
      e ∈ surfacePlaquetteImage σ ↔
        translateSurfaceEdge t e ∈ surfacePlaquetteImage σ) :
    PeriodicHoneycombMatching L :=
  periodicMatchingOfSurface L (surfacePlaquetteImage σ)
    (monotoneSurface_isPerfectMatching σ hσ hends).2 hperiod

/-!
### Statement

`periodicMatchingOfMonotoneSurface`:

```lean
noncomputable def periodicMatchingOfMonotoneSurface (L : AddSubgroup HexCoord)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : Monotone3 σ)
    (hends : ∀ i : Fin 3, HasFiberEnds i σ)
    (hperiod : ∀ t ∈ L, ∀ e,
      e ∈ surfacePlaquetteImage σ ↔
        translateSurfaceEdge t e ∈ surfacePlaquetteImage σ) :
    PeriodicHoneycombMatching L
```

- Period lattice: `L` indexes the honeycomb quotient.
- A monotone stepped surface: `σ` and `hσ` provide its occupied and vacant side.
- Ends in all three cube directions: `hends` is the geometric condition used by
  `monotoneSurface_isPerfectMatching`.
- Translation invariance: `hperiod` makes the projected plaquette edges descend to the quotient.
- Quotient tiling: the result is the periodic matching carrier, whose `.descend` is a
  `HoneycombTorusMatching L`.

This is the reverse geometric carrier map used by the source proof at §6.2.3 [`sec:hmsos-rooting`]. The target
source node also needs the T₁ output of an arbitrary physical height to satisfy these conditions;
that physical-preimage inverse remains a separate step.
-/

end TiltedIsing.Impl.Lozenge

end
