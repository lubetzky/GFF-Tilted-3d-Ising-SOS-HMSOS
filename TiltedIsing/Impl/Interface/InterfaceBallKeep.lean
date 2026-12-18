-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallComponent
public import TiltedIsing.Impl.Interface.InterfaceCarrierFaces
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode
public import TiltedIsing.Impl.Interface.HistoryTriangleSupport
public import TiltedIsing.Impl.Interface.InterfacePerturbedExpandedFootprintsConnectedness

/-! # The retained labels of a ball lie over the ball pattern

`lem:interface-perturbed-anchored-lifting` (the proof of Lemma 3.32 [`lem:interface-perturbed-anchored-lifting`]) and §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]
("Keep only contact terms with `A_X^φ ⊂ W` ... its projection stays in `W` and its contacts are anchored at actual faces").  A contact label `X` of the physical world retained in the window
(`interfacePerturbedRetainClosedContactInWindow`: every face of the reference interface whose lozenge meets the
projected carrier of `X` has both triangles in the ball) has its whole projected carrier inside the ball: the
triangles of the reference tiling cover the plane (`monotoneSurface_isPerfectMatching`), so every triangle of the
projected carrier lies in a reference face of the closure pattern.  The projected carrier is honeycomb-connected
(adjacent faces of the lifted carrier have adjacent projected triangles), hence lies, up to one period, in the
connected lifted component of the ball pattern (`ballPattern_connected_subset`).
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-! ### The reference tiling covers every triangle -/

/-- **Every triangle lies in a plaquette of a monotone reference surface** (`monotoneSurface_isPerfectMatching`,
§2 [`sec:tetris`]): for a periodic reference `φ` there is a cube `c` and a direction `i` with `φ c` occupied,
`φ (c + e_i)` vacant, and `v` one of the two triangles of the projected plaquette. -/
theorem interfaceReference_triangle_cover {n Θ₁ Θ₂ : ℕ+} (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (v : HexVertex) :
    ∃ (c : Cube) (i : Fin 3), φ.1 c = true ∧ φ.1 (c + TiltedIsing.unitVec i) = false ∧
      (v = (plaquetteEdge c i).1 ∨ v = (plaquetteEdge c i).2) := by
  have hm := periodicReference_monotone3 φ hφ
  have hends : ∀ i : Fin 3, HasFiberEnds i φ.1 := fun i =>
    hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1 φ.2.choose_spec i
  obtain ⟨-, hperf⟩ := monotoneSurface_isPerfectMatching φ.1 hm hends
  obtain ⟨e, ⟨he, hv⟩, -⟩ := hperf.2 v
  obtain ⟨q, rfl⟩ := he
  exact ⟨q.1.1, q.1.2, q.2.1, q.2.2, hv⟩

theorem plaquetteEdge_add (c t : Cube) (i : Fin 3) :
    (plaquetteEdge (c + t) i).1 = translateHex (diagProj t) (plaquetteEdge c i).1 ∧
    (plaquetteEdge (c + t) i).2 = translateHex (diagProj t) (plaquetteEdge c i).2 := by
  rcases c with ⟨a, b, d⟩
  rcases t with ⟨a', b', d'⟩
  fin_cases i <;> refine ⟨?_, ?_⟩ <;>
    simp [plaquetteEdge, translateHex, blackVertex, whiteVertex, diagProj, Prod.ext_iff] <;> omega

/-! ### The projected carrier is honeycomb-connected -/

/-- Adjacent plaquettes of the cubic lattice have honeycomb-adjacent projected triangles (the proof of the
private `interfacePlaquetteAdj_projectionCross`, the proof of Proposition 3.30 [`prop:interface-perturbed-expanded-footprints`]). -/
theorem plaquetteAdj_projectionCross (b b' : Bond) (hqr : TiltedIsing.PlaquetteAdj b b') :
    ∃ x ∈ projectedPlaquetteTriangles b, ∃ y ∈ projectedPlaquetteTriangles b', honeycomb.Adj x y := by
  obtain ⟨hneq, c, i, j, hij, hq, hr⟩ := hqr
  have hk : ∃ k : Fin 4, b = interfaceSquareEdgeBond c i j k := by
    rcases hq with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  have hl : ∃ l : Fin 4, b' = interfaceSquareEdgeBond c i j l := by
    rcases hr with h | h | h | h
    · exact ⟨0, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨1, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨2, by simpa [interfaceSquareEdgeBond] using h⟩
    · exact ⟨3, by simpa [interfaceSquareEdgeBond] using h⟩
  obtain ⟨k, hk⟩ := hk
  obtain ⟨l, hl⟩ := hl
  have hkl : k ≠ l := by
    intro he
    apply hneq
    rw [hk, hl, he]
  obtain ⟨x, hx, y, hy, hxy⟩ := interfaceSquareEdgeTriangles_cross c i j hij k l hkl
  exact ⟨x, by simpa [hk] using hx, y, by simpa [hl] using hy, hxy⟩

theorem ballRtg_symm {V : Type*} (G : SimpleGraph V) {S : Set V} {a b : V}
    (h : Relation.ReflTransGen (BallAdj G S) a b) : Relation.ReflTransGen (BallAdj G S) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hbc.2.2.symm⟩ ih

/-- **The projection of a connected lifted carrier is honeycomb-connected** (§3.3.6 [`sec:interface-perturbed-projected-history`]): any two
triangles of `interfaceConnectedCarrierProjection` are joined by a chain of adjacent triangles of it. -/
theorem interfaceConnectedCarrierProjection_connected (S : InterfaceMatchingSector)
    (N : Finset (InterfaceCylinderPlaquette S)) (root : InterfaceCylinderLiftRoot S N) :
    ∀ a ∈ interfaceConnectedCarrierProjection S N root,
      ∀ b ∈ interfaceConnectedCarrierProjection S N root,
        Relation.ReflTransGen (BallAdj honeycomb (interfaceConnectedCarrierProjection S N root)) a b := by
  set Q := interfaceConnectedCarrierProjection S N root with hQ
  have hmemQ : ∀ b ∈ interfaceConnectedCarrierLift S N root, ∀ x ∈ projectedPlaquetteTriangles b,
      x ∈ Q := fun b hb x hx => ⟨b, hb, hx⟩
  -- the two triangles of one plaquette are adjacent
  have hone : ∀ b ∈ interfaceConnectedCarrierLift S N root, ∀ x ∈ projectedPlaquetteTriangles b,
      ∀ y ∈ projectedPlaquetteTriangles b, Relation.ReflTransGen (BallAdj honeycomb Q) x y := by
    intro b hb x hx y hy
    have hx' : x = (plaquetteEdge b.1 b.2).1 ∨ x = (plaquetteEdge b.1 b.2).2 := by
      simpa [projectedPlaquetteTriangles] using hx
    have hy' : y = (plaquetteEdge b.1 b.2).1 ∨ y = (plaquetteEdge b.1 b.2).2 := by
      simpa [projectedPlaquetteTriangles] using hy
    have hadj := plaquetteEdge_adj b.1 b.2
    have m1 : (plaquetteEdge b.1 b.2).1 ∈ Q := hmemQ b hb _ (by simp [projectedPlaquetteTriangles])
    have m2 : (plaquetteEdge b.1 b.2).2 ∈ Q := hmemQ b hb _ (by simp [projectedPlaquetteTriangles])
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨m1, m2, hadj⟩
    · exact Relation.ReflTransGen.single ⟨m2, m1, hadj.symm⟩
    · exact Relation.ReflTransGen.refl
  have hroot : ∀ b, Relation.ReflTransGen (interfaceCylinderLiftGraph S N).Adj root.val b →
      b ∈ interfaceConnectedCarrierLift S N root ∧ ∀ x ∈ projectedPlaquetteTriangles b,
        Relation.ReflTransGen (BallAdj honeycomb Q)
          (plaquetteEdge root.val.1 root.val.2).1 x := by
    intro b hb
    induction hb with
    | refl =>
        have hr : root.val ∈ interfaceConnectedCarrierLift S N root :=
          ⟨root.2, SimpleGraph.Reachable.refl _⟩
        exact ⟨hr, fun x hx => hone root.val hr _ (by simp [projectedPlaquetteTriangles]) x hx⟩
    | @tail b b' hbb hadj ih =>
        obtain ⟨hbL, hbx⟩ := ih
        have hb'L : b' ∈ interfaceConnectedCarrierLift S N root :=
          ⟨hadj.2.1, hbL.2.trans (SimpleGraph.Adj.reachable hadj)⟩
        refine ⟨hb'L, fun x hx => ?_⟩
        obtain ⟨y, hy, z, hz, hyz⟩ := plaquetteAdj_projectionCross b b' hadj.2.2.2
        refine ((hbx y hy).tail ⟨hmemQ b hbL y hy, hmemQ b' hb'L z hz, hyz⟩).trans (hone b' hb'L z hz x hx)
  have hall : ∀ a ∈ Q, Relation.ReflTransGen (BallAdj honeycomb Q)
      (plaquetteEdge root.val.1 root.val.2).1 a := by
    rintro a ⟨b, hb, ha⟩
    exact (hroot b ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hb.2)).2 a ha
  intro a ha b hb
  exact (ballRtg_symm honeycomb (hall a ha)).trans (hall b hb)

end
end TiltedIsing.Impl.Interface
