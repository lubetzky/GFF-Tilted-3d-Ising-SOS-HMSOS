-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityOutputLift

/-! # Connectivity of the finite output lift

See the proof of Lemma 4.10 [`lem:periodic-locality`]. Adjacency in the quotient reflects in the common
centroid ball. Thus paths in the quotient pattern lift to paths inside
its actual finite planar representative.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge SimpleGraph
noncomputable section
local instance outputConnectedQuotientEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Classical.decEq _

/-- Every indexed planar neighbor is an actual honeycomb neighbor. -/
theorem honeycomb_adj_lozengeNeighbor (u : HexVertex) (i : Fin 3) :
    honeycomb.Adj u (lozengeNeighbor u i) := by
  rcases u with ⟨p,c⟩
  cases c
  · exact (honeycomb_adj_white_iff p _).mpr ⟨i,rfl⟩
  · exact (honeycomb_adj_black_iff p _).mpr ⟨i,rfl⟩

/-- No spurious seam adjacency occurs between triangles in the common
small ball. The extra unit is the length of one honeycomb step. -/
theorem honeycomb_adj_iff_quotient_of_centerBall {n Θ₁ Θ₂ : ℕ+}
    (center : DiagonalPoint) (r : ℝ) (hr : 6*(r+1) < (n : ℕ))
    (u v : HexVertex)
    (hu : periodDistance true (triangleCenter u) center ≤ r)
    (hv : periodDistance true (triangleCenter v) center ≤ r) :
    honeycomb.Adj u v ↔ (quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).Adj
      (quotientHex (diagonalLattice n Θ₁ Θ₂) u)
      (quotientHex (diagonalLattice n Θ₁ Θ₂) v) := by
  constructor
  · intro h
    exact ⟨edgeOrientation u v, by
      rw [quotientNeighbor_mk,lozengeNeighbor_eq_of_adj u v h]⟩
  · rintro ⟨i,hi⟩
    rw [quotientNeighbor_mk] at hi
    have hstep := honeycomb_triangleCenter_step (honeycomb_adj_lozengeNeighbor u i)
    have hn : periodDistance true (triangleCenter (lozengeNeighbor u i)) center ≤ r+1 := by
      have ht := periodDistance_diagonal_triangle (triangleCenter (lozengeNeighbor u i))
        (triangleCenter u) center
      linarith
    have he := quotientHex_injOn_centerBall center (r+1) hr
      (show periodDistance true (triangleCenter v) center ≤ r+1 by linarith) hn hi
    rw [he]
    exact honeycomb_adj_lozengeNeighbor u i

/-- Connected quotient supports lift to connected supports in the common
centroid ball. The induced-graph isomorphism uses only paths inside V. -/
theorem centerBall_support_connected {n Θ₁ Θ₂ : ℕ+}
    (V : Finset HexVertex) (center : DiagonalPoint) (r : ℝ)
    (hr : 6*(r+1) < (n : ℕ))
    (hV : ∀ v ∈ V, periodDistance true (triangleCenter v) center ≤ r)
    (hconn : ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
      ((V.image (quotientHex (diagonalLattice n Θ₁ Θ₂))) : Set _)).Connected) :
    (honeycomb.induce (V : Set HexVertex)).Connected := by
  classical
  let f : V → (V.image (quotientHex (diagonalLattice n Θ₁ Θ₂))) := fun v =>
    ⟨quotientHex (diagonalLattice n Θ₁ Θ₂) v.val,Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro u v he
      apply Subtype.ext
      exact quotientHex_injOn_centerBall center (r+1) hr
        (by have h := hV u.val u.property; dsimp; linarith)
        (by have h := hV v.val v.property; dsimp; linarith)
        (congrArg Subtype.val he)
    · intro v
      obtain ⟨u,hu,he⟩ := Finset.mem_image.mp v.property
      exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  let e : (honeycomb.induce (V : Set HexVertex)) ≃g
      ((quotientHoneycomb (diagonalLattice n Θ₁ Θ₂)).induce
        ((V.image (quotientHex (diagonalLattice n Θ₁ Θ₂))) : Set _)) :=
    { toEquiv := Equiv.ofBijective f hf
      map_rel_iff' := by
        intro u v
        exact (honeycomb_adj_iff_quotient_of_centerBall center r hr
          u.val v.val (hV u.val u.property) (hV v.val v.property)).symm }
  exact hconn.map e.symm.toHom e.symm.toEquiv.surjective

/-- The finite actual output lift is connected whenever the source torus
pattern is connected, under the embedded diameter-ball bound. -/
theorem physicalOutputLift_connected {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (P : Finset (PeriodicTile n Θ₁ Θ₂))
    (hP : (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.spin)
    (center : DiagonalPoint) (D : ℝ) (hr : 6*(D+2) < (n : ℕ))
    (hdiam : HasFlatDiameter n Θ₁ Θ₂
      (torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)) D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈
      torusCoveredRegion n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _))
    (hconn : ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected) :
    (honeycomb.induce (triangleSupport (physicalOutputLift φ P center (D+1)) : Set HexVertex)).Connected := by
  classical
  have hedge : ∀ e ∈ physicalOutputLift φ P center (D+1), honeycomb.Adj e.1 e.2 := by
    intro e he
    have hm := ((mem_physicalOutputLift φ P center (D+1) e).mp he).2.2.1
    exact (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).2.1 e hm
  apply centerBall_support_connected (n := n) (Θ₁ := Θ₁) (Θ₂ := Θ₂) _ center (D+1) (by linarith)
  · intro v hv
    obtain ⟨e,he,hv⟩ := (mem_triangleSupport_iff _ _).mp hv
    have hm := (mem_physicalOutputLift φ P center (D+1) e).mp he
    rcases hv with rfl | rfl
    · exact hm.1
    · exact hm.2.1
  · rw [← periodicPatternSupport_project n Θ₁ Θ₂ _ hedge,
      physicalOutputLift_image φ P hP center D hdiam hcenter]
    exact hconn

end
end TiltedIsing.Impl.RG

