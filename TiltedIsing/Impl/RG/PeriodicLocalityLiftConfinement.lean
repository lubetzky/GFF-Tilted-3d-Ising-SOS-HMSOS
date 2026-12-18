-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.PeriodicLocalityPhysicalChart
public import TiltedIsing.Impl.Lozenge.TorusBall

/-! # Connected lifts cannot change period sheets inside a small pattern

See the proof of Lemma 4.10 [`lem:periodic-locality`]. A connected enlargement whose projection is contained in
P stays in the sheet of one of its footprint tiles. The argument follows
paths inside the given set, using one-step distances and ball injectivity.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge
noncomputable section

/-- The projected Euclidean distance has its ordinary triangle inequality. -/
theorem periodDistance_diagonal_triangle (x y z : DiagonalPoint) :
    periodDistance true x z ≤ periodDistance true x y + periodDistance true y z := by
  simp only [periodDistance_eq_orthonormal_dist]
  exact dist_triangle _ _ _

/-- A graph-connected lift of a diameter-D torus set cannot pass to another
period translate: every point is in the same small ball as its chosen root.
All paths used in this proof lie inside V. -/
theorem connectedLift_confined {α : Type*} (G : SimpleGraph α)
    {n Θ₁ Θ₂ : ℕ+} (V : Set α) (a : α → DiagonalPoint)
    (W : Set (FlatDiagonalTorus n Θ₁ Θ₂)) (center : DiagonalPoint) (D : ℝ)
    (hperiod : 6*(D+2) < (n : ℕ))
    (hconn : (G.induce V).Connected)
    (hW : ∀ v ∈ V, flatTorusProjection n Θ₁ Θ₂ (a v) ∈ W)
    (hdiam : HasFlatDiameter n Θ₁ Θ₂ W D)
    (hcenter : flatTorusProjection n Θ₁ Θ₂ center ∈ W)
    (hstep : ∀ u ∈ V, ∀ v ∈ V, G.Adj u v → periodDistance true (a v) (a u) ≤ 1)
    (root : α) (hroot : root ∈ V)
    (hnear : periodDistance true (a root) center ≤ D+1) :
    ∀ v ∈ V, periodDistance true (a v) center ≤ D+1 := by
  have hlocal {u v : V} (hu : periodDistance true (a u.val) center ≤ D+1)
      (huv : (G.induce V).Adj u v) : periodDistance true (a v.val) center ≤ D+1 := by
    obtain ⟨p,hp,hpd⟩ := flatWithin_representative n Θ₁ Θ₂ center
      (hdiam _ (hW v.val v.property) _ hcenter)
    have hva : periodDistance true (a v.val) center ≤ D+2 := by
      have ht := periodDistance_diagonal_triangle (a v.val) (a u.val) center
      have hs := hstep u.val u.property v.val v.property huv
      linarith
    have hpp : periodDistance true p center ≤ D+2 := by linarith
    have he := flatTorus_injectiveOn_ball n Θ₁ Θ₂ center (D+2) hperiod hva hpp hp.symm
    rw [he]
    linarith
  have hwalk {u v : V} (p : (G.induce V).Walk u v) :
      periodDistance true (a u.val) center ≤ D+1 →
      periodDistance true (a v.val) center ≤ D+1 := by
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hh => ih (hlocal hh h)
  intro v hv
  obtain ⟨p⟩ := hconn.preconnected ⟨root,hroot⟩ ⟨v,hv⟩
  exact hwalk p hnear

end
end TiltedIsing.Impl.RG

