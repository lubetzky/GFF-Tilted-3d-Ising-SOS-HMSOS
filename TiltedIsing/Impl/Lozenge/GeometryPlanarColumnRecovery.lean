-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPlanarLiftConnected

/-!
# Reference-column recovery from a common pattern

Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]; Step 2 of the proof of Lemma 3.11 [`st:mixed-locality-test`]: the reference dots recover the
transverse coordinates and charges up to the one common diagonal shift.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Tetris
noncomputable section
attribute [local instance] Classical.propDecidable

theorem PlanarFootprintReference.face_dot (φ : PlanarFootprintReference) (x : Square)
    (he : planarFootprintDot φ.spin x ∈ φ.tiling) :
    (φ.face ⟨planarFootprintDot φ.spin x, he⟩).val = footprintStackDot φ.spin x := by
  let q : SurfacePlaquette φ.spin := ⟨footprintStackDot φ.spin x,
    footprintStack_dot_face φ.spin (footprintStack_graph φ.spin φ.monotone (φ.ends 2)) x⟩
  have hq : φ.face ⟨planarFootprintDot φ.spin x, he⟩ = q := by
    apply (monotoneSurface_isPerfectMatching φ.spin φ.monotone φ.ends).1
    exact φ.face_edge _
  exact congrArg Subtype.val hq

theorem surface_dot_columnHeight (φ : PlanarFootprintReference) (c : Cube)
    (hc : IsSurfacePlaquette φ.spin c 2) :
    TiltedIsing.columnHeight φ.spin (c.1, c.2.1) = c.2.2 + 1 := by
  have hg := footprintStack_graph φ.spin φ.monotone (φ.ends 2)
  have hlo := hc.1
  have hhi := hc.2
  rw [hg (c.1, c.2.1) c.2.2] at hlo
  have hhi' : φ.spin (c.1, c.2.1, c.2.2 + 1) = false := by
    simpa [TiltedIsing.unitVec, Prod.add_def] using hhi
  rw [hg (c.1, c.2.1) (c.2.2 + 1)] at hhi'
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hlo hhi'
  omega

/-- The candidate columns of a common connected pattern have one
common coordinate and height shift. The square and height shifts are
the same integer, precisely the kernel of Υ (Step 1 of the proof of Lemma 3.11 [`st:mixed-locality-activity`]). -/
theorem commonPattern_columnRecovery (φ ψ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex))
    (hφ : (P : Set _) ⊆ φ.tiling) (hψ : (P : Set _) ⊆ ψ.tiling)
    (hconn : (honeycomb.induce (triangleSupport P : Set HexVertex)).Connected) :
    ∃ k : ℤ, ∀ x ∈ mixedCandidateColumns φ P,
      TiltedIsing.columnHeight ψ.spin (x + (k, k)) = TiltedIsing.columnHeight φ.spin x + k ∧
      planarFootprintDot ψ.spin (x + (k, k)) = planarFootprintDot φ.spin x := by
  obtain ⟨k, hk⟩ := commonPattern_faceLift φ ψ P hφ hψ hconn
  refine ⟨k, ?_⟩
  intro x hx
  have hdotP := (mem_mixedCandidateColumns φ P x).mp hx
  let e : {e // e ∈ P} := ⟨planarFootprintDot φ.spin x, hdotP⟩
  let q := ψ.face ⟨e.val, hψ e.property⟩
  have hbase : q.val.1 = (footprintStackDot φ.spin x).1 + (k, k, k) := by
    have hb := hk e
    rw [φ.face_dot] at hb
    exact hb
  have hnormal : q.val.2 = 2 := by
    have heq : plaquetteEdge (footprintStackDot φ.spin x).1 2 =
        plaquetteEdge q.val.1 q.val.2 := by
      exact (ψ.face_edge ⟨e.val, hψ e.property⟩).symm
    exact (plaquetteEdge_eq_kernel _ _ _ _ heq).1.symm
  have hc : IsSurfacePlaquette ψ.spin ((footprintStackDot φ.spin x).1 + (k, k, k)) 2 := by
    simpa only [← hbase, ← hnormal] using q.property
  have hheight := surface_dot_columnHeight ψ _ hc
  have hheight' : TiltedIsing.columnHeight ψ.spin (x + (k, k)) =
      TiltedIsing.columnHeight φ.spin x + k := by
    simpa [footprintStackDot, add_assoc, Prod.add_def] using hheight
  refine ⟨hheight', ?_⟩
  have hface : (footprintStackDot ψ.spin (x + (k, k))).1 = q.val.1 := by
    rw [hbase]
    simp [footprintStackDot, hheight', Prod.ext_iff]
    <;> ring
  calc
    planarFootprintDot ψ.spin (x + (k, k)) = plaquetteEdge q.val.1 q.val.2 := by
      simp only [planarFootprintDot, footprintStackDot, hnormal] at hface ⊢
      congr 1
    _ = planarFootprintDot φ.spin x := ψ.face_edge _

end
end TiltedIsing.Impl.Lozenge
