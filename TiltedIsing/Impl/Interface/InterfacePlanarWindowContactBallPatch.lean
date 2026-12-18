-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePlanarWindowBallLabels
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes

/-! # A common finite patch for the physical contact cutoff -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

private theorem chartContactFace_first_near (q : OrientedReferenceFace) (o : DiagonalPoint)
    (r : ℝ) (v : HexVertex) (hv : v ∈ projectedPlaquetteTriangles q.1)
    (hd : periodDistance true (triangleCenter v) o ≤ r) :
    periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1 := by
  let t := plaquetteEdge q.1.1 q.1.2
  have h : v = t.1 ∨ v = t.2 := by simpa [t, projectedPlaquetteTriangles] using hv
  rcases h with rfl | rfl
  · linarith
  · have hstep := honeycomb_triangleCenter_step (plaquetteEdge_adj q.1.1 q.1.2).symm
    have htri := periodDistance_diagonal_triangle (triangleCenter t.1) (triangleCenter t.2) o
    dsimp only [t] at htri hd
    linarith

private theorem chartContactPatch_face_inj
    {n a b : ℕ+} (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (o : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 2) < (n : ℝ))
    (A : Set OrientedReferenceFace) (hA : A ⊆ orientedReferenceFaces φ.1)
    (hd : ∀ q ∈ A, periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1) :
    Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A := by
  have hinj := planarHistory_tileProjection_injOn_centroidBall (Θ₁ := a) (Θ₂ := b)
    (planarHistory_reference φ hφ) (SosLocalPlanarHistory.faceTile '' A)
    (by rintro _ ⟨q, hq, rfl⟩; exact planarHistory_faceTile_mem_tiling φ hφ q (hA hq))
    o (r + 2) hn (by
      rintro _ ⟨q, hq, rfl⟩
      have h := hd q hq
      have hs := honeycomb_triangleCenter_step (plaquetteEdge_adj q.1.1 q.1.2)
      have ht := periodDistance_diagonal_triangle (triangleCenter (plaquetteEdge q.1.1 q.1.2).2)
        (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o
      change periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 2 ∧
        periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).2) o ≤ r + 2
      exact ⟨by linarith, by linarith⟩)
  intro q hq s hs he
  have ht : faceTile n a b q = faceTile n a b s := by
    obtain ⟨p, rfl⟩ := planarHistory_faceOrbit_eq_period n a b q s he
    exact faceTile_translate hφ (hA hs) ⟨p, rfl⟩
  exact orientedReferenceFaces_projection_injOn φ hφ (hA hq) (hA hs)
    (hinj ⟨q, hq, rfl⟩ ⟨s, hs, rfl⟩ ht)

/-- The same literal reference patch supplies the closure test for both
periodic ball windows. Only faces through triangles of the ball are needed. -/
theorem interfaceContactPatch_exists_of_common_ball
    {n a b n' a' b' : ℕ+}
    (φ : PeriodicTorusSurface n a b) (hφ : IsMonotoneSurface φ.1)
    (ψ : PeriodicTorusSurface n' a' b') (hψ : IsMonotoneSurface ψ.1)
    (o : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 4) < (n : ℝ)) (hn' : 6 * (r + 4) < (n' : ℝ))
    (hcommon : ∀ q, periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1 →
      (q ∈ orientedReferenceFaces φ.1 ↔ q ∈ orientedReferenceFaces ψ.1)) :
    let Z := {v | ∀ t ∈ triangleRegion v, periodDistance true t o < r}
    let F := {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
    let F' := {q ∈ orientedReferenceFaces ψ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z}
    F = F' ∧ ∃ A : Set OrientedReferenceFace,
      A ⊆ orientedReferenceFaces φ.1 ∧ A ⊆ orientedReferenceFaces ψ.1 ∧ F ⊆ A ∧
      Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n a b)) A ∧
      Set.InjOn (quotientOrientedFace (tiltedTorusQuotientCarrier n' a' b')) A ∧
      (∀ q ∈ orientedReferenceFaces φ.1, (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty → q ∈ A) ∧
      (∀ q ∈ orientedReferenceFaces ψ.1, (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty → q ∈ A) := by
  intro Z F F'
  let A := {q ∈ orientedReferenceFaces φ.1 |
    periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1}
  have hNear (q : OrientedReferenceFace) (hm : (↑(projectedPlaquetteTriangles q.1) ∩ Z).Nonempty) :
      periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1 := by
    obtain ⟨v, hv, hvZ⟩ := hm
    exact chartContactFace_first_near q o r v hv (hvZ _ (triangleCenter_mem_region v)).le
  have hf (q : OrientedReferenceFace) (hq : ∀ v ∈ projectedPlaquetteTriangles q.1, v ∈ Z) :
      periodDistance true (triangleCenter (plaquetteEdge q.1.1 q.1.2).1) o ≤ r + 1 := by
    let v := (plaquetteEdge q.1.1 q.1.2).1
    have hv : v ∈ projectedPlaquetteTriangles q.1 := by simp [v, projectedPlaquetteTriangles]
    exact hNear q ⟨v, hv, hq _ hv⟩
  have hA : A ⊆ orientedReferenceFaces φ.1 := fun _ h => h.1
  have hA' : A ⊆ orientedReferenceFaces ψ.1 := fun q h => (hcommon q h.2).mp h.1
  refine ⟨?_, A, hA, hA', (fun q h => ⟨h.1, hf q h.2⟩),
    chartContactPatch_face_inj φ hφ o r (by linarith) A hA (fun _ h => h.2),
    chartContactPatch_face_inj ψ hψ o r (by linarith) A hA' (fun _ h => h.2),
    (fun q h hm => ⟨h, hNear q hm⟩),
    (fun q h hm => ⟨(hcommon q (hNear q hm)).mpr h, hNear q hm⟩)⟩
  ext q
  constructor
  · intro h
    exact ⟨(hcommon q (hf q h.2)).mp h.1, h.2⟩
  · intro h
    exact ⟨(hcommon q (hf q h.2)).mpr h.1, h.2⟩

end
end TiltedIsing.Impl.Interface
