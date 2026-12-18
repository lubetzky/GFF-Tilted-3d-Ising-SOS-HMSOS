-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceBallLift
public import TiltedIsing.Impl.Interface.InterfaceFamilyChartTubePatch
public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode
import TiltedIsing.Impl.Interface.InterfaceFaceTiles
import TiltedIsing.Impl.Interface.InterfaceBallKeep
import TiltedIsing.Impl.RG.PeriodicLocalityOutputChart
import TiltedIsing.Impl.Sos.PlanarHistoryTubeBounds
import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicPieceTubes

/-! # The literal planar faces of a small diagonal window

For the actual cutoff of §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`], a triangle is in the window
when its whole closed region projects into the open flat ball. The
embedded lift preserves this boundary convention and both incidences of
each complete reference face.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- The quotient triangle window is exactly the projected set of complete
planar triangles contained in the open covering ball. -/
theorem interfaceTriangleBall_eq_planar_image (n a b : ℕ+) (o : DiagonalPoint) (r : ℝ)
    (hn : 6 * (r + 4) < (n : ℝ)) :
    (sosTriangleBall n a b (flatTorusProjection n a b o) r :
      Set (QuotientHexVertex (diagonalLattice n a b))) =
    quotientHex (diagonalLattice n a b) '' {v | ∀ p ∈ triangleRegion v, periodDistance true p o < r} := by
  ext x
  constructor
  · intro hx
    have hx' : x ∈ sosTriangleBall n a b (flatTorusProjection n a b o) r := hx
    obtain ⟨v, hv, z, hz, hzo⟩ := interfaceBallTriangle_lift_region n a b o r x hx'
    refine ⟨v, fun p hp => ?_, hv⟩
    have hreg : flatTorusProjection n a b p ∈ quotientTriangleRegion n a b x := by
      rw [← hv, quotientTriangleRegion_projection]
      exact ⟨p, hp, rfl⟩
    obtain ⟨u, w, hu, hw, hd⟩ := (Finset.mem_filter.mp hx').2 hreg
    have hsub : (u - w + o) - o = u - w := by abel
    have hshort : periodDistance true (u - w + o) o < r := by
      rwa [periodDistance_diagonal_eq_of_sub_eq hsub]
    have hlift : flatTorusProjection n a b (u - w + o) = flatTorusProjection n a b p := by
      change (QuotientAddGroup.mk' _) (u - w + o) = _
      rw [map_add, map_sub]
      change flatTorusProjection n a b u - flatTorusProjection n a b w +
        flatTorusProjection n a b o = _
      rw [hu, hw, sub_add_cancel]
    have hpz : periodDistance true p z < 4 := by
      rw [planarHistory_periodDistance_eq_dist]
      have ht := dist_triangle (diagonalEuclidean p) (diagonalEuclidean (latticePoint v.1))
        (diagonalEuclidean z)
      have hpa := triangleRegion_anchor_dist_lt_two v hp
      have hza := triangleRegion_anchor_dist_lt_two v hz
      rw [dist_comm (diagonalEuclidean z)] at hza
      linarith
    have hpo : periodDistance true p o ≤ r + 4 := by
      linarith [periodDistance_diagonal_triangle p z o]
    have h := flatTorus_injectiveOn_ball n a b o (r + 4) hn
      (show periodDistance true (u - w + o) o ≤ r + 4 by linarith) hpo hlift
    rwa [h] at hshort
  · rintro ⟨v, hv, rfl⟩
    letI : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
    change quotientHex (diagonalLattice n a b) v ∈ sosTriangleBall n a b (flatTorusProjection n a b o) r
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [quotientTriangleRegion_projection]
    rintro q ⟨p, hp, rfl⟩
    exact ⟨p, o, rfl, rfl, hv p hp⟩

/-- The actual periodic window of reference faces is the image of the
planar reference faces for which both triangle regions lie in the ball. -/
theorem interfaceWindowFaces_eq_planar_image {n a b : ℕ+} (φ : PeriodicTorusSurface n a b)
    (hφ : IsMonotoneSurface φ.1) (o : DiagonalPoint) (r : ℝ) (hn : 6 * (r + 4) < (n : ℝ)) :
    (interfacePerturbedWindowFaces φ (sosTriangleBall n a b (flatTorusProjection n a b o) r) :
      Set (InterfaceFaceOf n a b)) =
    quotientOrientedFace (tiltedTorusQuotientCarrier n a b) ''
      {q ∈ orientedReferenceFaces φ.1 | ∀ v ∈ projectedPlaquetteTriangles q.1,
        ∀ p ∈ triangleRegion v, periodDistance true p o < r} := by
  let C := tiltedTorusQuotientCarrier n a b
  let π := quotientHex (diagonalLattice n a b)
  let T := sosTriangleBall n a b (flatTorusProjection n a b o) r
  have hT := interfaceTriangleBall_eq_planar_image n a b o r hn
  have hlift (v : HexVertex) (hv : π v ∈ T)
      (hvb : periodDistance true (triangleCenter v) o ≤ r + 1) :
      ∀ p ∈ triangleRegion v, periodDistance true p o < r := by
    have hi : π v ∈ π '' {v | ∀ p ∈ triangleRegion v, periodDistance true p o < r} :=
      hT ▸ (show π v ∈ (T : Set (QuotientHexVertex (diagonalLattice n a b))) from hv)
    obtain ⟨w, hw, he⟩ := hi
    have hwb : periodDistance true (triangleCenter w) o ≤ r + 1 := by
      linarith [hw _ (triangleCenter_mem_region w)]
    have hvw := quotientHex_injOn_centerBall (Θ₁ := a) (Θ₂ := b) o (r + 1) (by linarith) hwb hvb he
    exact hvw ▸ hw
  ext q
  constructor
  · intro hq
    have hq' : q ∈ interfacePerturbedWindowFaces φ T := hq
    obtain ⟨href, hqT⟩ := Finset.mem_filter.mp hq'
    have hqRef : q ∈ interfaceQuotientFaces n a b φ.1 := by
      rw [← interfacePositiveBudgetReferencePatch_coe n a b φ]
      exact href
    obtain ⟨f, hf, rfl⟩ := hqRef
    let e := plaquetteEdge f.1.1 f.1.2
    have hblack : π e.1 ∈ T := hqT (quotientHex_mem_interfaceQuotientPlaquetteTriangles f.1 e.1
      (by simp [e, projectedPlaquetteTriangles]))
    have hblack' : π e.1 ∈ π '' {v | ∀ p ∈ triangleRegion v, periodDistance true p o < r} :=
      hT ▸ (show π e.1 ∈ (T : Set (QuotientHexVertex (diagonalLattice n a b))) from hblack)
    obtain ⟨v, hv, hve⟩ := hblack'
    obtain ⟨hp, hcolor⟩ := (quotientHex_eq_iff _ v e.1).mp hve
    rw [diagonalLattice_eq_map] at hp
    obtain ⟨t, ht, ht'⟩ := AddSubgroup.mem_map.mp hp
    let f' : OrientedReferenceFace := ((f.1.1 + t, f.1.2), f.2)
    have hf' : f' ∈ orientedReferenceFaces φ.1 := mem_orientedReferenceFaces_translate hφ hf ht
    have hqf' : quotientOrientedFace C f' = quotientOrientedFace C f := by
      apply orbit_eq_of_faceTile_eq hφ hf' hf
      exact faceTile_translate hφ hf ht
    let e' := plaquetteEdge f'.1.1 f'.1.2
    have hv' : e'.1 = v := by
      have hadd := (plaquetteEdge_add f.1.1 t f.1.2).1
      change (plaquetteEdge (f.1.1 + t) f.1.2).1 = v
      rw [hadd]
      apply Prod.ext
      · change e.1.1 + diagProj t = v.1
        rw [show diagProj t = v.1 - e.1.1 from ht']
        abel
      · exact hcolor.symm
    have hwhite : π e'.2 ∈ T := by
      apply hqT
      rw [← hqf']
      exact quotientHex_mem_interfaceQuotientPlaquetteTriangles f'.1 _ (by simp [e', projectedPlaquetteTriangles])
    have hadj := (planarHistory_reference φ hφ).isPerfectMatching.1 e'
      (planarHistory_faceTile_mem_tiling φ hφ f' hf')
    have hside : periodDistance true (triangleCenter e'.2) o ≤ r + 1 := by
      have he' : periodDistance true (triangleCenter e'.1) o < r := hv' ▸ hv _ (triangleCenter_mem_region v)
      linarith [honeycomb_triangleCenter_step hadj,
        periodDistance_diagonal_triangle (triangleCenter e'.2) (triangleCenter e'.1) o]
    refine ⟨f', ⟨hf', fun w hw => ?_⟩, hqf'⟩
    have hew : w = e'.1 ∨ w = e'.2 := by simpa [e', projectedPlaquetteTriangles] using hw
    rcases hew with rfl | rfl
    · rw [hv']
      exact hv
    · exact hlift _ hwhite hside
  · rintro ⟨f, ⟨hf, hwindow⟩, rfl⟩
    apply Finset.mem_filter.mpr
    refine ⟨?_, ?_⟩
    · rw [← Finset.mem_coe, interfacePositiveBudgetReferencePatch_coe]
      exact ⟨f, hf, rfl⟩
    · intro x hx
      have hx' : x ∈ quotientPlaquetteTriangles f.1 := by
        rw [← interfaceQuotientPlaquetteTriangles_mk (n := n) (Θ₁ := a) (Θ₂ := b) f.1]
        exact hx
      have he : x = π (plaquetteEdge f.1.1 f.1.2).1 ∨ x = π (plaquetteEdge f.1.1 f.1.2).2 := by
        simpa [π, quotientPlaquetteTriangles] using hx'
      change x ∈ (T : Set (QuotientHexVertex (diagonalLattice n a b)))
      rw [hT]
      rcases he with rfl | rfl
      · exact ⟨_, hwindow _ (by simp [projectedPlaquetteTriangles]), rfl⟩
      · exact ⟨_, hwindow _ (by simp [projectedPlaquetteTriangles]), rfl⟩

end
end TiltedIsing.Impl.Interface
