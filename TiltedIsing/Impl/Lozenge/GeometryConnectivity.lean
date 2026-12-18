-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryConnected
public import TiltedIsing.Impl.Lozenge.GeometrySupport

/-!
# Global connectivity from an open geometric core

The proof of Proposition 3.6 [`prop:stack-witness`] uses connectivity of the positive-area tiling closure of a row
neighborhood. This file transfers open-core connectivity to honeycomb connectivity.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open Set MeasureTheory Metric SimpleGraph

/-- Every triangle meeting an open core belongs to the support of its tiling
closure, the proof of Proposition 3.6 [`prop:stack-witness`]. Openness supplies positive intersection area. -/
theorem mem_triangleSupport_of_mem_openCore
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set DiagonalPoint} (hA : IsOpen A)
    (U : Finset (HexVertex × HexVertex)) (hU : (U : Set _) = tilingClosure φ A)
    {x : DiagonalPoint} (hx : x ∈ A) {v : HexVertex} (hv : x ∈ triangleRegion v) :
    v ∈ triangleSupport U := by
  obtain ⟨e, ⟨he, hve⟩, _⟩ := hφ.2 v
  have hp := diagonalArea_triangleRegion_inter_pos hA hv hx
  have hsub : triangleRegion v ∩ A ⊆ lozengeRegion e ∩ A := by
    intro z hz
    refine ⟨?_, hz.2⟩
    rcases hve with rfl | rfl
    · exact Or.inl hz.1
    · exact Or.inr hz.1
  have heU : e ∈ U := by
    rw [← Finset.mem_coe, hU]
    exact ⟨he, hp.trans_le (by unfold diagonalArea; gcongr)⟩
  apply Finset.mem_biUnion.mpr
  refine ⟨e, heU, ?_⟩
  rcases hve with rfl | rfl <;> simp

/-- The tiling closure of a nonempty connected open core has connected triangle
support, provided the closure is finite. This is the geometric closure principle
used for row tubes in the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem tilingClosure_connected_of_isOpen
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    {A : Set DiagonalPoint} (hA : IsOpen A) (hconn : IsConnected A)
    (U : Finset (HexVertex × HexVertex)) (hU : (U : Set _) = tilingClosure φ A) :
    (honeycomb.induce (triangleSupport U : Set HexVertex)).Connected := by
  classical
  let V : Set HexVertex := triangleSupport U
  letI : Fintype V := Fintype.ofFinset (triangleSupport U) (by intro v; rfl)
  let G := honeycomb.induce V
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨r, hr⟩ := exists_mem_triangleRegion x
  have hrV : r ∈ V := mem_triangleSupport_of_mem_openCore φ hφ hA U hU hx hr
  let root : V := ⟨r, hrV⟩
  let C : Set DiagonalPoint := ⋃ v : V,
    if G.Reachable root v then triangleRegion v.val else ∅
  let D : Set DiagonalPoint := ⋃ v : V,
    if G.Reachable root v then ∅ else triangleRegion v.val
  have hclosedC : IsClosed C := by
    apply isClosed_iUnion_of_finite
    intro v
    split_ifs
    · exact (isCompact_triangleRegion _).isClosed
    · exact isClosed_empty
  have hclosedD : IsClosed D := by
    apply isClosed_iUnion_of_finite
    intro v
    split_ifs
    · exact isClosed_empty
    · exact (isCompact_triangleRegion _).isClosed
  have hcov : A ⊆ C ∪ D := by
    intro y hy
    obtain ⟨v, hv⟩ := exists_mem_triangleRegion y
    have hvV : v ∈ V := mem_triangleSupport_of_mem_openCore φ hφ hA U hU hy hv
    by_cases hp : G.Reachable root ⟨v, hvV⟩
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨v, hvV⟩, by simpa only [if_pos hp] using hv⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨v, hvV⟩, by simpa only [if_neg hp] using hv⟩)
  have hCne : (A ∩ C).Nonempty := by
    refine ⟨x, hx, Set.mem_iUnion.mpr ⟨root, ?_⟩⟩
    simpa only [if_pos (SimpleGraph.Reachable.refl root)] using hr
  have hmeet : ∀ (v : HexVertex), (A ∩ triangleRegion v).Nonempty →
      ∀ hvV : v ∈ V, G.Reachable root ⟨v, hvV⟩ := by
    intro v hv hvV
    by_contra hn
    obtain ⟨y, hyA, hyv⟩ := hv
    have hDne : (A ∩ D).Nonempty :=
      ⟨y, hyA, Set.mem_iUnion.mpr ⟨⟨v, hvV⟩, by simpa only [if_neg hn] using hyv⟩⟩
    obtain ⟨z, hzA, hzC, hzD⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected
      C D hclosedC hclosedD hcov hCne hDne
    obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hzC
    obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hzD
    have haR : G.Reachable root a := by
      by_contra h
      simpa only [if_neg h, Set.mem_empty_iff_false] using ha
    have hbR : ¬ G.Reachable root b := by
      intro h
      simpa only [if_pos h, Set.mem_empty_iff_false] using hb
    have hza : z ∈ triangleRegion a.val := by simpa only [if_pos haR] using ha
    have hzb : z ∈ triangleRegion b.val := by simpa only [if_neg hbR] using hb
    have hstar : {w | z ∈ triangleRegion w} ⊆ V := by
      intro w hw
      exact mem_triangleSupport_of_mem_openCore φ hφ hA U hU hzA hw
    have hab := ((triangleStar_connected z).preconnected ⟨a.val, hza⟩ ⟨b.val, hzb⟩).map
      (honeycomb.induceHomOfLE hstar).toHom
    exact hbR (haR.trans hab)
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨e, he, hve⟩ := Finset.mem_biUnion.mp hv
  have he' : e ∈ tilingClosure φ A := by rw [← hU]; exact he
  have hne : (lozengeRegion e ∩ A).Nonempty := by
    by_contra hn
    have hz : lozengeRegion e ∩ A = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    simpa [hz, diagonalArea] using he'.2
  obtain ⟨y, hye, hyA⟩ := hne
  have he₁ : e.1 ∈ V := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  have he₂ : e.2 ∈ V := Finset.mem_biUnion.mpr ⟨e, he, by simp⟩
  have heR : G.Reachable ⟨e.1, he₁⟩ ⟨e.2, he₂⟩ :=
    SimpleGraph.Adj.reachable (hφ.1 e he'.1)
  have hve' : v = e.1 ∨ v = e.2 := by simpa only [Finset.mem_insert,
    Finset.mem_singleton] using hve
  rcases hye with hy | hy
  · have h := hmeet e.1 ⟨y, hyA, hy⟩ he₁
    rcases hve' with rfl | rfl
    · exact h
    · exact h.trans heR
  · have h := hmeet e.2 ⟨y, hyA, hy⟩ he₂
    rcases hve' with rfl | rfl
    · exact h.trans heR.symm
    · exact h

/-- Consecutive centers of a straight row are less than two units apart in the
Υ-induced Euclidean metric, Lemma 3.3 [`lem:straight-tube`]. -/
theorem rowCenter_succ_mem_ball (J : StraightRow) (n : ℕ) {R : ℝ} (hR : 2 ≤ R) :
    lozengeCenter (J.tile (n + 1)) ∈ triangularBall (lozengeCenter (J.tile n)) R := by
  refine ⟨by linarith, ?_⟩
  have hd : triangularDistanceSq (lozengeCenter (J.tile (n + 1)))
      (lozengeCenter (J.tile n)) = 2 / 3 := by
    rcases J with ⟨p, a, d, l⟩
    fin_cases a <;> fin_cases d <;>
      simp [StraightRow.tile, rowStep, lozengeCenter, triangleCenter, latticePoint,
        honeycombNeighborCoord, blackVertex, whiteVertex, triangularDistanceSq,
        smul_eq_mul, Nat.cast_add, Nat.cast_one] <;> ring <;> simp
  rw [hd]
  nlinarith

/-- A nonempty row's radius-R core is connected and open, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem rowBallUnion_isConnected (J : StraightRow) (hJ : 0 < J.length)
    {R : ℝ} (hR : 2 ≤ R) : IsConnected (rowBallUnion J R) ∧ IsOpen (rowBallUnion J R) := by
  have hball (n : ℕ) : Convex ℝ (triangularBall (lozengeCenter (J.tile n)) R) := by
    rw [← diagonalEuclidean_preimage_ball]
    exact (convex_ball _ _).linear_preimage diagonalEuclideanEquiv.toLinearMap
  have hopen (n : ℕ) : IsOpen (triangularBall (lozengeCenter (J.tile n)) R) := by
    rw [← diagonalEuclidean_preimage_ball]
    exact isOpen_ball.preimage diagonalEuclideanEquiv.continuous
  have hself (n : ℕ) : lozengeCenter (J.tile n) ∈ triangularBall (lozengeCenter (J.tile n)) R := by
    refine ⟨by linarith, ?_⟩
    simp only [triangularDistanceSq, sub_self, zero_pow (by decide : 2 ≠ 0),
      mul_zero, sub_zero, add_zero]
    nlinarith
  have heq : rowBallUnion J R = ⋃ n ∈ Set.Iio J.length,
      triangularBall (lozengeCenter (J.tile n)) R := by
    ext x
    simp only [rowBallUnion, triangularBallUnion, Set.mem_iUnion, Set.mem_Iio,
      Set.mem_image, Finset.mem_coe, StraightRow.tiles, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, hx⟩
      exact ⟨n, hn, hx⟩
    · rintro ⟨n, hn, hx⟩
      exact ⟨_, ⟨_, ⟨n, hn, rfl⟩, rfl⟩, hx⟩
  rw [heq]
  constructor
  · apply IsConnected.biUnion_of_chain ⟨0, hJ⟩ ordConnected_Iio
    · intro n _
      exact ⟨⟨_, hself n⟩, (hball n).isPreconnected⟩
    · intro n _ _
      exact ⟨_, rowCenter_succ_mem_ball J n hR, hself (n + 1)⟩
  · exact isOpen_biUnion fun n _ => hopen n

/-- The actual finite straight tube has connected triangle support, the proof of Proposition 3.6 [`prop:stack-witness`]. -/
theorem straightTube_connected
    (φ : Set (HexVertex × HexVertex)) (hφ : IsPerfectHoneycombMatching φ)
    (J : StraightRow) (hJ : 0 < J.length) {R : ℝ} (hR : 2 ≤ R) :
    (honeycomb.induce (triangleSupport (straightTube_finite φ hφ J hR).toFinset :
      Set HexVertex)).Connected := by
  obtain ⟨hc, ho⟩ := rowBallUnion_isConnected J hJ hR
  exact tilingClosure_connected_of_isOpen φ hφ ho hc _ (by exact Set.Finite.coe_toFinset _)

end TiltedIsing.Impl.Lozenge
