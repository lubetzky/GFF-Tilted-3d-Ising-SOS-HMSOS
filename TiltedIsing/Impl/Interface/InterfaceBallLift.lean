-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicClosure
public import TiltedIsing.Impl.Lozenge.GeometryConnected
public import TiltedIsing.Impl.Lozenge.TorusBounds
public import TiltedIsing.Impl.Lozenge.TorusLocality

/-! # Planar lifts of the triangles of a flat ball

§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Let `W = B(o, r)` in the diagonal tiling ... the kernel depends only on the tiling in `B(o, r+C)` and agrees with the plane kernel when that ball embeds"): every elementary triangle of the quotient ball `B(o, r)` of the flat
diagonal torus has a lift to the plane that meets the planar ball of radius `r` about a fixed lift `ô` of `o`,
and such a lift lies in the coordinate `ℓ¹`-ball of radius `⌈3 r⌉ + 4` about the lattice point `⌊ô⌋`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- The coordinate `ℓ¹`-distance of two honeycomb coordinates. -/
def hexL1 (p q : HexCoord) : ℤ := |p.1 - q.1| + |p.2 - q.2|

theorem hexL1_comm (p q : HexCoord) : hexL1 p q = hexL1 q p := by
  simp only [hexL1, abs_sub_comm p.1 q.1, abs_sub_comm p.2 q.2]

theorem hexL1_triangle (p q s : HexCoord) : hexL1 p s ≤ hexL1 p q + hexL1 q s := by
  have h1 := abs_sub_le p.1 q.1 s.1
  have h2 := abs_sub_le p.2 q.2 s.2
  unfold hexL1
  omega

theorem hexL1_nonneg (p q : HexCoord) : 0 ≤ hexL1 p q := by
  unfold hexL1; positivity

theorem hexL1_translate (t p q : HexCoord) : hexL1 (p + t) (q + t) = hexL1 p q := by
  simp [hexL1]

/-- **Every triangle of the quotient ball has a lift meeting the planar ball.** If the quotient triangle `x` is
contained in the ball `B(o, r)` of the flat torus, `o` the projection of `ô`, then some lift `v` of `x` has a point
`z` of its closed triangle with covering-plane distance `< r` from `ô`. -/
theorem interfaceBallTriangle_lift_region (n Θ₁ Θ₂ : ℕ+) (ô : DiagonalPoint) (r : ℝ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r) :
    ∃ v : HexVertex, quotientHex (diagonalLattice n Θ₁ Θ₂) v = x ∧
      ∃ z ∈ triangleRegion v, periodDistance true z ô < r := by
  have hsub : quotientTriangleRegion n Θ₁ Θ₂ x ⊆
      flatTorusBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r :=
    (Finset.mem_filter.mp hx).2
  set u := quotientHexRepresentative (diagonalLattice n Θ₁ Θ₂) x with hu
  have hux : quotientHex (diagonalLattice n Θ₁ Θ₂) u = x :=
    quotientHexRepresentative_spec _ _
  have hz0 : flatTorusProjection n Θ₁ Θ₂ (latticePoint u.1) ∈
      quotientTriangleRegion n Θ₁ Θ₂ x := by
    rw [← hux, quotientTriangleRegion_projection]
    exact ⟨_, latticePoint_mem_triangleRegion u, rfl⟩
  obtain ⟨p, q, hp, hq, hpq⟩ := hsub hz0
  have hp' := QuotientAddGroup.eq_iff_sub_mem.mp hp
  have hq' := QuotientAddGroup.eq_iff_sub_mem.mp hq
  obtain ⟨tp, htp, htpe⟩ := hp'
  obtain ⟨tq, htq, htqe⟩ := hq'
  have htpe' : realHex tp = p - latticePoint u.1 := htpe
  have htqe' : realHex tq = q - ô := htqe
  refine ⟨translateHex (tp - tq) u, ?_, latticePoint u.1 + realHex (tp - tq), ?_, ?_⟩
  · rw [← hux]
    exact quotientHex_translate_period ((diagonalLattice n Θ₁ Θ₂).sub_mem htp htq) u
  · exact (mem_triangleRegion_translate _ _ _).mpr (latticePoint_mem_triangleRegion u)
  · have hsub : latticePoint u.1 + realHex (tp - tq) - ô = p - q := by
      have : realHex (tp - tq) = realHex tp - realHex tq := (realHexHom).map_sub tp tq
      rw [this, htpe', htqe']
      abel
    rw [periodDistance_diagonal_eq_of_sub_eq hsub]
    exact hpq

/-- The `ℓ¹` bound for a lift meeting the planar ball: a triangle `v` with a point at covering-plane distance
`< r` from `ô` has coordinates within `3 r + 4` (in `ℓ¹`) of the lattice point `(⌊ô₁⌋, ⌊ô₂⌋)`. -/
theorem interfaceBallTriangle_hexL1_lt (ô : DiagonalPoint) (r : ℝ) (v : HexVertex)
    (z : DiagonalPoint) (hz : z ∈ triangleRegion v) (hd : periodDistance true z ô < r) :
    (hexL1 v.1 (⌊ô.1⌋, ⌊ô.2⌋) : ℝ) < 3 * r + 4 := by
  have hcmp := (periodDistance_comparison true z ô).1
  have hzr := (mem_triangleRegion_iff v z).mp hz
  obtain ⟨h1, h2, h3, h4, -⟩ := hzr
  have hf1 := Int.floor_le ô.1
  have hf1' := Int.lt_floor_add_one ô.1
  have hf2 := Int.floor_le ô.2
  have hf2' := Int.lt_floor_add_one ô.2
  have hcl : coordinateLength (z - ô) = |z.1 - ô.1| + |z.2 - ô.2| := rfl
  unfold hexL1
  push_cast
  rw [hcl] at hcmp
  have a1 : |(v.1.1 : ℝ) - ⌊ô.1⌋| ≤ |z.1 - ô.1| + 2 := by
    rw [abs_le]
    constructor <;> cases abs_cases (z.1 - ô.1) <;> linarith
  have a2 : |(v.1.2 : ℝ) - ⌊ô.2⌋| ≤ |z.2 - ô.2| + 2 := by
    rw [abs_le]
    constructor <;> cases abs_cases (z.2 - ô.2) <;> linarith
  linarith

/-- **Lifts of the triangles of the quotient ball** (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]): every triangle `x` of
`sosTriangleBall o r`, `o` the projection of `ô`, has a lift `v` with `hexL1 v.1 (⌊ô₁⌋, ⌊ô₂⌋) ≤ ⌈3 r⌉ + 4`. -/
theorem interfaceBallTriangle_lift (n Θ₁ Θ₂ : ℕ+) (ô : DiagonalPoint) (r : ℝ)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hx : x ∈ sosTriangleBall n Θ₁ Θ₂ (flatTorusProjection n Θ₁ Θ₂ ô) r) :
    ∃ v : HexVertex, quotientHex (diagonalLattice n Θ₁ Θ₂) v = x ∧
      hexL1 v.1 (⌊ô.1⌋, ⌊ô.2⌋) ≤ ⌈3 * r⌉ + 4 := by
  obtain ⟨v, hv, z, hz, hd⟩ := interfaceBallTriangle_lift_region n Θ₁ Θ₂ ô r x hx
  refine ⟨v, hv, ?_⟩
  have h := interfaceBallTriangle_hexL1_lt ô r v z hz hd
  have hc := Int.le_ceil (3 * r)
  have : (hexL1 v.1 (⌊ô.1⌋, ⌊ô.2⌋) : ℝ) < ((⌈3 * r⌉ + 4 : ℤ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast this.le

end
end TiltedIsing.Impl.Interface

/-!
## Statement -- `InterfaceBallLift`

Source: §6.5.2 [`sec:interface-perturbed-conditional-reconstruction`] ("Let `W = B(o, r)` in the diagonal tiling ... the kernel depends only on the tiling in `B(o, r+C)` and agrees with the plane kernel when that ball embeds").  No premise beyond the displayed ones; no smallness of `r`.
-/
