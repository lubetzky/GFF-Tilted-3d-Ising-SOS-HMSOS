-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea

/-! # Separation of the covered triangle windows in the SOS mixing estimate -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open Filter TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

local instance sosSeparationTriangleEq {L : AddSubgroup HexCoord} : DecidableEq (QuotientHexVertex L) := Classical.decEq _

/-- Fixed plane windows whose anchors are separated by `r + 4` have
covered quotient regions separated by `r` on sufficiently large tori. -/
theorem sosProjectedWindows_eventually_separated (A W : Finset HexVertex) (r : ℝ)
    (n a b : ℕ → ℕ+) (hn : Tendsto (fun k => (n k : ℕ)) atTop atTop)
    (hsep : ∀ x ∈ A, ∀ y ∈ W,
      r + 4 ≤ periodDistance true (latticePoint x.1) (latticePoint y.1)) :
    ∀ᶠ k in atTop, SosTriangleSetsSeparated
      (A.image (quotientHex (diagonalLattice (n k) (a k) (b k))))
      (W.image (quotientHex (diagonalLattice (n k) (a k) (b k)))) r := by
  have hlarge (x y : HexVertex) : ∀ᶠ k in atTop,
      2 * periodDistance true (latticePoint x.1) (latticePoint y.1) ≤
        flatTorusSystole (n k) (a k) (b k) := by
    obtain ⟨N, hN⟩ := exists_nat_ge
      (6 * periodDistance true (latticePoint x.1) (latticePoint y.1))
    filter_upwards [hn.eventually_ge_atTop N] with k hk
    have hk' : (N : ℝ) ≤ (n k : ℝ) := by exact_mod_cast hk
    have hsys := flatTorusSystole_ge_third (n k) (a k) (b k)
    linarith
  have hall := (A.eventually_all).2 fun x _ => (W.eventually_all).2 fun y _ => hlarge x y
  filter_upwards [hall] with k hk
  intro x hx y hy p hp q hq
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  rw [quotientTriangleRegion_projection] at hp hq
  obtain ⟨p, hp, rfl⟩ := hp
  obtain ⟨q, hq, rfl⟩ := hq
  let N := n k
  let B := a k
  let C := b k
  let f := orthonormalTorusEquiv N B C
  let g := flatTorusProjection N B C
  let d := diagonalEuclideanEquiv
  have hc := hk u hu v hv
  rw [periodDistance_eq_orthonormal_dist] at hc
  have hanchor := flatTorusDist_projection_eq_of_small N B C
    (d (latticePoint u.1)) (d (latticePoint v.1)) hc
  rw [orthonormalTorusProjection_diagonalEuclidean,
    orthonormalTorusProjection_diagonalEuclidean, ← periodDistance_eq_orthonormal_dist] at hanchor
  have hnear {w : HexVertex} {z : DiagonalPoint} (hz : z ∈ triangleRegion w) :
      dist (f (g z)) (f (g (latticePoint w.1))) ≤ 2 := by
    have he := flatTorusDist_projection_le N B C (d z) (d (latticePoint w.1))
    rw [orthonormalTorusProjection_diagonalEuclidean,
      orthonormalTorusProjection_diagonalEuclidean] at he
    exact he.trans (triangleRegion_anchor_dist_le_two w hz)
  have ht₁ := dist_triangle (f (g (latticePoint u.1))) (f (g p)) (f (g (latticePoint v.1)))
  have ht₂ := dist_triangle (f (g p)) (f (g q)) (f (g (latticePoint v.1)))
  rw [dist_comm (f (g (latticePoint u.1))) (f (g p))] at ht₁
  change dist (f (g (latticePoint u.1))) (f (g (latticePoint v.1))) = _ at hanchor
  change r ≤ dist (f (g p)) (f (g q))
  linarith [hnear hp, hnear hq, hsep u hu v hv]

/-- Only finitely many plane shifts put two fixed finite windows
within the requested anchor distance. -/
theorem sosWindows_eventually_separated (A W : Finset HexVertex) (r : ℕ) :
    ∀ᶠ z : HexCoord in cofinite, ∀ u ∈ A, ∀ v ∈ W.image (translateHex z),
      (r : ℝ) + 4 ≤ periodDistance true (latticePoint u.1) (latticePoint v.1) := by
  have h (u v : HexVertex) : ∀ᶠ z : HexCoord in cofinite,
      (r : ℝ) + 4 ≤ periodDistance true
        (latticePoint u.1) (latticePoint (translateHex z v).1) := by
    rw [eventually_cofinite]
    let D := (3 * (r + 4) : ℤ)
    let f (z : HexCoord) : HexCoord := u.1 - (v.1 + z)
    have hf : Function.Injective f := by
      intro x y hxy
      exact add_left_cancel (sub_right_injective hxy)
    apply (((Set.finite_Icc (-D) D).prod (Set.finite_Icc (-D) D)).preimage hf.injOn).subset
    intro z hz
    change ¬ (r : ℝ) + 4 ≤ periodDistance true
      (latticePoint u.1) (latticePoint (translateHex z v).1) at hz
    have he := (periodDistance_comparison true
      (latticePoint u.1) (latticePoint (translateHex z v).1)).1
    change (|(u.1.1 : ℝ) - ((v.1.1 + z.1 : ℤ) : ℝ)| +
      |(u.1.2 : ℝ) - ((v.1.2 + z.2 : ℤ) : ℝ)|) / 3 ≤ _ at he
    have he' : |((f z).1 : ℝ)| + |((f z).2 : ℝ)| ≤ 3 * ((r : ℝ) + 4) := by
      change |((u.1.1 - (v.1.1 + z.1) : ℤ) : ℝ)| +
        |((u.1.2 - (v.1.2 + z.2) : ℤ) : ℝ)| ≤ _
      rw [Int.cast_sub, Int.cast_sub]
      linarith [lt_of_not_ge hz]
    have h₁ : |(f z).1| ≤ D := by
      exact_mod_cast (show |((f z).1 : ℝ)| ≤ (D : ℝ) by
        push_cast [D]
        linarith [abs_nonneg ((f z).2 : ℝ)])
    have h₂ : |(f z).2| ≤ D := by
      exact_mod_cast (show |((f z).2 : ℝ)| ≤ (D : ℝ) by
        push_cast [D]
        linarith [abs_nonneg ((f z).1 : ℝ)])
    exact ⟨abs_le.mp h₁, abs_le.mp h₂⟩
  filter_upwards [(A.eventually_all).2 fun u _ => (W.eventually_all).2 fun v _ => h u v]
    with z hz u hu v hv
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
  exact hz u hu w hw

end
end TiltedIsing.Impl.Transfer
end
