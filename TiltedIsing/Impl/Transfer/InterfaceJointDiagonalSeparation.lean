-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.ConditionalLocalityBallGeometry
import TiltedIsing.Impl.Lozenge.GeometryPeriodicWrappingArea
import TiltedIsing.Impl.Lozenge.GeometryPeriodicNetRoot

/-! # Separation of fixed observation windows on large diagonal tori -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Metric TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical

/-- Fixed sets of black triangles retain covering-plane separation in the
large-volume limit, with a loss of at most two units per triangle from
passing from anchors to their closed regions (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointWindows_separated_eventually
    (Θ : ℕ+ → ℕ+ × ℕ+) (A B : Finset (ℤ × ℤ)) (s : ℝ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, s + 4 ≤
      dist (diagonalEuclidean (latticePoint a)) (diagonalEuclidean (latticePoint b))) :
    ∀ᶠ n : ℕ in atTop,
      let m := n.succPNat
      let tri := fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
      SosTriangleSetsSeparated (A.image tri) (B.image tri) s := by
  have hfar (a : A) (b : B) : ∀ᶠ n : ℕ in atTop,
      2 * dist (diagonalEuclidean (latticePoint a.1)) (diagonalEuclidean (latticePoint b.1)) ≤
        (n.succPNat : ℝ) / 3 := by
    obtain ⟨N, hN⟩ := exists_nat_ge
      (6 * dist (diagonalEuclidean (latticePoint a.1)) (diagonalEuclidean (latticePoint b.1)))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hin : (N : ℝ) ≤ (n.succPNat : ℝ) := by exact_mod_cast (show N ≤ n + 1 by omega)
    linarith
  have hlarge : ∀ᶠ n : ℕ in atTop, ∀ a : A, ∀ b : B,
      2 * dist (diagonalEuclidean (latticePoint a.1)) (diagonalEuclidean (latticePoint b.1)) ≤
        (n.succPNat : ℝ) / 3 :=
    eventually_all.mpr fun a => eventually_all.mpr (hfar a)
  filter_upwards [hlarge] with n hn
  let m := n.succPNat
  let a := (Θ m).1
  let b := (Θ m).2
  dsimp only
  intro x hx y hy p hp q hq
  obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
  rw [quotientTriangleRegion_projection] at hp hq
  obtain ⟨u, hu, rfl⟩ := hp
  obtain ⟨v, hv, rfl⟩ := hq
  let X := diagonalEuclideanEquiv (latticePoint x₀)
  let Y := diagonalEuclideanEquiv (latticePoint y₀)
  let U := diagonalEuclideanEquiv u
  let V := diagonalEuclideanEquiv v
  let proj := orthonormalTorusProjection m a b
  have hXY : flatTorusDist m a b (proj X) (proj Y) = dist X Y :=
    flatTorusDist_projection_eq_of_small m a b X Y ((hn ⟨x₀, hx₀⟩ ⟨y₀, hy₀⟩).trans
      (flatTorusSystole_ge_third m a b))
  have hXU : flatTorusDist m a b (proj X) (proj U) ≤ 2 := by
    apply (flatTorusDist_projection_le m a b X U).trans
    rw [dist_comm]
    exact triangleRegion_anchor_dist_le_two (blackVertex x₀) hu
  have hVY : flatTorusDist m a b (proj V) (proj Y) ≤ 2 :=
    (flatTorusDist_projection_le m a b V Y).trans
      (triangleRegion_anchor_dist_le_two (blackVertex y₀) hv)
  have htri : flatTorusDist m a b (proj X) (proj Y) ≤
      flatTorusDist m a b (proj X) (proj U) + flatTorusDist m a b (proj U) (proj V) +
        flatTorusDist m a b (proj V) (proj Y) := by
    exact dist_triangle4 _ _ _ _
  have hsep' : s + 4 ≤ dist X Y := hsep x₀ hx₀ y₀ hy₀
  have hresult : s ≤ flatTorusDist m a b (proj U) (proj V) := by linarith
  simpa only [proj, U, V, orthonormalTorusProjection_diagonalEuclidean] using hresult

/-- Square-coordinate separation (r) implies covered-triangle separation
at the natural radius `r / 3 - 4` once the period is large. -/
theorem interfaceJointWindows_separated_eventually_of_norm
    (Θ : ℕ+ → ℕ+ × ℕ+) (A B : Finset (ℤ × ℤ)) (r : ℕ)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, (r : ℝ) ≤ ‖a - b‖) :
    ∀ᶠ n : ℕ in atTop,
      let m := n.succPNat
      let tri := fun x => quotientHex (diagonalLattice m (Θ m).1 (Θ m).2) (blackVertex x)
      SosTriangleSetsSeparated (A.image tri) (B.image tri) ((r / 3 - 4 : ℕ) : ℝ) := by
  by_cases hr : 4 ≤ r / 3
  · apply interfaceJointWindows_separated_eventually
    intro a ha b hb
    have hd := (periodDistance_comparison true (latticePoint a) (latticePoint b)).1
    rw [periodDistance_eq_orthonormal_dist] at hd
    have hnorm : ‖a - b‖ ≤ coordinateLength (latticePoint a - latticePoint b) := by
      rw [Prod.norm_def]
      change max ‖a.1 - b.1‖ ‖a.2 - b.2‖ ≤
        |(a.1 : ℝ) - b.1| + |(a.2 : ℝ) - b.2|
      rw [Int.norm_eq_abs, Int.norm_eq_abs, Int.cast_sub, Int.cast_sub]
      exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
    have hdiv : ((r / 3 : ℕ) : ℝ) * 3 ≤ (r : ℝ) := by
      exact_mod_cast (show r / 3 * 3 ≤ r by omega)
    rw [Nat.cast_sub hr]
    push_cast
    change coordinateLength (latticePoint a - latticePoint b) / 3 ≤
      dist (diagonalEuclidean (latticePoint a)) (diagonalEuclidean (latticePoint b)) at hd
    linarith [(hsep a ha b hb).trans hnorm]
  · have hr' : r / 3 - 4 = 0 := by omega
    rw [hr', Nat.cast_zero]
    exact Eventually.of_forall fun _ x _ y _ p _ q _ => by
      exact dist_nonneg (x := orthonormalTorusEquiv _ _ _ p)
        (y := orthonormalTorusEquiv _ _ _ q)

/-- A good square-coordinate window lies in the physical half-ball for
`r ≥ 25`, including the entire closed region of every observed triangle
(Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]). -/
theorem interfaceJointWindow_subset_halfBall
    (n a b : ℕ+) (A : Finset (ℤ × ℤ)) (r : ℕ) (hr : 25 ≤ r)
    (hgood : ∀ x ∈ A, 2 * (|x.1| + |x.2|) ≤ (r : ℤ)) :
    A.image (fun x => quotientHex (diagonalLattice n a b) (blackVertex x)) ⊆
      sosTriangleBall n a b (flatTorusProjection n a b 0) ((r : ℝ) / 2) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
  let : Fintype (QuotientHexVertex (diagonalLattice n a b)) := Fintype.ofFinite _
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [quotientTriangleRegion_projection, flatTorusBall_eq_dist]
  rintro _ ⟨z, hz, rfl⟩
  let O := diagonalEuclideanEquiv 0
  let P := diagonalEuclideanEquiv (latticePoint p)
  let Z := diagonalEuclideanEquiv z
  let π := orthonormalTorusProjection n a b
  have hZP := triangleRegion_anchor_dist_le_two (blackVertex p) hz
  have hpdist : dist P O ≤ (5 / 6 : ℝ) * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) := by
    have hsq := diagonalEuclidean_dist_sq (latticePoint p) 0
    change dist P O ^ 2 = _ at hsq
    simp only [triangularDistanceSq, latticePoint, Prod.fst_zero, Prod.snd_zero, sub_zero] at hsq
    have hprod := neg_abs_le ((p.1 : ℝ) * (p.2 : ℝ))
    rw [abs_mul] at hprod
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_abs (p.1 : ℝ), sq_abs (p.2 : ℝ),
      mul_nonneg (abs_nonneg (p.1 : ℝ)) (abs_nonneg (p.2 : ℝ))]
  have hp' : 2 * (|(p.1 : ℝ)| + |(p.2 : ℝ)|) ≤ (r : ℝ) := by
    exact_mod_cast hgood p hp
  have hr' : (25 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdist := (flatTorusDist_projection_le n a b Z O).trans (dist_triangle Z P O)
  have hresult : flatTorusDist n a b (π Z) (π O) < (r : ℝ) / 2 := by
    change dist Z P ≤ 2 at hZP
    change flatTorusDist n a b (π Z) (π O) ≤ dist Z P + dist P O at hdist
    linarith
  simpa only [Set.mem_ofPred_eq, π, Z, O, orthonormalTorusProjection_diagonalEuclidean] using hresult

end TiltedIsing.Impl.Transfer
