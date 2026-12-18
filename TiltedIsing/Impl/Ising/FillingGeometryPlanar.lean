-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.FillingGeometry

import Mathlib.Tactic

/-!
# Planar contour filling geometry

The planar case of the proof of Proposition 6.25 [`prop:ising-contour-kernel`], with
`ell(x) = (x₁+x₂+x₃)/3`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- The disagreement plaquettes of a planar filling. -/
def planarFillingBoundary (F : Cube → Bool) : Set Bond :=
  {b | F b.1 ≠ F (b.1 + TiltedIsing.unitVec b.2)}

/-- The plaquette adjacency graph in the plane. -/
def planarPlaquetteGraph : SimpleGraph Bond :=
  SimpleGraph.fromRel TiltedIsing.PlaquetteAdj

/-- A planar finite contour and its zero-end filling, using the height
`(x₁+x₂+x₃)/3` from the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
structure PlanarContour where
  filling : Cube → Bool
  filling_finite : {x | filling x = true}.Finite
  boundary_nonempty : (planarFillingBoundary filling).Nonempty
  boundary_finite : (planarFillingBoundary filling).Finite
  boundary_connected :
    ((planarPlaquetteGraph).induce (planarFillingBoundary filling)).Connected

/-- The number of plaquettes in a planar contour. -/
noncomputable def planarContourSize (γ : PlanarContour) : ℕ :=
  (planarFillingBoundary γ.filling).ncard

/-- Planar ℓ∞ distance. -/
def planarDistanceWithin (x y : Cube) (r : ℕ) : Prop :=
  |x.1 - y.1| ≤ r ∧ |x.2.1 - y.2.1| ≤ r ∧ |x.2.2 - y.2.2| ≤ r

/-- Planar ℓ∞ distance bounded by a real radius. -/
def planarDistanceBound (x y : Cube) (R : ℝ) : Prop :=
  |((x.1 - y.1 : ℤ) : ℝ)| ≤ R ∧ |((x.2.1 - y.2.1 : ℤ) : ℝ)| ≤ R ∧
    |((x.2.2 - y.2.2 : ℤ) : ℝ)| ≤ R

theorem planarDistanceWithin_to_bound {x y : Cube} {r : ℕ}
    (h : planarDistanceWithin x y r) : planarDistanceBound x y (r : ℝ) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, by exact_mod_cast h₃⟩

/-- The planar diagonal height from the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
noncomputable def planarDiagonalHeight (x : Cube) : ℝ :=
  ((x.1 + x.2.1 + x.2.2 : ℤ) : ℝ) / 3

/-- The raw diagonal ray in the planar carrier. -/
def planarDiagonalRay (q : Cube) (k : ℕ) : Cube :=
  q + (k : ℤ) • (1, 1, 1)

/-- The ray toward the lower planar end. -/
def planarNegativeDiagonalRay (q : Cube) (k : ℕ) : Cube :=
  q + (-(k : ℤ)) • (1, 1, 1)

private theorem planarRay_injective (q : Cube) : Function.Injective (planarDiagonalRay q) := by
  intro k l h
  have hfirst := congrArg (fun x : Cube => x.1) h
  simp [planarDiagonalRay, Prod.smul_def] at hfirst
  exact_mod_cast hfirst

private theorem planarNegativeRay_injective (q : Cube) :
    Function.Injective (planarNegativeDiagonalRay q) := by
  intro k l h
  have hfirst := congrArg (fun x : Cube => x.1) h
  simp [planarNegativeDiagonalRay, Prod.smul_def] at hfirst
  exact_mod_cast hfirst

private theorem planar_finite_support_ray_false (F : Cube → Bool)
    (hF : {x | F x = true}.Finite) (q : Cube) :
    ∃ k : ℕ, F (planarDiagonalRay q k) = false := by
  classical
  by_contra h
  have hall : ∀ k : ℕ, planarDiagonalRay q k ∈ {x | F x = true} := by
    intro k
    simp only [Set.mem_setOf_eq]
    cases hv : F (planarDiagonalRay q k) with
    | false => exact (h ⟨k, hv⟩).elim
    | true => rfl
  have hinf := Set.infinite_of_injective_forall_mem (planarRay_injective q) hall
  obtain ⟨x, hx, hxnot⟩ := hinf.exists_notMem_finite hF
  exact hxnot hx

private theorem planar_finite_support_negative_ray_false (F : Cube → Bool)
    (hF : {x | F x = true}.Finite) (q : Cube) :
    ∃ k : ℕ, F (planarNegativeDiagonalRay q k) = false := by
  classical
  by_contra h
  have hall : ∀ k : ℕ, planarNegativeDiagonalRay q k ∈ {x | F x = true} := by
    intro k
    simp only [Set.mem_setOf_eq]
    cases hv : F (planarNegativeDiagonalRay q k) with
    | false => exact (h ⟨k, hv⟩).elim
    | true => rfl
  have hinf := Set.infinite_of_injective_forall_mem (planarNegativeRay_injective q) hall
  obtain ⟨x, hx, hxnot⟩ := hinf.exists_notMem_finite hF
  exact hxnot hx

private theorem planarDiagonalHeight_add (x y : Cube) :
    planarDiagonalHeight (x + y) = planarDiagonalHeight x + planarDiagonalHeight y := by
  simp [planarDiagonalHeight, Prod.add_def]
  ring

private theorem planarDiagonalHeight_unitVec (i : Fin 3) :
    planarDiagonalHeight (TiltedIsing.unitVec i) = 1 / 3 := by
  fin_cases i <;> norm_num [planarDiagonalHeight, TiltedIsing.unitVec]

private theorem planarDiagonalRay_height (q : Cube) (k : ℕ) :
    planarDiagonalHeight (planarDiagonalRay q k) = planarDiagonalHeight q + k := by
  rw [planarDiagonalRay, planarDiagonalHeight_add]
  simp [planarDiagonalHeight, Prod.smul_def]
  push_cast
  ring

private theorem planarNegativeDiagonalRay_height (q : Cube) (k : ℕ) :
    planarDiagonalHeight (planarNegativeDiagonalRay q k) = planarDiagonalHeight q - k := by
  rw [planarNegativeDiagonalRay, planarDiagonalHeight_add]
  simp [planarDiagonalHeight, Prod.smul_def]
  push_cast
  ring

private theorem planarDiagonalStep_crossing (F : Cube → Bool) (q : Cube)
    (hchange : F q ≠ F (q + (1, 1, 1))) :
    (q, 0) ∈ planarFillingBoundary F ∨
      (q + TiltedIsing.unitVec 0, 1) ∈ planarFillingBoundary F ∨
      (q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1, 2) ∈
        planarFillingBoundary F := by
  let q₁ := q + TiltedIsing.unitVec 0
  let q₂ := q₁ + TiltedIsing.unitVec 1
  have hlast : q₂ + TiltedIsing.unitVec 2 = q + (1, 1, 1) := by
    dsimp [q₂, q₁]
    ext <;> simp [TiltedIsing.unitVec]
  by_cases h0 : F q ≠ F q₁
  · left
    change F q ≠ F (q + TiltedIsing.unitVec 0)
    exact h0
  · have heq0 : F q = F q₁ := by
      by_contra hne
      exact h0 hne
    by_cases h1 : F q₁ ≠ F q₂
    · right
      left
      change F q₁ ≠ F (q₁ + TiltedIsing.unitVec 1)
      exact h1
    · have heq1 : F q₁ = F q₂ := by
        by_contra hne
        exact h1 hne
      by_cases h2 : F q₂ ≠ F (q₂ + TiltedIsing.unitVec 2)
      · right
        right
        change F (q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) ≠
          F ((q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) +
            TiltedIsing.unitVec 2)
        exact h2
      · have heq2 : F q₂ = F (q₂ + TiltedIsing.unitVec 2) := by
          by_contra hne
          exact h2 hne
        have hfinish : F q = F (q + (1, 1, 1)) := by
          calc
            F q = F q₁ := heq0
            _ = F q₂ := heq1
            _ = F (q₂ + TiltedIsing.unitVec 2) := heq2
            _ = F (q + (1, 1, 1)) := by rw [hlast]
        exact (hchange hfinish).elim

/-- A diagonal step crossing contains a boundary plaquette within one unit of its lower end,
whose planar height is between the two endpoints. -/
private theorem planarDiagonalStep_faceBounds (F : Cube → Bool) (q : Cube)
    (hchange : F q ≠ F (q + (1, 1, 1))) :
    ∃ p ∈ planarFillingBoundary F,
      planarDistanceWithin q p.1 1 ∧ planarDiagonalHeight q ≤ planarDiagonalHeight p.1 ∧
        planarDiagonalHeight p.1 ≤ planarDiagonalHeight (q + (1, 1, 1)) := by
  have htop : planarDiagonalHeight (q + (1, 1, 1)) = planarDiagonalHeight q + 1 := by
    rw [planarDiagonalHeight_add]
    norm_num [planarDiagonalHeight]
  rcases planarDiagonalStep_crossing F q hchange with hp0 | hp1 | hp2
  · refine ⟨(q, 0), hp0, ?_, ?_⟩
    · exact ⟨by simp, by simp, by simp⟩
    · constructor
      · rfl
      · rw [htop]
        linarith
  · have hface : planarDiagonalHeight (q + TiltedIsing.unitVec 0) =
      planarDiagonalHeight q + 1 / 3 := by
      rw [planarDiagonalHeight_add, planarDiagonalHeight_unitVec]
    refine ⟨(q + TiltedIsing.unitVec 0, 1), hp1, ?_, ?_⟩
    · simp [planarDistanceWithin, TiltedIsing.unitVec]
    · rw [hface, htop]
      constructor <;> norm_num
  · have hface : planarDiagonalHeight
        (q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1) =
      planarDiagonalHeight q + 2 / 3 := by
      rw [planarDiagonalHeight_add, planarDiagonalHeight_add,
        planarDiagonalHeight_unitVec, planarDiagonalHeight_unitVec]
      ring
    refine ⟨(q + TiltedIsing.unitVec 0 + TiltedIsing.unitVec 1, 2), hp2, ?_, ?_⟩
    · simp [planarDistanceWithin, TiltedIsing.unitVec]
    · rw [hface, htop]
      constructor <;> norm_num

private theorem planarDistanceWithin_self (x : Cube) (r : ℕ) :
    planarDistanceWithin x x r := by
  simp [planarDistanceWithin]

theorem planarDistanceWithin_mono {x y : Cube} {r s : ℕ}
    (h : planarDistanceWithin x y r) (hrs : r ≤ s) :
    planarDistanceWithin x y s := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨h₁.trans (by exact_mod_cast hrs), h₂.trans (by exact_mod_cast hrs),
    h₃.trans (by exact_mod_cast hrs)⟩

private theorem planarDistanceWithin_symm {x y : Cube} {r : ℕ}
    (h : planarDistanceWithin x y r) : planarDistanceWithin y x r := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by simpa [abs_sub_comm] using h₁, by simpa [abs_sub_comm] using h₂,
    by simpa [abs_sub_comm] using h₃⟩

private theorem planarDistanceWithin_triangle {x y z : Cube} {r s : ℕ}
    (hxy : planarDistanceWithin x y r) (hyz : planarDistanceWithin y z s) :
    planarDistanceWithin x z (r + s) := by
  rcases hxy with ⟨hxy₁, hxy₂, hxy₃⟩
  rcases hyz with ⟨hyz₁, hyz₂, hyz₃⟩
  refine ⟨?_, ?_, ?_⟩
  · have heq : x.1 - z.1 = (x.1 - y.1) + (y.1 - z.1) := by ring
    rw [heq]
    calc
      |x.1 - y.1 + (y.1 - z.1)| ≤ |x.1 - y.1| + |y.1 - z.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₁ hyz₁
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.1 - z.2.1 = (x.2.1 - y.2.1) + (y.2.1 - z.2.1) := by ring
    rw [heq]
    calc
      |x.2.1 - y.2.1 + (y.2.1 - z.2.1)| ≤
          |x.2.1 - y.2.1| + |y.2.1 - z.2.1| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₂ hyz₂
      _ = ((r + s : ℕ) : ℤ) := by simp
  · have heq : x.2.2 - z.2.2 = (x.2.2 - y.2.2) + (y.2.2 - z.2.2) := by ring
    rw [heq]
    calc
      |x.2.2 - y.2.2 + (y.2.2 - z.2.2)| ≤
          |x.2.2 - y.2.2| + |y.2.2 - z.2.2| := abs_add_le _ _
      _ ≤ (r : ℤ) + (s : ℤ) := add_le_add hxy₃ hyz₃
      _ = ((r + s : ℕ) : ℤ) := by simp

private theorem planarDistanceWithin_add {x : Cube} (v : Cube) (r : ℕ)
    (h₁ : |v.1| ≤ r) (h₂ : |v.2.1| ≤ r) (h₃ : |v.2.2| ≤ r) :
    planarDistanceWithin x (x + v) r := by
  refine ⟨?_, ?_, ?_⟩
  · have heq : x.1 - (x + v).1 = -v.1 := by
      change x.1 - (x.1 + v.1) = -v.1
      omega
    rw [heq]
    simpa using h₁
  · have heq : x.2.1 - (x + v).2.1 = -v.2.1 := by
      change x.2.1 - (x.2.1 + v.2.1) = -v.2.1
      omega
    rw [heq]
    simpa using h₂
  · have heq : x.2.2 - (x + v).2.2 = -v.2.2 := by
      change x.2.2 - (x.2.2 + v.2.2) = -v.2.2
      omega
    rw [heq]
    simpa using h₃

private theorem planarDiagonalRay_distance (q : Cube) (k : ℕ) :
    planarDistanceWithin q (planarDiagonalRay q k) k := by
  change planarDistanceWithin q (q + (k : ℤ) • (1, 1, 1)) k
  apply planarDistanceWithin_add
  all_goals simp [Prod.smul_def]

private theorem planarPlaquetteAdj_symm {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : TiltedIsing.PlaquetteAdj q p := by
  rcases h with ⟨hne, c, i, j, hij, hp, hq⟩
  exact ⟨hne.symm, c, i, j, hij, hq, hp⟩

private theorem planarDiagonalHeight_lipschitz (x y : Cube) :
    |planarDiagonalHeight x - planarDiagonalHeight y| ≤
      (cubeL1Distance x y : ℝ) := by
  have hdiff : planarDiagonalHeight x - planarDiagonalHeight y =
      (((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ) +
        ((x.2.2 - y.2.2 : ℤ) : ℝ)) / 3 := by
    simp [planarDiagonalHeight]
    push_cast
    ring
  rw [hdiff]
  have hthree : (0 : ℝ) < 3 := by norm_num
  have hsum : |((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ) +
      ((x.2.2 - y.2.2 : ℤ) : ℝ)| ≤
      |((x.1 - y.1 : ℤ) : ℝ)| + |((x.2.1 - y.2.1 : ℤ) : ℝ)| +
        |((x.2.2 - y.2.2 : ℤ) : ℝ)| := by
    calc
      |((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ) +
          ((x.2.2 - y.2.2 : ℤ) : ℝ)| ≤
          |((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ)| +
            |((x.2.2 - y.2.2 : ℤ) : ℝ)| := abs_add_le _ _
      _ ≤ _ := by
        exact add_le_add (abs_add_le
          ((x.1 - y.1 : ℤ) : ℝ) ((x.2.1 - y.2.1 : ℤ) : ℝ)) le_rfl
  calc
    |(((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ) +
        ((x.2.2 - y.2.2 : ℤ) : ℝ)) / 3|
        ≤ |((x.1 - y.1 : ℤ) : ℝ) + ((x.2.1 - y.2.1 : ℤ) : ℝ) +
          ((x.2.2 - y.2.2 : ℤ) : ℝ)| := by
          rw [abs_div, abs_of_pos hthree]
          exact div_le_self (abs_nonneg _) (by norm_num)
    _ ≤ |((x.1 - y.1 : ℤ) : ℝ)| + |((x.2.1 - y.2.1 : ℤ) : ℝ)| +
          |((x.2.2 - y.2.2 : ℤ) : ℝ)| := hsum
    _ = (cubeL1Distance x y : ℝ) := by
          simp [cubeL1Distance, Int.cast_abs]

private theorem planarPlaquetteAdj_distance_le_two {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) : planarDistanceWithin p.1 q.1 2 := by
  have hbase := plaquetteAdj_base_l1_le_two h
  unfold cubeL1Distance at hbase
  refine ⟨?_, ?_, ?_⟩
  · have hy : 0 ≤ |p.1.2.1 - q.1.2.1| := abs_nonneg _
    have hz : 0 ≤ |p.1.2.2 - q.1.2.2| := abs_nonneg _
    have h0 : |p.1.1 - q.1.1| ≤ 2 := by linarith
    simpa using h0
  · have hx : 0 ≤ |p.1.1 - q.1.1| := abs_nonneg _
    have hz : 0 ≤ |p.1.2.2 - q.1.2.2| := abs_nonneg _
    have h1 : |p.1.2.1 - q.1.2.1| ≤ 2 := by linarith
    simpa using h1
  · have hx : 0 ≤ |p.1.1 - q.1.1| := abs_nonneg _
    have hy : 0 ≤ |p.1.2.1 - q.1.2.1| := abs_nonneg _
    have h2 : |p.1.2.2 - q.1.2.2| ≤ 2 := by linarith
    simpa using h2

private theorem planarPlaquetteAdj_height_step {p q : Bond}
    (h : TiltedIsing.PlaquetteAdj p q) :
    |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤ 2 := by
  have hbase := plaquetteAdj_base_l1_le_two h
  have hbaseR : (cubeL1Distance p.1 q.1 : ℝ) ≤ 2 := by exact_mod_cast hbase
  exact (planarDiagonalHeight_lipschitz p.1 q.1).trans hbaseR

private theorem planarDistance_walk_bound {V : Type*} {G : SimpleGraph V}
    (f : V → Cube) : ∀ {u v : V} (w : G.Walk u v),
      (∀ {x y : V}, G.Adj x y → planarDistanceWithin (f x) (f y) 2) →
        planarDistanceWithin (f u) (f v) (2 * w.length) := by
  intro u v w
  induction w with
  | nil => intro _; simp [planarDistanceWithin]
  | @cons u v z hadj w ih =>
      intro hstep
      have hsum := planarDistanceWithin_triangle (hstep hadj) (ih hstep)
      have hrad : 2 + 2 * w.length = 2 * (1 + w.length) := by omega
      rw [hrad] at hsum
      simpa [SimpleGraph.Walk.length_cons, Nat.add_comm] using hsum

/-- A connected planar contour of size `m` has lower-cube anchor diameter at most `2m`. -/
theorem planarContour_diameter (γ : PlanarContour) :
    ∀ p ∈ planarFillingBoundary γ.filling,
    ∀ q ∈ planarFillingBoundary γ.filling,
      planarDistanceWithin p.1 q.1 (2 * planarContourSize γ) := by
  classical
  intro p hp q hq
  let S := planarFillingBoundary γ.filling
  let G := planarPlaquetteGraph
  let H := G.induce S
  letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
  letI : Fintype (↥S) := Fintype.ofFinite (↥S)
  have hconn : H.Connected := by simpa [H, G, S] using γ.boundary_connected
  obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hstep : ∀ {x y : {x // x ∈ S}}, H.Adj x y →
      planarDistanceWithin x.1.1 y.1.1 2 := by
    intro x y hadj
    rcases hadj with ⟨hne, hrel⟩
    rcases hrel with hxy | hyx
    · exact planarPlaquetteAdj_distance_le_two hxy
    · change TiltedIsing.PlaquetteAdj y.1 x.1 at hyx
      exact planarDistanceWithin_symm (planarPlaquetteAdj_distance_le_two hyx)
  have hwalk := @planarDistance_walk_bound {x // x ∈ S} H
    (fun x => x.1.1) ⟨p, hp⟩ ⟨q, hq⟩ w hstep
  have hlen : w.length < Fintype.card {x // x ∈ S} := hw.length_lt
  have hcard : Fintype.card {x // x ∈ S} = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hlen' : w.length ≤ planarContourSize γ := by
    calc
      w.length ≤ Fintype.card {x // x ∈ S} := Nat.le_of_lt hlen
      _ = S.ncard := hcard
      _ = planarContourSize γ := by simp [planarContourSize, S]
  exact planarDistanceWithin_mono hwalk (Nat.mul_le_mul_left 2 hlen')

/-- The planar diagonal-height range of a connected contour is bounded by twice its size. -/
theorem planarContour_heightRange (γ : PlanarContour) :
    ∀ p ∈ planarFillingBoundary γ.filling,
    ∀ q ∈ planarFillingBoundary γ.filling,
      |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤
        2 * (planarContourSize γ : ℝ) := by
  classical
  intro p hp q hq
  let S := planarFillingBoundary γ.filling
  let G := planarPlaquetteGraph
  let H := G.induce S
  letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
  letI : Fintype (↥S) := Fintype.ofFinite (↥S)
  have hconn : H.Connected := by simpa [H, G, S] using γ.boundary_connected
  obtain ⟨w, hw⟩ := hconn.exists_isPath ⟨p, hp⟩ ⟨q, hq⟩
  have hstep : ∀ {x y : {x // x ∈ S}}, H.Adj x y →
      |planarDiagonalHeight x.1.1 - planarDiagonalHeight y.1.1| ≤ 2 := by
    intro x y hadj
    rcases hadj with ⟨hne, hrel⟩
    rcases hrel with hxy | hyx
    · exact planarPlaquetteAdj_height_step hxy
    · change TiltedIsing.PlaquetteAdj y.1 x.1 at hyx
      simpa [abs_sub_comm] using planarPlaquetteAdj_height_step hyx
  let hSub : {x // x ∈ S} → ℝ := fun x => planarDiagonalHeight x.1.1
  have hwalk := @height_walk_difference_bound {x // x ∈ S} H hSub
    ⟨p, hp⟩ ⟨q, hq⟩ w hstep
  have hwalk' : |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤ 2 * w.length := by
    simpa [hSub] using hwalk
  have hlen : w.length < Fintype.card {x // x ∈ S} := hw.length_lt
  have hcard : Fintype.card {x // x ∈ S} = S.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have hlen' : w.length ≤ planarContourSize γ := by
    calc
      w.length ≤ Fintype.card {x // x ∈ S} := Nat.le_of_lt hlen
      _ = S.ncard := hcard
      _ = planarContourSize γ := by simp [planarContourSize, S]
  calc
    |planarDiagonalHeight p.1 - planarDiagonalHeight q.1| ≤ 2 * w.length := hwalk'
    _ ≤ 2 * planarContourSize γ := by exact_mod_cast Nat.mul_le_mul_left 2 hlen'

private theorem planarDiagonalRay_succ (q : Cube) (k : ℕ) :
    planarDiagonalRay q (k + 1) = planarDiagonalRay q k + (1, 1, 1) := by
  unfold planarDiagonalRay
  ext <;> simp [Prod.smul_def, Nat.cast_succ] <;> ring

private theorem planarNegativeDiagonalRay_succ (q : Cube) (k : ℕ) :
    planarNegativeDiagonalRay q k = planarNegativeDiagonalRay q (k + 1) + (1, 1, 1) := by
  unfold planarNegativeDiagonalRay
  ext <;> simp [Prod.smul_def, Nat.cast_succ] <;> ring

/-- Every filled planar cube is within `5m` of a contour plaquette. The two rays to infinity
show that its height is within the contour range, and a first upper crossing then gives the
distance estimate. -/
theorem planarContour_filledCube_near (γ : PlanarContour) (x : Cube)
    (hx : γ.filling x = true) :
    ∃ p ∈ planarFillingBoundary γ.filling,
      planarDistanceWithin x p.1 (5 * planarContourSize γ) := by
  classical
  let S := planarFillingBoundary γ.filling
  obtain ⟨p₀, hp₀⟩ := γ.boundary_nonempty
  let m := planarContourSize γ
  have hmpos : 0 < m := by
    dsimp [m, planarContourSize]
    letI : Finite (↥S) := Set.finite_coe_iff.mpr (by simpa [S] using γ.boundary_finite)
    letI : Fintype (↥S) := Fintype.ofFinite (↥S)
    have hne : Nonempty (↥S) := ⟨⟨p₀, hp₀⟩⟩
    have hcard : 0 < Fintype.card (↥S) := Fintype.card_pos_iff.mpr hne
    have hcard' : Fintype.card (↥S) = S.ncard := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rw [← hcard']
    exact hcard
  have hmle : 1 ≤ m := Nat.succ_le_iff.mpr hmpos
  have hrange (p : Bond) (hp : p ∈ S) :
      |planarDiagonalHeight p.1 - planarDiagonalHeight p₀.1| ≤ 2 * (m : ℝ) := by
    simpa [S, m] using planarContour_heightRange γ p hp p₀ hp₀
  have hxLower : planarDiagonalHeight x ≥ planarDiagonalHeight p₀.1 - 2 * (m : ℝ) := by
    by_contra h
    have hlow : planarDiagonalHeight x < planarDiagonalHeight p₀.1 - 2 * (m : ℝ) := by
      linarith
    obtain ⟨k, hk⟩ := planar_finite_support_negative_ray_false γ.filling
      γ.filling_finite x
    have h0 : γ.filling (planarNegativeDiagonalRay x 0) = true := by
      simpa [planarNegativeDiagonalRay] using hx
    obtain ⟨i, hi, hchange⟩ := matchingCylinderBool_sequence_change
      (F := fun j => γ.filling (planarNegativeDiagonalRay x j)) h0 hk
    have hstep : γ.filling (planarNegativeDiagonalRay x (i + 1)) ≠
        γ.filling (planarNegativeDiagonalRay x (i + 1) + (1, 1, 1)) := by
      rw [← planarNegativeDiagonalRay_succ x i]
      exact hchange.symm
    obtain ⟨p, hp, _, hpLower, hpUpper⟩ :=
      planarDiagonalStep_faceBounds γ.filling (planarNegativeDiagonalRay x (i + 1)) hstep
    have hray := planarNegativeDiagonalRay_height x (i + 1)
    have hboundary := (abs_le.mp (hrange p hp)).1
    have hlow' : planarDiagonalHeight x < planarDiagonalHeight p₀.1 - 2 * (m : ℝ) := hlow
    have hhigh : planarNegativeDiagonalRay x (i + 1) + (1, 1, 1) =
        planarNegativeDiagonalRay x i := by
      symm
      exact planarNegativeDiagonalRay_succ x i
    have hrayHigh := planarNegativeDiagonalRay_height x i
    rw [hhigh, hrayHigh] at hpUpper
    linarith
  obtain ⟨k, hk⟩ := planar_finite_support_ray_false γ.filling γ.filling_finite x
  have h0 : γ.filling (planarDiagonalRay x 0) = true := by
    simpa [planarDiagonalRay] using hx
  obtain ⟨i, hi, hchange⟩ := matchingCylinderBool_sequence_change
    (F := fun j => γ.filling (planarDiagonalRay x j)) h0 hk
  have hstep : γ.filling (planarDiagonalRay x i) ≠
      γ.filling (planarDiagonalRay x i + (1, 1, 1)) := by
    rw [← planarDiagonalRay_succ x i]
    exact hchange
  obtain ⟨p, hp, hnear, hpLower, hpUpper⟩ :=
    planarDiagonalStep_faceBounds γ.filling (planarDiagonalRay x i) hstep
  have hray := planarDiagonalRay_height x i
  have hboundary := (abs_le.mp (hrange p hp)).2
  have hiR : (i : ℝ) ≤ 4 * (m : ℝ) := by
    rw [hray] at hpLower
    linarith [hxLower]
  have hiNat : i ≤ 4 * m := by exact_mod_cast hiR
  have hdist₁ := planarDiagonalRay_distance x i
  have hdist₂ := planarDistanceWithin_triangle hdist₁ hnear
  have hrad : i + 1 ≤ 5 * m := by omega
  exact ⟨p, hp, planarDistanceWithin_mono hdist₂ hrad⟩

/-- The planar filling and its contour plaquette anchors. -/
def planarContourRegion (γ : PlanarContour) : Set Cube :=
  {x | γ.filling x = true} ∪ {x | ∃ p ∈ planarFillingBoundary γ.filling, x = p.1}

/-- Every point in the planar region is within `5m` of a contour plaquette. -/
theorem planarContourRegion_point_near (γ : PlanarContour) {x : Cube}
    (hx : x ∈ planarContourRegion γ) :
    ∃ p ∈ planarFillingBoundary γ.filling,
      planarDistanceWithin x p.1 (5 * planarContourSize γ) := by
  rcases hx with hfill | ⟨p, hp, hx⟩
  · exact planarContour_filledCube_near γ x hfill
  · subst x
    exact ⟨p, hp, planarDistanceWithin_self p.1 _⟩

/-- The planar filling and contour anchors have diameter at most `12m`. -/
theorem planarContourRegion_diameter (γ : PlanarContour) :
    ∀ x ∈ planarContourRegion γ,
    ∀ y ∈ planarContourRegion γ,
      planarDistanceWithin x y (12 * planarContourSize γ) := by
  intro x hx y hy
  obtain ⟨p, hp, hxp⟩ := planarContourRegion_point_near γ hx
  obtain ⟨q, hq, hyq⟩ := planarContourRegion_point_near γ hy
  have hpq := planarContour_diameter γ p hp q hq
  have hqy := planarDistanceWithin_symm hyq
  have hxpq := planarDistanceWithin_triangle hxp hpq
  have hxy := planarDistanceWithin_triangle hxpq hqy
  have hrad₁ : 5 * planarContourSize γ + 2 * planarContourSize γ =
      7 * planarContourSize γ := by omega
  have hrad₂ : 7 * planarContourSize γ + 5 * planarContourSize γ =
      12 * planarContourSize γ := by omega
  simpa [hrad₁, hrad₂] using hxy

end TiltedIsing.Impl.Ising

end
