-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Frozen.Defs.StarAdj
public import TiltedIsing.Frozen.Defs.UnitVec

/-!
# Basic square geometry and diagonal coordinates for Tetris

The source conventions are in §2 [`sec:tetris`]. Squares and cubes are
indexed by their lower corners. The lattice coordinates on the diagonal plane are the pair of
coordinate differences used by the source.
-/

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- Face adjacency of unit squares indexed by their lower corners (§2 [`sec:tetris`]). -/
def SqAdj (a b : ℤ × ℤ) : Prop :=
  Int.natAbs (a.1 - b.1) + Int.natAbs (a.2 - b.2) = 1

/-- Corner or edge adjacency of squares, equivalently distinct squares at sup-distance one
(§2 [`sec:tetris`]). -/
def SqStarAdj (a b : ℤ × ℤ) : Prop :=
  a ≠ b ∧ max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) = 1

/-- The graph of square `*`-adjacency (§2 [`sec:tetris`]). -/
def sqStarGraph : SimpleGraph (ℤ × ℤ) where
  Adj := SqStarAdj
  symm := ⟨by
    intro a b h
    rcases h with ⟨hne, hdist⟩
    refine ⟨hne.symm, ?_⟩
    have h₁ : Int.natAbs (b.1 - a.1) = Int.natAbs (a.1 - b.1) := by
      rw [show b.1 - a.1 = -(a.1 - b.1) by omega, Int.natAbs_neg]
    have h₂ : Int.natAbs (b.2 - a.2) = Int.natAbs (a.2 - b.2) := by
      rw [show b.2 - a.2 = -(a.2 - b.2) by omega, Int.natAbs_neg]
    rw [h₁, h₂]
    exact hdist
  ⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl
  ⟩

private def stepCoord (x y : ℤ) : ℤ :=
  if x < y then x + 1 else if y < x then x - 1 else x

private theorem natAbs_step_toward (x y : ℤ) (h : x ≠ y) :
    (stepCoord x y - y).natAbs + 1 = (x - y).natAbs := by
  by_cases hxy : x < y
  · have h₁ : 0 ≤ y - x := by omega
    have h₂ : 0 ≤ y - (x + 1) := by omega
    have hc₁ : ((y - x).natAbs : ℤ) = y - x := Int.natAbs_of_nonneg h₁
    have hc₂ : ((y - (x + 1)).natAbs : ℤ) = y - (x + 1) :=
      Int.natAbs_of_nonneg h₂
    have hn : (y - (x + 1)).natAbs + 1 = (y - x).natAbs := by omega
    rw [stepCoord, if_pos hxy]
    rw [show x + 1 - y = -(y - (x + 1)) by omega, Int.natAbs_neg]
    rw [show x - y = -(y - x) by omega, Int.natAbs_neg]
    exact hn
  · have hxy' : y < x := by omega
    have h₁ : 0 ≤ x - y := by omega
    have h₂ : 0 ≤ (x - 1) - y := by omega
    have hc₁ : ((x - y).natAbs : ℤ) = x - y := Int.natAbs_of_nonneg h₁
    have hc₂ : (((x - 1) - y).natAbs : ℤ) = (x - 1) - y := Int.natAbs_of_nonneg h₂
    have hn : ((x - 1) - y).natAbs + 1 = (x - y).natAbs := by omega
    rw [stepCoord, if_neg hxy, if_pos hxy']
    exact hn

private def stepSq (a b : ℤ × ℤ) : ℤ × ℤ :=
  (stepCoord a.1 b.1, stepCoord a.2 b.2)

private def supDistSq (a b : ℤ × ℤ) : ℕ :=
  max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

private theorem natAbs_step_coord (x y : ℤ) :
    (x - stepCoord x y).natAbs = if x = y then 0 else 1 := by
  by_cases hxy : x = y
  · subst y
    simp [stepCoord]
  · by_cases hlt : x < y
    · have h : x - (x + 1) = -1 := by omega
      simp [stepCoord, hlt, hxy, h]
    · have hgt : y < x := by omega
      have h : x - (x - 1) = 1 := by omega
      simp [stepCoord, hlt, hgt, hxy, h]

private theorem sqStep_adj (a b : ℤ × ℤ) (hne : a ≠ b) :
    SqStarAdj a (stepSq a b) := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  have hpair : x ≠ u ∨ y ≠ v := by
    by_contra h
    push_neg at h
    apply hne
    exact Prod.ext h.1 h.2
  have hne' : (x, y) ≠ (stepCoord x u, stepCoord y v) := by
    intro heq
    have hx : x = stepCoord x u := by simpa using congrArg Prod.fst heq
    have hy : y = stepCoord y v := by simpa using congrArg Prod.snd heq
    have hx₀ : (x - stepCoord x u).natAbs = 0 := by simp [sub_eq_zero.mpr hx]
    have hy₀ : (y - stepCoord y v).natAbs = 0 := by simp [sub_eq_zero.mpr hy]
    have hxu : x = u := by
      by_contra hn
      rw [natAbs_step_coord, if_neg hn] at hx₀
      norm_num at hx₀
    have hyv : y = v := by
      by_contra hn
      rw [natAbs_step_coord, if_neg hn] at hy₀
      norm_num at hy₀
    exact hne (Prod.ext hxu hyv)
  change SqStarAdj (x, y) (stepCoord x u, stepCoord y v)
  constructor
  · exact hne'
  · change max (x - stepCoord x u).natAbs (y - stepCoord y v).natAbs = 1
    rcases hpair with hx | hy
    · have h₂ : (y - stepCoord y v).natAbs ≤ 1 := by
        rw [natAbs_step_coord y v]
        split <;> omega
      rw [natAbs_step_coord x u, if_neg hx]
      rw [max_eq_left h₂]
    · have h₁ : (x - stepCoord x u).natAbs ≤ 1 := by
        rw [natAbs_step_coord x u]
        split <;> omega
      rw [natAbs_step_coord y v, if_neg hy]
      rw [max_eq_right h₁]

private theorem step_supDist (a b : ℤ × ℤ) (hne : a ≠ b) :
    supDistSq (stepSq a b) b + 1 = supDistSq a b := by
  rcases a with ⟨x, y⟩
  rcases b with ⟨u, v⟩
  let d₁ := (x - u).natAbs
  let d₂ := (y - v).natAbs
  let e₁ := (stepCoord x u - u).natAbs
  let e₂ := (stepCoord y v - v).natAbs
  have hpair : x ≠ u ∨ y ≠ v := by
    by_contra h
    push_neg at h
    apply hne
    exact Prod.ext h.1 h.2
  have hd₁ : e₁ + 1 = d₁ ∨ e₁ = 0 := by
    dsimp [e₁, d₁]
    by_cases hxu : x = u
    · subst u
      right
      simp [stepCoord]
    · left
      exact natAbs_step_toward x u hxu
  have hd₂ : e₂ + 1 = d₂ ∨ e₂ = 0 := by
    dsimp [e₂, d₂]
    by_cases hyv : y = v
    · subst v
      right
      simp [stepCoord]
    · left
      exact natAbs_step_toward y v hyv
  have hpos : 0 < max d₁ d₂ := by
    rcases hpair with hx | hy
    · have hd : 0 < d₁ := by
        dsimp [d₁]
        exact Int.natAbs_sub_pos_iff.mpr hx
      exact lt_of_lt_of_le hd (le_max_left _ _)
    · have hd : 0 < d₂ := by
        dsimp [d₂]
        exact Int.natAbs_sub_pos_iff.mpr hy
      exact lt_of_lt_of_le hd (le_max_right _ _)
  have he₁le : e₁ ≤ d₁ := by rcases hd₁ with h | h <;> omega
  have he₂le : e₂ ≤ d₂ := by rcases hd₂ with h | h <;> omega
  dsimp [supDistSq, stepSq, d₁, d₂, e₁, e₂]
  by_cases hle : (x - u).natAbs ≤ (y - v).natAbs
  · by_cases heq : (x - u).natAbs = (y - v).natAbs
    · have hpos₁ : 0 < (x - u).natAbs := by omega
      have hpos₂ : 0 < (y - v).natAbs := by omega
      have hxneq : x ≠ u := Int.natAbs_sub_pos_iff.mp hpos₁
      have hyneq : y ≠ v := Int.natAbs_sub_pos_iff.mp hpos₂
      have hx := natAbs_step_toward x u hxneq
      have hy := natAbs_step_toward y v hyneq
      rw [max_eq_right (by omega : (stepCoord x u - u).natAbs ≤
        (stepCoord y v - v).natAbs)]
      rw [max_eq_right hle]
      omega
    · have hlt : (x - u).natAbs < (y - v).natAbs := lt_of_le_of_ne hle heq
      have hyneq : y ≠ v := by
        intro hy
        have : (y - v).natAbs = 0 := by simp [hy]
        omega
      have hy := natAbs_step_toward y v hyneq
      have he₂eq : (stepCoord y v - v).natAbs + 1 = (y - v).natAbs := hy
      have he₁le' : (stepCoord x u - u).natAbs ≤ (stepCoord y v - v).natAbs := by omega
      rw [max_eq_right he₁le', max_eq_right hle]
      omega
  · have hlt : (y - v).natAbs < (x - u).natAbs := lt_of_not_ge hle
    have hpos₁ : 0 < (x - u).natAbs := by omega
    have hxneq : x ≠ u := Int.natAbs_sub_pos_iff.mp hpos₁
    have hx := natAbs_step_toward x u hxneq
    have he₁eq : (stepCoord x u - u).natAbs + 1 = (x - u).natAbs := hx
    have he₂le' : (stepCoord y v - v).natAbs ≤ (stepCoord x u - u).natAbs := by omega
    rw [max_eq_left he₂le', max_eq_left (le_of_not_ge hle)]
    omega

private theorem exists_sqStarWalk_of_supDist (n : ℕ) :
    ∀ a b : ℤ × ℤ, supDistSq a b = n →
      ∃ p : sqStarGraph.Walk a b, p.length = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b hdist
    by_cases hab : a = b
    · subst b
      have hn : n = 0 := by simpa [supDistSq] using hdist.symm
      refine ⟨.nil, ?_⟩
      simp [hn]
    · let c := stepSq a b
      have hadj : sqStarGraph.Adj a c := by
        change SqStarAdj a c
        exact sqStep_adj a b hab
      have hdec : supDistSq c b + 1 = n := (step_supDist a b hab).trans hdist
      obtain ⟨p, hp⟩ := ih (supDistSq c b) (by omega) c b rfl
      refine ⟨SimpleGraph.Walk.cons hadj p, ?_⟩
      simpa [hp] using hdec

private theorem exists_sqStarWalk (a b : ℤ × ℤ) :
    ∃ p : sqStarGraph.Walk a b, p.length = supDistSq a b :=
  exists_sqStarWalk_of_supDist (supDistSq a b) a b rfl

private theorem supDistSq_le_walk {a b : ℤ × ℤ} (p : sqStarGraph.Walk a b) :
    supDistSq a b ≤ p.length := by
  induction p with
  | nil => simp [supDistSq]
  | @cons a b c hadj p ih =>
    change SqStarAdj a b at hadj
    rcases hadj with ⟨_, hstar⟩
    have h₁ : (a.1 - b.1).natAbs ≤ 1 := by
      have := le_max_left (a.1 - b.1).natAbs (a.2 - b.2).natAbs
      rw [hstar] at this
      exact this
    have h₂ : (a.2 - b.2).natAbs ≤ 1 := by
      have := le_max_right (a.1 - b.1).natAbs (a.2 - b.2).natAbs
      rw [hstar] at this
      exact this
    have h₃ : (b.1 - c.1).natAbs ≤ p.length := le_trans (le_max_left _ _) ih
    have h₄ : (b.2 - c.2).natAbs ≤ p.length := le_trans (le_max_right _ _) ih
    have ht₁ : (a.1 - c.1).natAbs ≤ p.length + 1 := by
      calc
        (a.1 - c.1).natAbs = ((a.1 - b.1) + (b.1 - c.1)).natAbs := by
          congr 1 <;> ring
        _ ≤ (a.1 - b.1).natAbs + (b.1 - c.1).natAbs := Int.natAbs_add_le _ _
        _ ≤ 1 + p.length := Nat.add_le_add h₁ h₃
        _ = p.length + 1 := by omega
    have ht₂ : (a.2 - c.2).natAbs ≤ p.length + 1 := by
      calc
        (a.2 - c.2).natAbs = ((a.2 - b.2) + (b.2 - c.2)).natAbs := by
          congr 1 <;> ring
        _ ≤ (a.2 - b.2).natAbs + (b.2 - c.2).natAbs := Int.natAbs_add_le _ _
        _ ≤ 1 + p.length := Nat.add_le_add h₂ h₄
        _ = p.length + 1 := by omega
    change max (a.1 - c.1).natAbs (a.2 - c.2).natAbs ≤ p.length + 1
    exact max_le ht₁ ht₂

/-- The graph distance of square `*`-adjacency (§2 [`sec:tetris`]). -/
noncomputable def sqStarDist (a b : ℤ × ℤ) : ℕ := sqStarGraph.dist a b

/-- The graph-distance formula for square `*`-adjacency is the sup-norm distance. -/
theorem sqStarDist_eq_supDist (a b : ℤ × ℤ) :
    sqStarDist a b = max (Int.natAbs (a.1 - b.1)) (Int.natAbs (a.2 - b.2)) := by
  have ⟨p, hp⟩ := exists_sqStarWalk a b
  have hdist_le : sqStarGraph.dist a b ≤ supDistSq a b := by
    calc
      sqStarGraph.dist a b ≤ p.length := sqStarGraph.dist_le p
      _ = supDistSq a b := hp
  obtain ⟨q, hq⟩ := (show sqStarGraph.Reachable a b from ⟨p⟩).exists_walk_length_eq_dist
  have hsup_le : supDistSq a b ≤ sqStarGraph.dist a b := by
    calc
      supDistSq a b ≤ q.length := supDistSq_le_walk q
      _ = sqStarGraph.dist a b := hq
  change sqStarGraph.dist a b = supDistSq a b
  exact Nat.le_antisymm hdist_le hsup_le

/-- A set of squares is `*`-connected when any two of its squares can be joined by a finite
`*`-adjacency chain lying in the set (§2 [`sec:tetris`]). -/
def SqStarConnected (D : Set (ℤ × ℤ)) : Prop :=
  ∀ ⦃a b : ℤ × ℤ⦄, a ∈ D → b ∈ D →
    Relation.ReflTransGen (fun x y : ℤ × ℤ => x ∈ D ∧ y ∈ D ∧ SqStarAdj x y) a b

/-- Lattice coordinates of the diagonal projection: `x ↦ (x₁-x₃,x₂-x₃)`
(§2 [`sec:tetris`]). These coordinates identify the real orthogonal projection
to the plane perpendicular to `(1,1,1)`; downstream lattice arguments use this integer pair. -/
def diagProj (x : ℤ × ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2.2, x.2.1 - x.2.2)

/-- The three coordinate unit vectors project to the three lozenge directions
(§2 [`sec:tetris`]). -/
theorem diagProj_unitVec (i : Fin 3) :
    diagProj (TiltedIsing.unitVec i) =
      ![((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ)), ((-1 : ℤ), (-1 : ℤ))] i := by
  fin_cases i <;> norm_num [diagProj, TiltedIsing.unitVec]

end TiltedIsing.Impl.Tetris

end
