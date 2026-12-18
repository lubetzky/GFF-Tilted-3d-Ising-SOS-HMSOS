-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusSurface
public import TiltedIsing.Impl.Lozenge.TorusGeometry

/-!
# Metric control of stepped-surface lifts

The universal Lipschitz estimate behind the proof of Lemma 4.10 [`lem:periodic-locality`],
proved directly for points of the unit faces of a monotone surface.
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

open TiltedIsing.Impl.Tetris

/-- Lowering a cube by any nonnegative number of coordinate steps preserves occupancy. -/
theorem Monotone3.lower_n {σ : ℤ × ℤ × ℤ → Bool} (hσ : Monotone3 σ)
    (c : ℤ × ℤ × ℤ) (i : Fin 3) (n : ℕ) (hc : σ c = true) :
    σ (c-(n : ℤ) • unitVec i) = true := by
  induction n with
  | zero => simpa using hc
  | succ n ih =>
    have h := hσ (c-(n : ℤ) • unitVec i) i ih
    convert h using 1 <;> simp [Nat.cast_add, add_smul] <;> abel

/-- A monotone occupied-cube set is a down-set for the product order. -/
theorem Monotone3.downward {σ : ℤ × ℤ × ℤ → Bool} (hσ : Monotone3 σ)
    (c d : ℤ × ℤ × ℤ) (hcd : c ≤ d) (hd : σ d = true) : σ c = true := by
  rcases c with ⟨a,b,c⟩
  rcases d with ⟨e,f,g⟩
  let c := (a,b,c)
  let d := (e,f,g)
  have h0 := hσ.lower_n d 0 (d.1-c.1).toNat hd
  have h0' : σ (c.1,d.2.1,d.2.2) = true := by
    simpa [c, d, unitVec, Int.toNat_of_nonneg (sub_nonneg.mpr hcd.1)] using h0
  have h1 := hσ.lower_n (c.1,d.2.1,d.2.2) 1 (d.2.1-c.2.1).toNat h0'
  have h1' : σ (c.1,c.2.1,d.2.2) = true := by
    simpa [c, d, unitVec, Int.toNat_of_nonneg (sub_nonneg.mpr hcd.2.1)] using h1
  have h2 := hσ.lower_n (c.1,c.2.1,d.2.2) 2 (d.2.2-c.2.2).toNat h1'
  simpa [c, d, unitVec, Int.toNat_of_nonneg (sub_nonneg.mpr hcd.2.2)] using h2

/-- A point of the unit face separating cube centers `c` and `c+e_i`.
Cubes are centered at integer points, so the face vertices are half-integral. -/
def OnCubeFace (c : ℤ × ℤ × ℤ) (i : Fin 3) (x : Fin 3 → ℝ) : Prop :=
  x i = (cubeCoord c i : ℝ)+1/2 ∧
    ∀ k, k ≠ i → |x k-(cubeCoord c k : ℝ)| ≤ 1/2

/-- A point on the stepped boundary of a cube configuration, the proof of Lemma 4.10 [`lem:periodic-locality`]. -/
def OnSteppedSurface (σ : ℤ × ℤ × ℤ → Bool) (x : Fin 3 → ℝ) : Prop :=
  ∃ c i, IsSurfacePlaquette σ c i ∧ OnCubeFace c i x

/-- Every coordinate of a face point lies within one half of its cube center. -/
theorem OnCubeFace.bounds {c : ℤ × ℤ × ℤ} {i : Fin 3} {x : Fin 3 → ℝ}
    (hx : OnCubeFace c i x) (k : Fin 3) :
    (cubeCoord c k : ℝ)-1/2 ≤ x k ∧ x k ≤ (cubeCoord c k : ℝ)+1/2 := by
  by_cases hk : k = i
  · subst k; rw [hx.1]; constructor <;> linarith
  · have h := abs_le.mp (hx.2 k hk); constructor <;> linarith

/-- Two points on a monotone boundary cannot be strictly ordered in all coordinates. -/
theorem steppedSurface_not_strictly_above {σ : ℤ × ℤ × ℤ → Bool}
    (hσ : Monotone3 σ) {x y : Fin 3 → ℝ}
    (hx : OnSteppedSurface σ x) (hy : OnSteppedSurface σ y) :
    ¬ ∀ k, x k < y k := by
  rintro hlt
  obtain ⟨c,i,hc,hx⟩ := hx
  obtain ⟨d,j,hd,hy⟩ := hy
  have hcoord : ∀ k, cubeCoord (c+unitVec i) k ≤ cubeCoord d k := by
    intro k
    have hxk := hx.bounds k
    have hyk := hy.bounds k
    have hxy := hlt k
    by_cases hk : k = i
    · subst k
      have hr : (cubeCoord c i : ℝ)+1 < (cubeCoord d i : ℝ)+1 := by
        rw [hx.1] at hxy; linarith
      have hi : cubeCoord c i < cubeCoord d i := by exact_mod_cast (by linarith : (cubeCoord c i : ℝ) < cubeCoord d i)
      fin_cases i <;> simp [cubeCoord, unitVec] at * <;> omega
    · have hr : (cubeCoord c k : ℝ) < (cubeCoord d k : ℝ)+1 := by linarith
      have hi : cubeCoord c k < cubeCoord d k+1 := by exact_mod_cast hr
      fin_cases i <;> fin_cases k <;> simp_all [cubeCoord, unitVec] <;> omega
  have hcd : c+unitVec i ≤ d := by
    exact ⟨hcoord 0, hcoord 1, hcoord 2⟩
  have hbad := hσ.downward (c+unitVec i) d hcd hd.1
  rw [hc.2] at hbad
  cases hbad

/-- The diagonal chart controls all coordinate differences on a monotone boundary.
This is the uniform Lipschitz assertion in the proof of Lemma 4.10 [`lem:periodic-locality`], in coordinate ℓ¹
length on the lift and the actual Euclidean metric on the diagonal plane. -/
theorem steppedSurface_lipschitz {σ : ℤ × ℤ × ℤ → Bool}
    (hσ : Monotone3 σ) {x y : Fin 3 → ℝ}
    (hx : OnSteppedSurface σ x) (hy : OnSteppedSurface σ y) :
    ∑ i : Fin 3, |x i-y i| ≤
      15 * periodDistance true (diagonalCoordinates x) (diagonalCoordinates y) := by
  have hnotpos := steppedSurface_not_strictly_above hσ hx hy
  have hnotneg := steppedSurface_not_strictly_above hσ hy hx
  have hlo : ∃ i, x i-y i ≤ 0 := by
    by_contra! h
    apply hnotneg
    intro i; linarith [h i]
  have hhi : ∃ i, 0 ≤ x i-y i := by
    by_contra! h
    apply hnotpos
    intro i; linarith [h i]
  let a := x 0-y 0
  let b := x 1-y 1
  let c := x 2-y 2
  have hc : |c| ≤ |a-c|+|b-c| := by
    obtain ⟨i,hi⟩ := hlo
    obtain ⟨j,hj⟩ := hhi
    fin_cases i <;> fin_cases j <;> dsimp [a,b,c] at * <;>
      rcases abs_le.mp (le_refl |x 0-y 0-(x 2-y 2)|) with ⟨h₀,h₁⟩ <;>
      rcases abs_le.mp (le_refl |x 1-y 1-(x 2-y 2)|) with ⟨h₂,h₃⟩ <;>
      apply abs_le.mpr <;> constructor <;>
      linarith [abs_nonneg (x 0-y 0-(x 2-y 2)), abs_nonneg (x 1-y 1-(x 2-y 2))]
  have ha := abs_add_le (a-c) c
  have hb := abs_add_le (b-c) c
  simp only [sub_add_cancel] at ha hb
  have hm := (periodDistance_comparison true (diagonalCoordinates x) (diagonalCoordinates y)).1
  have heq : coordinateLength (diagonalCoordinates x-diagonalCoordinates y) = |a-c|+|b-c| := by
    dsimp [coordinateLength, diagonalCoordinates, a,b,c]
    congr 2 <;> ring
  rw [heq] at hm
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change |x 0-y 0|+ (|x 1-y 1|+|x 2-y 2|) ≤ _
  change |a|+(|b|+|c|) ≤ _
  linarith [abs_nonneg (a-c), abs_nonneg (b-c)]

end TiltedIsing.Impl.Lozenge

end
