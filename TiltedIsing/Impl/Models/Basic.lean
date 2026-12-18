-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.SosHeights
public import TiltedIsing.Frozen.Defs.SosEnergy
public import TiltedIsing.Frozen.Defs.GibbsLaw
public import TiltedIsing.Frozen.Defs.SosLaw
public import TiltedIsing.Frozen.Defs.HmsosLaw
public import TiltedIsing.Frozen.Defs.InBottomSlab
public import TiltedIsing.Frozen.Defs.InTopSlab
public import TiltedIsing.Frozen.Defs.TiltedConfigs
public import TiltedIsing.Frozen.Defs.StarAdj
public import TiltedIsing.Frozen.Defs.IsBubbleFree
public import TiltedIsing.Frozen.Defs.IsingEnergy
public import TiltedIsing.Frozen.Defs.ColumnHeight
public import TiltedIsing.Frozen.Defs.InterfaceLaw

/-!
# Basic facts about the frozen model laws

This module proves basic nonemptiness and finiteness properties for the frozen model definitions.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal ContDiff

namespace TiltedIsing

/-- The canonical floor profile for a pair of windings. -/
def sosFloorProfile (n Θ₁ Θ₂ : ℕ+) : ℤ × ℤ → ℤ := fun x =>
  -⌊(((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) /
    ((n : ℕ) : ℚ)⌋

/-- The rooted tilted SOS carrier contains its canonical floor profile. -/
theorem sosFloorProfile_mem (n Θ₁ Θ₂ : ℕ+) :
    sosFloorProfile n Θ₁ Θ₂ ∈ sosHeights n Θ₁ Θ₂ := by
  let h : ℤ × ℤ → ℤ := fun x =>
    -⌊(((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) /
      ((n : ℕ) : ℚ)⌋
  change h ∈ sosHeights n Θ₁ Θ₂
  constructor
  · simp [h]
  · intro x
    constructor
    · have harg :
        (((Θ₁ : ℕ) : ℚ) * ((x.1 + ((n : ℕ) : ℤ)) : ℚ) +
            ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) / ((n : ℕ) : ℚ) =
          (((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) /
            ((n : ℕ) : ℚ) + (((Θ₁ : ℕ) : ℤ) : ℚ) := by
        have hn : (((n : ℕ) : ℚ) ≠ 0) := by positivity
        push_cast
        field_simp
        ring
      simp only [h]
      simp only [Int.cast_add, Int.cast_natCast] at ⊢
      conv at harg => lhs; simp only [Int.cast_natCast]
      rw [harg, Int.floor_add_intCast]
      ring
    · have harg :
        (((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) +
            ((Θ₂ : ℕ) : ℚ) * ((x.2 + ((n : ℕ) : ℤ)) : ℚ)) / ((n : ℕ) : ℚ) =
          (((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) /
            ((n : ℕ) : ℚ) + (((Θ₂ : ℕ) : ℤ) : ℚ) := by
        have hn : (((n : ℕ) : ℚ) ≠ 0) := by positivity
        push_cast
        field_simp
        ring
      simp only [h]
      simp only [Int.cast_add, Int.cast_natCast] at ⊢
      conv at harg => lhs; simp only [Int.cast_natCast]
      rw [harg, Int.floor_add_intCast]
      ring

/-- The rooted tilted SOS carrier is nonempty. -/
theorem sosHeights_nonempty (n Θ₁ Θ₂ : ℕ+) : (sosHeights n Θ₁ Θ₂).Nonempty :=
  ⟨sosFloorProfile n Θ₁ Θ₂, sosFloorProfile_mem n Θ₁ Θ₂⟩

/-- The canonical floor profile is also vertically monotone. -/
theorem hmsosHeights_nonempty (n Θ₁ Θ₂ : ℕ+) :
    {h ∈ sosHeights n Θ₁ Θ₂ | ∀ x : ℤ × ℤ, h (x.1, x.2 + 1) ≤ h x}.Nonempty := by
  refine ⟨sosFloorProfile n Θ₁ Θ₂, sosFloorProfile_mem n Θ₁ Θ₂, ?_⟩
  intro x
  let a : ℚ :=
    (((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * (x.2 : ℚ)) /
      ((n : ℕ) : ℚ)
  let b : ℚ :=
    (((Θ₁ : ℕ) : ℚ) * (x.1 : ℚ) + ((Θ₂ : ℕ) : ℚ) * ((x.2 + 1 : ℤ) : ℚ)) /
      ((n : ℕ) : ℚ)
  have hab : a ≤ b := by
    have hn : 0 < ((n : ℕ) : ℚ) := by positivity
    have hΘ : 0 < ((Θ₂ : ℕ) : ℚ) := by positivity
    have hx : (x.2 : ℚ) ≤ ((x.2 + 1 : ℤ) : ℚ) := by exact_mod_cast le_add_of_nonneg_right (by decide : (0 : ℤ) ≤ 1)
    apply (div_le_div_iff_of_pos_right hn).2
    nlinarith
  have hfloor : ⌊a⌋ ≤ ⌊b⌋ := Int.floor_mono hab
  simpa only [sosFloorProfile, a, b] using (neg_le_neg hfloor)

/-- Slab boundary conditions bound both occupied and vacant tails in a column. -/
theorem columnHeight_sets_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (x : ℤ × ℤ) :
    ({z : ℤ | 0 ≤ z ∧ σ (x.1, x.2, z) = true}.Finite ∧
      {z : ℤ | z < 0 ∧ σ (x.1, x.2, z) = false}.Finite) := by
  change (∀ c : ℤ × ℤ × ℤ,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
        σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c) ∧
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c → σ c = true) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → σ c = false) at hσ
  rcases hσ with ⟨_, hbottom, htop⟩
  let t : ℝ := (((Θ₁ : ℕ) : ℝ) * ((x.1 : ℝ) + 1 / 2) +
    ((Θ₂ : ℕ) : ℝ) * ((x.2 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)
  constructor
  · apply (Set.finite_Icc (0 : ℤ) (Int.ceil ((M : ℝ) - t))).subset
    intro z hz
    refine ⟨hz.1, ?_⟩
    have hnotTop : ¬ ((M : ℝ) - t < (z : ℝ) + 1 / 2) := by
      intro htopz
      have hfalse := htop (x.1, x.2, z) (by
        change (M : ℝ) - t < (z : ℝ) + 1 / 2
        exact htopz)
      simp [hz.2] at hfalse
    have hzR : (z : ℝ) ≤ (M : ℝ) - t := by
      have := le_of_not_gt hnotTop
      linarith
    exact_mod_cast hzR.trans (Int.le_ceil ((M : ℝ) - t))
  · apply (Set.finite_Icc (Int.floor (-(M : ℝ) - t - 1 / 2)) (-1 : ℤ)).subset
    intro z hz
    change z < 0 ∧ σ (x.1, x.2, z) = false at hz
    rcases hz with ⟨hzneg, hzfalse⟩
    refine ⟨?_, ?_⟩
    · have hnotBottom : ¬ ((z : ℝ) + 1 / 2 < -(M : ℝ) - t) := by
        intro hbottomz
        have htrue := hbottom (x.1, x.2, z) (by
          change (z : ℝ) + 1 / 2 < -(M : ℝ) - t
          exact hbottomz)
        simp [hzfalse] at htrue
      have hzR : -(M : ℝ) - t - 1 / 2 ≤ (z : ℝ) := by
        have := le_of_not_gt hnotBottom
        linarith
      have hfloorR : (Int.floor (-(M : ℝ) - t - 1 / 2) : ℝ) ≤ (z : ℝ) :=
        (Int.floor_le _).trans hzR
      exact_mod_cast hfloorR
    · omega


private theorem tiltPlane_bounds (n Θ₁ Θ₂ : ℕ+) (x y : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ)) :
    0 ≤ ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ∧
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) ≤
        2 * (((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ)) := by
  have hn : 0 < ((n : ℕ) : ℝ) := by positivity
  have hn1 : 1 ≤ ((n : ℕ) : ℝ) := by
    have hnat : 1 ≤ (n : ℕ) := Nat.succ_le_iff.mpr n.2
    exact_mod_cast hnat
  have hxR : (x : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hxn
  have hyR : (y : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast hyn
  have hxhalf : (x : ℝ) + 1 / 2 ≤ 2 * ((n : ℕ) : ℝ) := by linarith
  have hyhalf : (y : ℝ) + 1 / 2 ≤ 2 * ((n : ℕ) : ℝ) := by linarith
  constructor
  · positivity
  · rw [div_le_iff₀ hn]
    have h1 := mul_le_mul_of_nonneg_left hxhalf (show 0 ≤ ((Θ₁ : ℕ) : ℝ) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hyhalf (show 0 ≤ ((Θ₂ : ℕ) : ℝ) by positivity)
    nlinarith


private def isingZBound (Θ₁ Θ₂ : ℕ+) (M : ℕ) : ℤ :=
  (M : ℤ) + 2 * ((Θ₁ : ℕ) : ℤ) + 2 * ((Θ₂ : ℕ) : ℤ) + 2

private theorem high_z_is_top (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x y z : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ))
    (hz : isingZBound Θ₁ Θ₂ M ≤ z) :
    InTopSlab n Θ₁ Θ₂ M (x, y, z) := by
  have htilt := tiltPlane_bounds n Θ₁ Θ₂ x y hx0 hxn hy0 hyn
  have hzR : (isingZBound Θ₁ Θ₂ M : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
  have hboundR : (isingZBound Θ₁ Θ₂ M : ℝ) = (M : ℝ) +
      2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2 := by
    simp [isingZBound]
  change (M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ)) <
      (z : ℝ) + 1 / 2
  rw [hboundR] at hzR
  linarith [htilt.1]

private theorem low_z_is_bottom (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (x y z : ℤ)
    (hx0 : 0 ≤ x) (hxn : x ≤ ((n : ℕ) : ℤ))
    (hy0 : 0 ≤ y) (hyn : y ≤ ((n : ℕ) : ℤ))
    (hz : z ≤ -isingZBound Θ₁ Θ₂ M) :
    InBottomSlab n Θ₁ Θ₂ M (x, y, z) := by
  have htilt := tiltPlane_bounds n Θ₁ Θ₂ x y hx0 hxn hy0 hyn
  have hzR : (z : ℝ) ≤ (-isingZBound Θ₁ Θ₂ M : ℝ) := by exact_mod_cast hz
  have hboundR : (isingZBound Θ₁ Θ₂ M : ℝ) = (M : ℝ) +
      2 * ((Θ₁ : ℕ) : ℝ) + 2 * ((Θ₂ : ℕ) : ℝ) + 2 := by
    simp [isingZBound]
  change (z : ℝ) + 1 / 2 < -(M : ℝ) -
      ((((Θ₁ : ℕ) : ℝ) * ((x : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((y : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))
  rw [hboundR] at hzR
  linarith [htilt.2]

private theorem tilted_period₁_int (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (x y z q : ℤ) :
    σ (x + q * ((n : ℕ) : ℤ), y, z - q * ((Θ₁ : ℕ) : ℤ)) = σ (x, y, z) := by
  rcases hσ with ⟨hperiod, _, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x + (k : ℤ) * ((n : ℕ) : ℤ), y,
        z - (k : ℤ) * ((Θ₁ : ℕ) : ℤ))).1
      have hpoint :
          (x + (k + 1) * ((n : ℕ) : ℤ), y,
              z - (k + 1) * ((Θ₁ : ℕ) : ℤ)) =
            (x + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (k : ℤ) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      rw [hpoint, hs, ih]
  | pred k ih =>
      have hs := (hperiod (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ), y,
        z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ))).1
      have hpoint :
          (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) =
            (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ)) * ((Θ₁ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      calc
        σ (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ), y,
            z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ)) =
            σ (x + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ) - 1) * ((Θ₁ : ℕ) : ℤ) - ((Θ₁ : ℕ) : ℤ)) := hs.symm
        _ = σ (x + (- (k : ℤ)) * ((n : ℕ) : ℤ), y,
              z - (- (k : ℤ)) * ((Θ₁ : ℕ) : ℤ)) := by rw [hpoint]
        _ = σ (x, y, z) := ih

private theorem tilted_period₂_int (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (x y z q : ℤ) :
    σ (x, y + q * ((n : ℕ) : ℤ), z - q * ((Θ₂ : ℕ) : ℤ)) = σ (x, y, z) := by
  rcases hσ with ⟨hperiod, _, _⟩
  induction q using Int.induction_on with
  | zero => simp
  | succ k ih =>
      have hs := (hperiod (x, y + (k : ℤ) * ((n : ℕ) : ℤ),
        z - (k : ℤ) * ((Θ₂ : ℕ) : ℤ))).2
      have hpoint :
          (x, y + (k + 1) * ((n : ℕ) : ℤ),
              z - (k + 1) * ((Θ₂ : ℕ) : ℤ)) =
            (x, y + (k : ℤ) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (k : ℤ) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      rw [hpoint, hs, ih]
  | pred k ih =>
      have hs := (hperiod (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ),
        z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ))).2
      have hpoint :
          (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) =
            (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ),
              z - (- (k : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by
        ext <;> ring_nf
      calc
        σ (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ),
            z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ)) =
            σ (x, y + (- (k : ℤ) - 1) * ((n : ℕ) : ℤ) + ((n : ℕ) : ℤ),
              z - (- (k : ℤ) - 1) * ((Θ₂ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ)) := hs.symm
        _ = σ (x, y + (- (k : ℤ)) * ((n : ℕ) : ℤ),
              z - (- (k : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by rw [hpoint]
        _ = σ (x, y, z) := ih

private theorem tiltConfig_normalize (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M)
    (x y z : ℤ) :
    σ (x, y, z) = σ (x % ((n : ℕ) : ℤ), y % ((n : ℕ) : ℤ),
      z + (x / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) +
        (y / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ)) := by
  let N : ℤ := ((n : ℕ) : ℤ)
  let A : ℤ := ((Θ₁ : ℕ) : ℤ)
  let B : ℤ := ((Θ₂ : ℕ) : ℤ)
  have hx : x % N + (x / N) * N = x := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv x N
  have hy : y % N + (y / N) * N = y := by
    rw [mul_comm]
    exact Int.emod_add_mul_ediv y N
  have hpx := tilted_period₁_int n Θ₁ Θ₂ M σ hσ (x % N) y
    (z + (x / N) * A) (x / N)
  have hpy := tilted_period₂_int n Θ₁ Θ₂ M σ hσ (x % N) (y % N)
    (z + (x / N) * A + (y / N) * B) (y / N)
  have hz₁ : z + (x / N) * A - (x / N) * A = z := by ring
  have hz₂ : z + (x / N) * A + (y / N) * B - (y / N) * B =
      z + (x / N) * A := by ring
  calc
    σ (x, y, z) = σ (x % N + (x / N) * N, y,
        z + (x / N) * A - (x / N) * A) := by rw [hx, hz₁]
    _ = σ (x % N, y, z + (x / N) * A) := hpx
    _ = σ (x % N, y % N + (y / N) * N,
        z + (x / N) * A + (y / N) * B - (y / N) * B) := by rw [hy, hz₂]
    _ = σ (x % N, y % N, z + (x / N) * A + (y / N) * B) := hpy

private def isingFundamentalBox (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    Set (ℤ × ℤ × ℤ) :=
  {c | 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ) ∧
    -isingZBound Θ₁ Θ₂ M ≤ c.2.2 ∧ c.2.2 ≤ isingZBound Θ₁ Θ₂ M}

private theorem isingFundamentalBox_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (isingFundamentalBox n Θ₁ Θ₂ M).Finite := by
  let X : Set ℤ := Set.Ico 0 ((n : ℕ) : ℤ)
  let Z : Set ℤ := Set.Icc (-isingZBound Θ₁ Θ₂ M) (isingZBound Θ₁ Θ₂ M)
  have hX : X.Finite := Set.finite_Ico _ _
  have hZ : Z.Finite := Set.finite_Icc _ _
  have hprod : (X ×ˢ (X ×ˢ Z)).Finite := hX.prod (hX.prod hZ)
  apply hprod.subset
  intro c hc
  change c.1 ∈ X ∧ c.2.1 ∈ X ∧ c.2.2 ∈ Z
  change 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ) ∧
    -isingZBound Θ₁ Θ₂ M ≤ c.2.2 ∧ c.2.2 ≤ isingZBound Θ₁ Θ₂ M at hc
  rcases hc with ⟨hx0, hxn, hy0, hyn, hzlo, hzhi⟩
  exact ⟨⟨hx0, hxn⟩, ⟨⟨hy0, hyn⟩, ⟨hzlo, hzhi⟩⟩⟩

/-- The tilted Ising configuration set is finite. -/
theorem tiltedConfigs_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    (tiltedConfigs n Θ₁ Θ₂ M).Finite := by
  classical
  let B := isingFundamentalBox n Θ₁ Θ₂ M
  have hB : B.Finite := isingFundamentalBox_finite n Θ₁ Θ₂ M
  haveI : Fintype B := hB.fintype
  haveI : Finite (B → Bool) := inferInstance
  let code : {σ // σ ∈ tiltedConfigs n Θ₁ Θ₂ M} → (B → Bool) :=
    fun s c => s.1 c
  have hcode : Function.Injective code := by
    intro s t h
    apply Subtype.ext
    funext c
    have hs := s.property
    have ht := t.property
    let qx := c.1 / ((n : ℕ) : ℤ)
    let qy := c.2.1 / ((n : ℕ) : ℤ)
    let rx := c.1 % ((n : ℕ) : ℤ)
    let ry := c.2.1 % ((n : ℕ) : ℤ)
    let rz := c.2.2 + qx * ((Θ₁ : ℕ) : ℤ) + qy * ((Θ₂ : ℕ) : ℤ)
    have hnorms := tiltConfig_normalize n Θ₁ Θ₂ M s.1 hs c.1 c.2.1 c.2.2
    have hnormt := tiltConfig_normalize n Θ₁ Θ₂ M t.1 ht c.1 c.2.1 c.2.2
    have hrx0 : 0 ≤ rx := Int.emod_nonneg _ (by positivity)
    have hrxn : rx < ((n : ℕ) : ℤ) := by
      simpa [rx] using Int.emod_lt_of_pos c.1 (by positivity : 0 < ((n : ℕ) : ℤ))
    have hry0 : 0 ≤ ry := Int.emod_nonneg _ (by positivity)
    have hryn : ry < ((n : ℕ) : ℤ) := by
      simpa [ry] using Int.emod_lt_of_pos c.2.1 (by positivity : 0 < ((n : ℕ) : ℤ))
    by_cases hlo : rz ≤ -isingZBound Θ₁ Θ₂ M
    · have hbS := low_z_is_bottom n Θ₁ Θ₂ M rx ry rz hrx0 hrxn.le hry0 hryn.le (by simpa [rz] using hlo)
      have hbT := low_z_is_bottom n Θ₁ Θ₂ M rx ry rz hrx0 hrxn.le hry0 hryn.le (by simpa [rz] using hlo)
      rcases hs with ⟨_, hbottomS, _⟩
      rcases ht with ⟨_, hbottomT, _⟩
      rw [hnorms, hnormt, hbottomS _ hbS, hbottomT _ hbT]
    · by_cases hhi : isingZBound Θ₁ Θ₂ M ≤ rz
      · have htS := high_z_is_top n Θ₁ Θ₂ M rx ry rz hrx0 hrxn.le hry0 hryn.le (by simpa [rz] using hhi)
        have htT := high_z_is_top n Θ₁ Θ₂ M rx ry rz hrx0 hrxn.le hry0 hryn.le (by simpa [rz] using hhi)
        rcases hs with ⟨_, _, htopS⟩
        rcases ht with ⟨_, _, htopT⟩
        rw [hnorms, hnormt, htopS _ htS, htopT _ htT]
      · have hzlo : -isingZBound Θ₁ Θ₂ M ≤ rz := le_of_not_ge hlo
        have hzhi : rz ≤ isingZBound Θ₁ Θ₂ M := le_of_not_ge hhi
        have hc : (rx, ry, rz) ∈ B := by
          change 0 ≤ rx ∧ rx < ((n : ℕ) : ℤ) ∧ 0 ≤ ry ∧ ry < ((n : ℕ) : ℤ) ∧
            -isingZBound Θ₁ Θ₂ M ≤ rz ∧ rz ≤ isingZBound Θ₁ Θ₂ M
          exact ⟨hrx0, hrxn, hry0, hryn, hzlo, hzhi⟩
        have hval := congrFun h ⟨(rx, ry, rz), hc⟩
        change s.1 (rx, ry, rz) = t.1 (rx, ry, rz) at hval
        rw [hnorms, hnormt, hval]
  exact Set.finite_coe_iff.mpr (Finite.of_injective code hcode)


/-- Disagreeing Ising bonds in a fundamental horizontal square have bounded height. -/
theorem isingEnergy_bonds_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (σ : ℤ × ℤ × ℤ → Bool) (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) :
    {p : (ℤ × ℤ × ℤ) × Fin 3 |
      0 ≤ p.1.1 ∧ p.1.1 < ((n : ℕ) : ℤ) ∧
        0 ≤ p.1.2.1 ∧ p.1.2.1 < ((n : ℕ) : ℤ) ∧
        σ p.1 ≠ σ (p.1 + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)),
          (0, 1, 0), (0, 0, 1)] p.2)}.Finite := by
  change (∀ c : ℤ × ℤ × ℤ,
      σ (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) = σ c ∧
        σ (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) = σ c) ∧
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c → σ c = true) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → σ c = false) at hσ
  rcases hσ with ⟨_, hbottom, htop⟩
  let X : Set ℤ := Set.Icc 0 ((n : ℕ) : ℤ)
  let Z : Set ℤ := Set.Icc (-isingZBound Θ₁ Θ₂ M) (isingZBound Θ₁ Θ₂ M)
  let C : Set (ℤ × ℤ × ℤ) := {c | c.1 ∈ X ∧ c.2.1 ∈ X ∧ c.2.2 ∈ Z}
  let B : Set ((ℤ × ℤ × ℤ) × Fin 3) := {p | p.1.1 ∈ X ∧ p.1.2.1 ∈ X ∧ p.1.2.2 ∈ Z}
  have hX : X.Finite := Set.finite_Icc _ _
  have hZ : Z.Finite := Set.finite_Icc _ _
  have hcoords : C.Finite := by
    have hpfin : (X ×ˢ (X ×ˢ Z)).Finite := hX.prod (hX.prod hZ)
    apply hpfin.subset
    intro c hc
    change c.1 ∈ X ∧ c.2.1 ∈ X ∧ c.2.2 ∈ Z at hc
    rcases hc with ⟨hx, hy, hz⟩
    exact ⟨hx, ⟨hy, hz⟩⟩
  have hbonds : B.Finite := by
    have hpfin := hcoords.prod (Set.toFinite (Set.univ : Set (Fin 3)))
    apply hpfin.subset
    intro p hp
    change p.1.1 ∈ X ∧ p.1.2.1 ∈ X ∧ p.1.2.2 ∈ Z at hp
    rcases hp with ⟨hx, hy, hz⟩
    change p.1 ∈ C ∧ p.2 ∈ (Set.univ : Set (Fin 3))
    refine ⟨?_, Set.mem_univ _⟩
    change p.1.1 ∈ X ∧ p.1.2.1 ∈ X ∧ p.1.2.2 ∈ Z
    exact ⟨hx, hy, hz⟩
  apply hbonds.subset
  intro p hp
  rcases p with ⟨c, i⟩
  change 0 ≤ c.1 ∧ c.1 < ((n : ℕ) : ℤ) ∧
    0 ≤ c.2.1 ∧ c.2.1 < ((n : ℕ) : ℤ) ∧
    σ c ≠ σ (c + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] i) at hp
  rcases hp with ⟨hx0, hxlt, hy0, hylt, hdis⟩
  have hxle : c.1 ≤ ((n : ℕ) : ℤ) := by omega
  have hyle : c.2.1 ≤ ((n : ℕ) : ℤ) := by omega
  let d := c + ![((1 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1)] i
  have hdx : 0 ≤ d.1 ∧ d.1 ≤ ((n : ℕ) : ℤ) := by
    fin_cases i <;> simp [d] <;> omega
  have hdy : 0 ≤ d.2.1 ∧ d.2.1 ≤ ((n : ℕ) : ℤ) := by
    fin_cases i <;> simp [d] <;> omega
  have hdz : c.2.2 ≤ d.2.2 ∧ d.2.2 ≤ c.2.2 + 1 := by
    fin_cases i <;> simp [d]
  have hzbound : -isingZBound Θ₁ Θ₂ M ≤ c.2.2 ∧
      c.2.2 ≤ isingZBound Θ₁ Θ₂ M := by
    by_cases hlo : c.2.2 < -isingZBound Θ₁ Θ₂ M
    · have hlo' : c.2.2 ≤ -isingZBound Θ₁ Θ₂ M - 1 := by omega
      have hbc := low_z_is_bottom n Θ₁ Θ₂ M c.1 c.2.1 c.2.2
        hx0 hxle hy0 hyle (by omega)
      have hbd := low_z_is_bottom n Θ₁ Θ₂ M d.1 d.2.1 d.2.2
        hdx.1 hdx.2 hdy.1 hdy.2 (by omega)
      have htruec := hbottom c hbc
      have htrued := hbottom d hbd
      have hdiscd : σ c ≠ σ d := by simpa [d] using hdis
      exact False.elim (hdiscd (htruec.trans htrued.symm))
    · by_cases hhi : isingZBound Θ₁ Θ₂ M < c.2.2
      · have htc := high_z_is_top n Θ₁ Θ₂ M c.1 c.2.1 c.2.2
          hx0 hxle hy0 hyle (by omega)
        have htd := high_z_is_top n Θ₁ Θ₂ M d.1 d.2.1 d.2.2
          hdx.1 hdx.2 hdy.1 hdy.2 (by omega)
        have hfalsec := htop c htc
        have hfalsed := htop d htd
        have hdiscd : σ c ≠ σ d := by simpa [d] using hdis
        exact False.elim (hdiscd (hfalsec.trans hfalsed.symm))
      · exact ⟨by omega, by omega⟩
  change c.1 ∈ X ∧ c.2.1 ∈ X ∧ c.2.2 ∈ Z
  refine ⟨?_, ?_, ?_⟩
  · change 0 ≤ c.1 ∧ c.1 ≤ ((n : ℕ) : ℤ)
    exact ⟨hx0, hxle⟩
  · change 0 ≤ c.2.1 ∧ c.2.1 ≤ ((n : ℕ) : ℤ)
    exact ⟨hy0, hyle⟩
  · change -isingZBound Θ₁ Θ₂ M ≤ c.2.2 ∧ c.2.2 ≤ isingZBound Θ₁ Θ₂ M
    exact hzbound


/-- The signed distance of a cube center above the tilted interface plane. -/
private noncomputable def flatIsingLevel (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) : ℝ :=
  (c.2.2 : ℝ) + 1 / 2 +
    ((((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
      ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ))

private noncomputable def flatIsingConfig (n Θ₁ Θ₂ : ℕ+) : ℤ × ℤ × ℤ → Bool :=
  fun c => decide (flatIsingLevel n Θ₁ Θ₂ c < 0)

private theorem flatIsingLevel_period₁ (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) :
    flatIsingLevel n Θ₁ Θ₂
      (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
        flatIsingLevel n Θ₁ Θ₂ c := by
  simp [flatIsingLevel]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem flatIsingLevel_period₂ (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) :
    flatIsingLevel n Θ₁ Θ₂
      (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
        flatIsingLevel n Θ₁ Θ₂ c := by
  simp [flatIsingLevel]
  have hn : ((n : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring


private theorem flatIsingConfig_mem (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    flatIsingConfig n Θ₁ Θ₂ ∈ tiltedConfigs n Θ₁ Θ₂ M := by
  change (∀ c : ℤ × ℤ × ℤ,
      flatIsingConfig n Θ₁ Θ₂
        (c.1 + ((n : ℕ) : ℤ), c.2.1, c.2.2 - ((Θ₁ : ℕ) : ℤ)) =
          flatIsingConfig n Θ₁ Θ₂ c ∧
        flatIsingConfig n Θ₁ Θ₂
        (c.1, c.2.1 + ((n : ℕ) : ℤ), c.2.2 - ((Θ₂ : ℕ) : ℤ)) =
          flatIsingConfig n Θ₁ Θ₂ c) ∧
    (∀ c, InBottomSlab n Θ₁ Θ₂ M c → flatIsingConfig n Θ₁ Θ₂ c = true) ∧
    (∀ c, InTopSlab n Θ₁ Θ₂ M c → flatIsingConfig n Θ₁ Θ₂ c = false)
  constructor
  · intro c
    constructor
    · rw [flatIsingConfig, flatIsingConfig, flatIsingLevel_period₁]
    · rw [flatIsingConfig, flatIsingConfig, flatIsingLevel_period₂]
  · constructor
    · intro c hc
      have hlev : flatIsingLevel n Θ₁ Θ₂ c < -(M : ℝ) := by
        dsimp [InBottomSlab, flatIsingLevel] at hc ⊢
        linarith
      change decide (flatIsingLevel n Θ₁ Θ₂ c < 0) = true
      exact decide_eq_true (lt_of_lt_of_le hlev (by exact neg_nonpos.mpr (Nat.cast_nonneg M)))
    · intro c hc
      have hlev : (M : ℝ) < flatIsingLevel n Θ₁ Θ₂ c := by
        dsimp [InTopSlab, flatIsingLevel] at hc ⊢
        linarith
      change decide (flatIsingLevel n Θ₁ Θ₂ c < 0) = false
      have hM : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      have hnot : ¬ flatIsingLevel n Θ₁ Θ₂ c < 0 := by
        linarith
      exact decide_eq_false hnot


private def flatDownVertex (c : ℤ × ℤ × ℤ) (k : ℕ) : ℤ × ℤ × ℤ :=
  (c.1, c.2.1, c.2.2 - (k : ℤ))

private def flatUpVertex (c : ℤ × ℤ × ℤ) (k : ℕ) : ℤ × ℤ × ℤ :=
  (c.1, c.2.1, c.2.2 + (k : ℤ))

private theorem flatIsingLevel_downVertex (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (k : ℕ) :
    flatIsingLevel n Θ₁ Θ₂ (flatDownVertex c k) =
      flatIsingLevel n Θ₁ Θ₂ c - (k : ℝ) := by
  simp [flatIsingLevel, flatDownVertex]
  ring

private theorem flatIsingLevel_upVertex (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (k : ℕ) :
    flatIsingLevel n Θ₁ Θ₂ (flatUpVertex c k) =
      flatIsingLevel n Θ₁ Θ₂ c + (k : ℝ) := by
  simp [flatIsingLevel, flatUpVertex]
  ring

private theorem starAdjDown (c : ℤ × ℤ × ℤ) :
    StarAdj c (c.1, c.2.1, c.2.2 - 1) := by
  constructor
  · intro h
    have hz := congrArg (fun q : ℤ × ℤ × ℤ => q.2.2) h
    linarith
  · simp

private theorem starAdjUp (c : ℤ × ℤ × ℤ) :
    StarAdj c (c.1, c.2.1, c.2.2 + 1) := by
  constructor
  · intro h
    have hz := congrArg (fun q : ℤ × ℤ × ℤ => q.2.2) h
    linarith
  · simp

private theorem flatDownPath (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (k : ℕ)
    (hlevel : flatIsingLevel n Θ₁ Θ₂ c < 0) :
    Relation.ReflTransGen
      (fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = flatIsingConfig n Θ₁ Θ₂ c)
      c (flatDownVertex c k) := by
  let R := fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = flatIsingConfig n Θ₁ Θ₂ c
  have hbase : flatIsingConfig n Θ₁ Θ₂ c = true := by
    change decide (flatIsingLevel n Θ₁ Θ₂ c < 0) = true
    exact decide_eq_true hlevel
  have hspin : ∀ j : ℕ, flatIsingConfig n Θ₁ Θ₂ (flatDownVertex c j) = true := by
    intro j
    change decide (flatIsingLevel n Θ₁ Θ₂ (flatDownVertex c j) < 0) = true
    apply decide_eq_true
    rw [flatIsingLevel_downVertex]
    have hj : 0 ≤ (j : ℝ) := by positivity
    linarith
  induction k with
  | zero =>
      simpa [flatDownVertex, R, flatIsingConfig] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen R c c)
  | succ k ih =>
      have hstep : R (flatDownVertex c k) (flatDownVertex c (k + 1)) := by
        constructor
        · have hvertex : flatDownVertex c (k + 1) =
              ((flatDownVertex c k).1, (flatDownVertex c k).2.1,
                (flatDownVertex c k).2.2 - 1) := by
            simp [flatDownVertex]
            ring
          rw [hvertex]
          exact starAdjDown (flatDownVertex c k)
        · exact (hspin (k + 1)).trans hbase.symm
      simpa [R] using Relation.ReflTransGen.tail ih hstep

private theorem flatUpPath (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) (k : ℕ)
    (hlevel : 0 ≤ flatIsingLevel n Θ₁ Θ₂ c) :
    Relation.ReflTransGen
      (fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = flatIsingConfig n Θ₁ Θ₂ c)
      c (flatUpVertex c k) := by
  let R := fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = flatIsingConfig n Θ₁ Θ₂ c
  have hbase : flatIsingConfig n Θ₁ Θ₂ c = false := by
    change decide (flatIsingLevel n Θ₁ Θ₂ c < 0) = false
    exact decide_eq_false (not_lt.mpr hlevel)
  have hspin : ∀ j : ℕ, flatIsingConfig n Θ₁ Θ₂ (flatUpVertex c j) = false := by
    intro j
    change decide (flatIsingLevel n Θ₁ Θ₂ (flatUpVertex c j) < 0) = false
    apply decide_eq_false
    rw [flatIsingLevel_upVertex]
    have hj : 0 ≤ (j : ℝ) := by positivity
    linarith
  induction k with
  | zero =>
      simpa [flatUpVertex, R, flatIsingConfig] using
        (Relation.ReflTransGen.refl : Relation.ReflTransGen R c c)
  | succ k ih =>
      have hstep : R (flatUpVertex c k) (flatUpVertex c (k + 1)) := by
        constructor
        · have hvertex : flatUpVertex c (k + 1) =
              ((flatUpVertex c k).1, (flatUpVertex c k).2.1,
                (flatUpVertex c k).2.2 + 1) := by
            simp [flatUpVertex]
            ring
          rw [hvertex]
          exact starAdjUp (flatUpVertex c k)
        · exact (hspin (k + 1)).trans hbase.symm
      simpa [R] using Relation.ReflTransGen.tail ih hstep


private theorem flatIsingConfig_bubbleFree (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsBubbleFree n Θ₁ Θ₂ M (flatIsingConfig n Θ₁ Θ₂) := by
  change ∀ c : ℤ × ℤ × ℤ, ∃ c' : ℤ × ℤ × ℤ,
    Relation.ReflTransGen
      (fun a b => StarAdj a b ∧
        flatIsingConfig n Θ₁ Θ₂ b = flatIsingConfig n Θ₁ Θ₂ c) c c' ∧
      (if flatIsingConfig n Θ₁ Θ₂ c = true then
        InBottomSlab n Θ₁ Θ₂ M c' else InTopSlab n Θ₁ Θ₂ M c')
  intro c
  cases hσ : flatIsingConfig n Θ₁ Θ₂ c with
  | true =>
      have hlevel : flatIsingLevel n Θ₁ Θ₂ c < 0 :=
        of_decide_eq_true (by simpa [flatIsingConfig] using hσ)
      have hpath : Relation.ReflTransGen
          (fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = true)
          c (flatDownVertex c (M + 1)) := by
        simpa [hσ] using flatDownPath n Θ₁ Θ₂ c (M + 1) hlevel
      refine ⟨flatDownVertex c (M + 1), hpath, ?_⟩
      simp
      have hend : flatIsingLevel n Θ₁ Θ₂ (flatDownVertex c (M + 1)) < -(M : ℝ) := by
        rw [flatIsingLevel_downVertex]
        push_cast
        linarith
      dsimp [InBottomSlab, flatIsingLevel] at hend ⊢
      linarith
  | false =>
      have hnot : ¬ flatIsingLevel n Θ₁ Θ₂ c < 0 :=
        of_decide_eq_false (by simpa [flatIsingConfig] using hσ)
      have hlevel : 0 ≤ flatIsingLevel n Θ₁ Θ₂ c := le_of_not_gt hnot
      have hpath : Relation.ReflTransGen
          (fun a b => StarAdj a b ∧ flatIsingConfig n Θ₁ Θ₂ b = false)
          c (flatUpVertex c (M + 1)) := by
        simpa [hσ] using flatUpPath n Θ₁ Θ₂ c (M + 1) hlevel
      refine ⟨flatUpVertex c (M + 1), hpath, ?_⟩
      simp
      have hend : (M : ℝ) < flatIsingLevel n Θ₁ Θ₂ (flatUpVertex c (M + 1)) := by
        rw [flatIsingLevel_upVertex]
        push_cast
        linarith
      dsimp [InTopSlab, flatIsingLevel] at hend ⊢
      linarith


/-- The bubble-free subset of the tilted Ising configurations is nonempty. -/
theorem tiltedConfigs_bubbleFree_nonempty (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    {σ ∈ tiltedConfigs n Θ₁ Θ₂ M | IsBubbleFree n Θ₁ Θ₂ M σ}.Nonempty :=
  ⟨flatIsingConfig n Θ₁ Θ₂, flatIsingConfig_mem n Θ₁ Θ₂ M,
    flatIsingConfig_bubbleFree n Θ₁ Θ₂ M⟩

/-- A Gibbs law with a summable positive partition function is a probability measure. -/
theorem gibbsLaw_isProbabilityMeasure_of_summable {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E : α → ℝ) (obs : α → γ) (β : ℝ)
    (hsum : Summable (fun a : S => Real.exp (-β * E a))) (hne : S.Nonempty) :
    IsProbabilityMeasure (gibbsLaw S E obs β) := by
  let w : S → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (-β * E a))
  let Z : ℝ≥0∞ := ∑' a : S, w a
  have hZtop : Z ≠ (⊤ : ℝ≥0∞) := by
    dsimp [Z, w]
    exact hsum.tsum_ofReal_ne_top
  have hZzero : Z ≠ 0 := by
    intro hZ
    have hterms : ∀ a : S, w a = 0 :=
      ENNReal.tsum_eq_zero.mp (by simpa [Z] using hZ)
    obtain ⟨a, ha⟩ := hne
    let a' : S := ⟨a, ha⟩
    have hpos : 0 < w a' := by
      dsimp [w]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact (ne_of_gt hpos) (hterms a')
  rw [isProbabilityMeasure_iff]
  change Z⁻¹ *
      (Measure.sum (fun a : S => w a • Measure.dirac (obs a))) Set.univ = 1
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul,
    mul_one]
  change Z⁻¹ * Z = 1
  exact ENNReal.inv_mul_cancel hZzero hZtop

/-- The interface Gibbs law is a probability measure for every inverse temperature. -/
theorem interfaceLaw_isProbabilityMeasure (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (M : ℕ) :
    IsProbabilityMeasure (interfaceLaw β n Θ₁ Θ₂ M) := by
  let S := {σ ∈ tiltedConfigs n Θ₁ Θ₂ M | IsBubbleFree n Θ₁ Θ₂ M σ}
  have hfinite : S.Finite :=
    (tiltedConfigs_finite n Θ₁ Θ₂ M).subset (by intro σ hσ; exact hσ.1)
  have hnonempty : S.Nonempty := tiltedConfigs_bubbleFree_nonempty n Θ₁ Θ₂ M
  haveI : Fintype S := hfinite.fintype
  have hsum : Summable (fun σ : S => Real.exp (-β * (isingEnergy n σ : ℝ))) :=
    (hasSum_fintype _).summable
  simpa [interfaceLaw, S] using
    (gibbsLaw_isProbabilityMeasure_of_summable S
      (fun σ => (isingEnergy n σ : ℝ))
      (fun σ x => columnHeight σ x - columnHeight σ (0, 0)) β hsum hnonempty)

end TiltedIsing

end
