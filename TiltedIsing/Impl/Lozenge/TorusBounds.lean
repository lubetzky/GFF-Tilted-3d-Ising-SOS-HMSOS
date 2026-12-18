-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.TorusLattice

/-!
# Separation of period translates

These integer-coordinate estimates underlie the local embedding and compact-slope
assertions of §3.1.3 [`sec:periodic-hmsos`].
-/

@[expose] public section

namespace TiltedIsing.Impl.Lozenge

/-- A nonzero diagonal period has coordinate ℓ¹ length at least `n`.
Unlike the transverse bound, this estimate needs no compact-slope restriction. -/
theorem diagonalLattice_shortest (n Θ₁ Θ₂ : ℕ+) (v : HexCoord)
    (hv : v ∈ diagonalLattice n Θ₁ Θ₂) (hne : v ≠ 0) :
    ((n : ℕ) : ℤ) ≤ |v.1| + |v.2| := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hv
  change ((n : ℕ) : ℤ) ≤
    |a * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ))| +
    |b * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ))|
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  have ht₂ : (0 : ℤ) < (Θ₂ : ℕ) := by exact_mod_cast Θ₂.pos
  by_cases hab : a = b
  · subst b
    have ha : a ≠ 0 := by
      intro ha
      subst a
      exact hne (map_zero _)
    have hA : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
    have hsum : (0 : ℤ) ≤ (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by omega
    have heq : a * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - a * (Θ₂ : ℕ)) =
        a * ((n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ)) := by ring
    rw [heq, abs_mul, abs_of_nonneg hsum]
    have := abs_nonneg (a * (n : ℕ) + a * (Θ₁ : ℕ) + a * (Θ₂ : ℕ))
    nlinarith
  · have hA : (1 : ℤ) ≤ |a - b| := Int.one_le_abs (sub_ne_zero.mpr hab)
    have ht := abs_sub_le
      (a * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ)))
      0 (b * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ)))
    simp only [sub_zero, zero_sub, abs_neg] at ht
    rw [show a * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ)) -
        (b * (n : ℕ) - (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ))) =
        (a - b) * (n : ℕ) by ring, abs_mul, abs_of_pos hn] at ht
    nlinarith

/-- The corresponding transverse estimate, §3.1.3 [`sec:periodic-hmsos`]. -/
theorem transverseLattice_shortest (n Θ₁ Θ₂ : ℕ+) (v : HexCoord)
    (hv : v ∈ transverseLattice n Θ₁ Θ₂) (hne : v ≠ 0) :
    min ((n : ℕ) : ℤ) (Θ₁ : ℕ) ≤ |v.1| + |v.2| := by
  obtain ⟨⟨a, b⟩, rfl⟩ := hv
  change min ((n : ℕ) : ℤ) (Θ₁ : ℕ) ≤
    |b * (n : ℕ)| + |-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ)|
  have hn : (0 : ℤ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ : (0 : ℤ) < (Θ₁ : ℕ) := by exact_mod_cast Θ₁.pos
  by_cases hb : b = 0
  · subst b
    have ha : a ≠ 0 := by
      intro ha
      subst a
      exact hne (by simp [transversePeriods, physicalPeriods, transverseProjection])
    have hA : (1 : ℤ) ≤ |a| := Int.one_le_abs ha
    simp only [zero_mul, abs_zero, sub_zero, abs_neg, abs_mul, abs_of_pos ht₁, zero_add]
    have := min_le_right ((n : ℕ) : ℤ) (Θ₁ : ℕ)
    nlinarith
  · have hB : (1 : ℤ) ≤ |b| := Int.one_le_abs hb
    rw [abs_mul, abs_of_pos hn]
    have := min_le_left ((n : ℕ) : ℤ) (Θ₁ : ℕ)
    have := abs_nonneg (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ))
    nlinarith

/-- A coordinate ℓ¹ ball of radius `R` embeds when `2R < n`.
In particular radius-five neighborhoods embed for `n > 20` even if the
neighborhood uses coordinate ℓ∞ distance. -/
theorem diagonalTorus_injectiveOn_ball (n Θ₁ Θ₂ : ℕ+) (R : ℤ)
    (hR : 2 * R < (n : ℕ)) :
    Set.InjOn (QuotientAddGroup.mk : HexCoord → DiagonalTorus n Θ₁ Θ₂)
      {v | |v.1| + |v.2| ≤ R} := by
  intro v hv w hw he
  have hmem : v - w ∈ diagonalLattice n Θ₁ Θ₂ :=
    QuotientAddGroup.eq_iff_sub_mem.mp he
  by_contra hne
  have h := diagonalLattice_shortest n Θ₁ Θ₂ (v - w) hmem
    (sub_ne_zero.mpr hne)
  have h₁ := abs_sub_le v.1 0 w.1
  simp only [sub_zero, zero_sub, abs_neg] at h₁
  have h₂ := abs_sub_le v.2 0 w.2
  simp only [sub_zero, zero_sub, abs_neg] at h₂
  change |v.1| + |v.2| ≤ R at hv
  change |w.1| + |w.2| ≤ R at hw
  change ((n : ℕ) : ℤ) ≤ |v.1 - w.1| + |v.2 - w.2| at h
  omega

/-- Compact slopes in the positive quadrant, §3.1.3 [`sec:periodic-hmsos`]. -/
def CompactPositiveSlopes (K : Set (ℝ × ℝ)) : Prop :=
  IsCompact K ∧ ∀ p ∈ K, 0 < p.1 ∧ 0 < p.2

/-- Compactness gives uniform lower and upper coordinate bounds before the
period parameters are chosen. -/
theorem compactPositiveSlopes_bounds (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ 1 ∧ 0 < C ∧
      ∀ p ∈ K, c ≤ p.1 ∧ p.1 ≤ C ∧ p.2 ≤ C := by
  by_cases he : K.Nonempty
  · obtain ⟨p, hp, hmin⟩ := hK.1.exists_isMinOn he continuous_fst.continuousOn
    obtain ⟨q, hq, hmax⟩ := hK.1.exists_isMaxOn he
      (continuous_fst.add continuous_snd).continuousOn
    refine ⟨min 1 p.1, q.1 + q.2, lt_min zero_lt_one (hK.2 p hp).1,
      min_le_left _ _, add_pos (hK.2 q hq).1 (hK.2 q hq).2, ?_⟩
    intro r hr
    have hlo := hmin hr
    have hhi : r.1 + r.2 ≤ q.1 + q.2 := hmax hr
    have hrpos := hK.2 r hr
    exact ⟨le_trans (min_le_right _ _) hlo, by linarith, by linarith⟩
  · refine ⟨1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    intro p hp
    exact (he ⟨p, hp⟩).elim

/-- Coordinate ℓ¹ length, used to compare both flat geometries. -/
noncomputable def coordinateLength (p : ℝ × ℝ) : ℝ := |p.1| + |p.2|

/-- Real coordinates of an integer lattice point. -/
def realHex (p : HexCoord) : ℝ × ℝ := (p.1, p.2)

/-- A closed fundamental parallelogram for two displayed lattice generators,
§3.1.3 [`sec:periodic-hmsos`]. -/
def periodParallelogram (p q : HexCoord) : Set (ℝ × ℝ) :=
  {v | ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
    v = a • realHex p + b • realHex q}

/-- The diameter of a parallelogram is bounded by the sum of its side lengths
in coordinate ℓ¹ distance. -/
theorem periodParallelogram_length_le (p q : HexCoord) (v w : ℝ × ℝ)
    (hv : v ∈ periodParallelogram p q) (hw : w ∈ periodParallelogram p q) :
    coordinateLength (v - w) ≤ coordinateLength (realHex p) + coordinateLength (realHex q) := by
  obtain ⟨a, ha, b, hb, rfl⟩ := hv
  obtain ⟨c, hc, d, hd, rfl⟩ := hw
  have hac : |a - c| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1, hc.2], by linarith [ha.2, hc.1]⟩
  have hbd : |b - d| ≤ 1 := abs_le.mpr ⟨by linarith [hb.1, hd.2], by linarith [hb.2, hd.1]⟩
  have h₁ := abs_add_le ((a-c) * (p.1 : ℝ)) ((b-d) * (q.1 : ℝ))
  have h₂ := abs_add_le ((a-c) * (p.2 : ℝ)) ((b-d) * (q.2 : ℝ))
  simp only [abs_mul] at h₁ h₂
  have he₁ : a * (p.1 : ℝ) + b * (q.1 : ℝ) -
      (c * (p.1 : ℝ) + d * (q.1 : ℝ)) = (a-c) * (p.1 : ℝ) + (b-d) * (q.1 : ℝ) := by ring
  have he₂ : a * (p.2 : ℝ) + b * (q.2 : ℝ) -
      (c * (p.2 : ℝ) + d * (q.2 : ℝ)) = (a-c) * (p.2 : ℝ) + (b-d) * (q.2 : ℝ) := by ring
  change |a * (p.1 : ℝ) + b * (q.1 : ℝ) - (c * (p.1 : ℝ) + d * (q.1 : ℝ))| +
    |a * (p.2 : ℝ) + b * (q.2 : ℝ) - (c * (p.2 : ℝ) + d * (q.2 : ℝ))| ≤ _
  rw [he₁, he₂]
  unfold coordinateLength realHex
  dsimp
  nlinarith [abs_nonneg (p.1 : ℝ), abs_nonneg (p.2 : ℝ),
    abs_nonneg (q.1 : ℝ), abs_nonneg (q.2 : ℝ)]

/-- Uniform compact-slope separation of both period lattices in coordinate
length. Constants are chosen before `n, Θ₁, Θ₂`, as required at §3.1.3 [`sec:periodic-hmsos`]. -/
theorem compactSlopes_shortest_coordinate (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ c : ℝ, 0 < c ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ v : HexCoord, v ≠ 0 →
        (v ∈ transverseLattice n Θ₁ Θ₂ → c * (n : ℕ) ≤ coordinateLength (realHex v)) ∧
        (v ∈ diagonalLattice n Θ₁ Θ₂ → c * (n : ℕ) ≤ coordinateLength (realHex v)) := by
  obtain ⟨c, C, hc, hc1, _, hbounds⟩ := compactPositiveSlopes_bounds K hK
  refine ⟨c, hc, ?_⟩
  intro n Θ₁ Θ₂ hs v hne
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht := (hbounds _ hs).1
  have ht' : c * (n : ℕ) ≤ (Θ₁ : ℕ) := (le_div_iff₀ hn).mp ht
  have hn' : c * (n : ℕ) ≤ (n : ℕ) := by nlinarith
  constructor
  · intro hv
    have h := transverseLattice_shortest n Θ₁ Θ₂ v hv hne
    have h' : min ((n : ℕ) : ℝ) (Θ₁ : ℕ) ≤ coordinateLength (realHex v) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast h
    exact (le_min hn' ht').trans h'
  · intro hv
    have h := diagonalLattice_shortest n Θ₁ Θ₂ v hv hne
    have h' : ((n : ℕ) : ℝ) ≤ coordinateLength (realHex v) := by
      dsimp [coordinateLength, realHex]
      exact_mod_cast h
    exact hn'.trans h'

/-- The sum of the two transverse side lengths in coordinate length. -/
theorem transversePeriods_side_lengths (n Θ₁ Θ₂ : ℕ+) :
    coordinateLength (realHex (transversePeriods n Θ₁ Θ₂ (1, 0))) +
      coordinateLength (realHex (transversePeriods n Θ₁ Θ₂ (0, 1))) =
        (n : ℕ) + (Θ₁ : ℕ) + (Θ₂ : ℕ) := by
  simp [transversePeriods_apply, coordinateLength, realHex]
  <;> ring


/-- The sum of the two diagonal side lengths in coordinate length. -/
theorem diagonalPeriods_side_lengths (n Θ₁ Θ₂ : ℕ+) :
    coordinateLength (realHex (diagonalPeriods n Θ₁ Θ₂ (1, 0))) +
      coordinateLength (realHex (diagonalPeriods n Θ₁ Θ₂ (0, 1))) =
        2 * (n : ℕ) + 2 * (Θ₁ : ℕ) + 2 * (Θ₂ : ℕ) := by
  rw [diagonalPeriods_apply, diagonalPeriods_apply]
  simp [coordinateLength, realHex, abs_of_nonneg (show (0 : ℝ) ≤ (n : ℕ) + (Θ₁ : ℕ) by positivity),
    abs_of_nonneg (show (0 : ℝ) ≤ (n : ℕ) + (Θ₂ : ℕ) by positivity)]
  <;> ring

/-- Uniform fundamental-domain diameter bounds for both period lattices, in
coordinate length. The constants depend on the compact slope set only. -/
theorem compactSlopes_diameter_coordinate (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n Θ₁ Θ₂ : ℕ+,
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ u v : ℝ × ℝ,
        (u ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1, 0))
            (transversePeriods n Θ₁ Θ₂ (0, 1)) →
          v ∈ periodParallelogram (transversePeriods n Θ₁ Θ₂ (1, 0))
            (transversePeriods n Θ₁ Θ₂ (0, 1)) → coordinateLength (u-v) ≤ C * (n : ℕ)) ∧
        (u ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1, 0))
            (diagonalPeriods n Θ₁ Θ₂ (0, 1)) →
          v ∈ periodParallelogram (diagonalPeriods n Θ₁ Θ₂ (1, 0))
            (diagonalPeriods n Θ₁ Θ₂ (0, 1)) → coordinateLength (u-v) ≤ C * (n : ℕ)) := by
  obtain ⟨c, C, _, _, hC, hbounds⟩ := compactPositiveSlopes_bounds K hK
  refine ⟨2 + 4*C, by positivity, ?_⟩
  intro n Θ₁ Θ₂ hs u v
  have hn : (0 : ℝ) < (n : ℕ) := by exact_mod_cast n.pos
  have ht₁ := (le_div_iff₀ hn).mp (hbounds _ hs).1
  have hu₁ := (div_le_iff₀ hn).mp (hbounds _ hs).2.1
  have hu₂ := (div_le_iff₀ hn).mp (hbounds _ hs).2.2
  constructor
  · intro hu hv
    have h := periodParallelogram_length_le _ _ u v hu hv
    rw [transversePeriods_side_lengths] at h
    nlinarith
  · intro hu hv
    have h := periodParallelogram_length_le _ _ u v hu hv
    rw [diagonalPeriods_side_lengths] at h
    nlinarith

end TiltedIsing.Impl.Lozenge

end
