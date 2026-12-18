-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.PhaseTree.Slabs
import Mathlib.Tactic

/-!
# Finiteness of the spin-component quotient

Reduce the horizontal coordinates modulo the period, then use the two fixed
slabs to replace everything outside a finite box by the end representatives.
-/

public section

namespace TiltedIsing.Impl

/-- Every cube has a period-equivalent representative in the horizontal fundamental domain. -/
theorem exists_fundamental_cube (n Θ₁ Θ₂ : ℕ+) (c : ℤ × ℤ × ℤ) :
    ∃ d : ℤ × ℤ × ℤ, InPeriodLattice n Θ₁ Θ₂ (d - c) ∧
      0 ≤ d.1 ∧ d.1 < ((n : ℕ) : ℤ) ∧ 0 ≤ d.2.1 ∧ d.2.1 < ((n : ℕ) : ℤ) := by
  have hn : (0 : ℤ) < ((n : ℕ) : ℤ) := by exact_mod_cast n.pos
  refine ⟨(c.1 % ((n : ℕ) : ℤ), c.2.1 % ((n : ℕ) : ℤ),
      c.2.2 + (c.1 / ((n : ℕ) : ℤ)) * ((Θ₁ : ℕ) : ℤ) +
        (c.2.1 / ((n : ℕ) : ℤ)) * ((Θ₂ : ℕ) : ℤ)), ?_,
      Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn,
      Int.emod_nonneg _ hn.ne', Int.emod_lt_of_pos _ hn⟩
  refine ⟨-(c.1 / ((n : ℕ) : ℤ)), -(c.2.1 / ((n : ℕ) : ℤ)), ?_⟩
  have hx := Int.emod_add_mul_ediv c.1 ((n : ℕ) : ℤ)
  have hy := Int.emod_add_mul_ediv c.2.1 ((n : ℕ) : ℤ)
  ext <;> dsimp
  · nlinarith only [hx]
  · nlinarith only [hy]
  · ring

/-- Outside the slabs, a fundamental-domain cube lies in a fixed finite box. -/
theorem fundamental_cube_bounds (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (c : ℤ × ℤ × ℤ)
    (hx : 0 ≤ c.1) (hx' : c.1 < ((n : ℕ) : ℤ))
    (hy : 0 ≤ c.2.1) (hy' : c.2.1 < ((n : ℕ) : ℤ))
    (hb : ¬InBottomSlab n Θ₁ Θ₂ M c) (ht : ¬InTopSlab n Θ₁ Θ₂ M c) :
    -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1 ≤ c.2.2 ∧
      c.2.2 ≤ (M : ℤ) + 1 := by
  have hn : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
  have hxR : (c.1 : ℝ) + 1 / 2 ≤ ((n : ℕ) : ℝ) := by
    have : (c.1 : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast (show c.1 + 1 ≤ ((n : ℕ) : ℤ) by omega)
    linarith
  have hyR : (c.2.1 : ℝ) + 1 / 2 ≤ ((n : ℕ) : ℝ) := by
    have : (c.2.1 : ℝ) + 1 ≤ ((n : ℕ) : ℝ) := by exact_mod_cast (show c.2.1 + 1 ≤ ((n : ℕ) : ℤ) by omega)
    linarith
  have hlo : (0 : ℝ) ≤
      (((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ) := by
    apply div_nonneg _ hn.le
    have hx0 : (0 : ℝ) ≤ (c.1 : ℝ) := by exact_mod_cast hx
    have hy0 : (0 : ℝ) ≤ (c.2.1 : ℝ) := by exact_mod_cast hy
    positivity
  have hhi :
      (((Θ₁ : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((Θ₂ : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / ((n : ℕ) : ℝ) ≤
      ((Θ₁ : ℕ) : ℝ) + ((Θ₂ : ℕ) : ℝ) := by
    apply (div_le_iff₀ hn).mpr
    calc
      _ ≤ ((Θ₁ : ℕ) : ℝ) * ((n : ℕ) : ℝ) +
          ((Θ₂ : ℕ) : ℝ) * ((n : ℕ) : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hxR (by positivity))
          (mul_le_mul_of_nonneg_left hyR (by positivity))
      _ = _ := by ring
  unfold InBottomSlab at hb
  unfold InTopSlab at ht
  push Not at hb ht
  constructor
  · have hr : -(M : ℝ) - ((Θ₁ : ℕ) : ℝ) - ((Θ₂ : ℕ) : ℝ) - 1 ≤ (c.2.2 : ℝ) := by
      linarith only [hb, hhi]
    exact_mod_cast hr
  · have hr : (c.2.2 : ℝ) ≤ (M : ℝ) + 1 := by linarith only [ht, hlo]
    exact_mod_cast hr

/-- The finiteness conjunct of the phase-tree statement. -/
theorem phaseTree_finite (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (σ : ℤ × ℤ × ℤ → Bool)
    (hσ : σ ∈ tiltedConfigs n Θ₁ Θ₂ M) : Finite (Quot (SameSpinComponent n Θ₁ Θ₂ σ)) := by
  classical
  let lo : ℤ × ℤ × ℤ := (0, 0, -(M : ℤ) - ((Θ₁ : ℕ) : ℤ) - ((Θ₂ : ℕ) : ℤ) - 1)
  let hi : ℤ × ℤ × ℤ := (((n : ℕ) : ℤ), ((n : ℕ) : ℤ), (M : ℤ) + 1)
  let q : ℤ × ℤ × ℤ → Quot (SameSpinComponent n Θ₁ Θ₂ σ) := Quot.mk _
  have hf : (insert (q lo) (insert (q (0, 0, (M : ℤ) + 1)) (q '' Set.Icc lo hi))).Finite :=
    ((Set.finite_Icc lo hi).image q).insert _ |>.insert _
  apply Finite.of_finite_univ
  apply hf.subset
  intro C _
  induction C using Quot.inductionOn with
  | h c =>
    obtain ⟨d, hp, hx, hx', hy, hy'⟩ := exists_fundamental_cube n Θ₁ Θ₂ c
    have he : q c = q d := Quot.sound (sameSpinComponent_period n Θ₁ Θ₂ M σ hσ hp)
    change q c ∈ _
    rw [he]
    by_cases hb : InBottomSlab n Θ₁ Θ₂ M d
    · have hd : q d = q lo := Quot.sound (phaseTree_bottom n Θ₁ Θ₂ M σ hσ d hb)
      rw [hd]
      exact Set.mem_insert _ _
    · by_cases ht : InTopSlab n Θ₁ Θ₂ M d
      · have hd : q d = q (0, 0, (M : ℤ) + 1) := Quot.sound (phaseTree_top n Θ₁ Θ₂ M σ hσ d ht)
        rw [hd]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · obtain ⟨hz, hz'⟩ := fundamental_cube_bounds n Θ₁ Θ₂ M d hx hx' hy hy' hb ht
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
          ⟨d, ⟨⟨hx, hy, hz⟩, ⟨hx'.le, hy'.le, hz'⟩⟩, rfl⟩)

end TiltedIsing.Impl
