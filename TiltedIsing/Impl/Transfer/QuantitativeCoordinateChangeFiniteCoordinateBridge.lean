-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.TestPairing
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

import Mathlib.Tactic

/-!
# Finite coordinates from cell pairings

For a test whose integral over each rescaled lattice cell is the Kronecker delta at one site, the
frozen pairing returns exactly the centered height at that site. This is the deterministic adapter
between finite lattice height vectors and finite vectors of test pairings used before applying the
countable-product theorem (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open scoped Topology ContDiff

/-- The integral of a test over the frozen `k`-scale cell based at `x`. -/
noncomputable def coordinateChangeFrozenCellIntegral (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : ℤ × ℤ) : ℝ :=
  ∫ u in {u : EuclideanSpace ℝ (Fin 2) |
      (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}, f u

/-- The Euclidean center of a frozen lattice cell. -/
noncomputable def coordinateChangeFrozenCellCenter (k : ℕ+)
    (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![((z.1 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ),
    ((z.2 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ)]

/-- A normalized smooth bump supported strictly inside a frozen lattice cell. -/
noncomputable def coordinateChangeFrozenCellBump (k : ℕ+)
    (z : ℤ × ℤ) : ContDiffBump (coordinateChangeFrozenCellCenter k z) where
  rIn := 1 / (8 * ((k : ℕ) : ℝ))
  rOut := 1 / (4 * ((k : ℕ) : ℝ))
  rIn_pos := by positivity
  rIn_lt_rOut := by
    have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    field_simp [ne_of_gt hk]
    norm_num

/-- The smooth unit-mass test in the cell based at `z`. -/
noncomputable def coordinateChangeFrozenCellTest (k : ℕ+)
    (z : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) → ℝ :=
  (coordinateChangeFrozenCellBump k z).normed volume

/-- Smoothness and compact support of the lattice cell test. -/
theorem coordinateChangeFrozenCellTest_contDiff_hasCompactSupport
    (k : ℕ+) (z : ℤ × ℤ) :
    ContDiff ℝ ∞ (coordinateChangeFrozenCellTest k z) ∧
      HasCompactSupport (coordinateChangeFrozenCellTest k z) := by
  exact ⟨(coordinateChangeFrozenCellBump k z).contDiff_normed,
    (coordinateChangeFrozenCellBump k z).hasCompactSupport_normed⟩

/-- Nonzero values of the bump lie in the half-open cell where it was placed. -/
theorem coordinateChangeFrozenCellTest_ne_zero_mem_cell
    (k : ℕ+) (z : ℤ × ℤ) (u : EuclideanSpace ℝ (Fin 2))
    (hu : coordinateChangeFrozenCellTest k z u ≠ 0) :
    (z.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((z.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (z.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((z.2 : ℝ) + 1) / ((k : ℕ) : ℝ) := by
  let c := coordinateChangeFrozenCellCenter k z
  let r := ((k : ℕ) : ℝ)⁻¹ * 4⁻¹
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hradius : (coordinateChangeFrozenCellBump k z).rOut = r := by
    simp [coordinateChangeFrozenCellBump, r]
  have hball : u ∈ Metric.ball c r := by
    have hs : u ∈ Function.support (coordinateChangeFrozenCellTest k z) := by
      simpa only [Function.mem_support] using hu
    rw [coordinateChangeFrozenCellTest,
      (coordinateChangeFrozenCellBump k z).support_normed_eq] at hs
    rw [hradius] at hs
    simpa [c] using hs
  have hnorm : ‖u - c‖ < r := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hball
  have hcoord (i : Fin 2) : |u i - c i| < r := by
    have hcomponent := PiLp.norm_apply_le (p := 2) (β := fun _ : Fin 2 => ℝ)
      (u - c) i
    have hcomponent' : |u i - c i| ≤ ‖u - c‖ := by
      simpa [Real.norm_eq_abs] using hcomponent
    exact hcomponent'.trans_lt hnorm
  have hc0 : c 0 = ((z.1 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) := by
    simp [c, coordinateChangeFrozenCellCenter]
  have hc1 : c 1 = ((z.2 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) := by
    simp [c, coordinateChangeFrozenCellCenter]
  constructor
  · have hh := hcoord 0
    rw [hc0] at hh
    have hlo := (abs_lt.mp hh).1
    have hmid : (z.1 : ℝ) / ((k : ℕ) : ℝ) <
        ((z.1 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) - r := by
      dsimp [r]
      field_simp [ne_of_gt hk]
      nlinarith
    linarith
  · constructor
    · have hh := hcoord 0
      rw [hc0] at hh
      have hhi := (abs_lt.mp hh).2
      have hmid : ((z.1 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) + r <
          ((z.1 : ℝ) + 1) / ((k : ℕ) : ℝ) := by
        dsimp [r]
        field_simp [ne_of_gt hk]
        nlinarith
      linarith
    · constructor
      · have hh := hcoord 1
        rw [hc1] at hh
        have hlo := (abs_lt.mp hh).1
        have hmid : (z.2 : ℝ) / ((k : ℕ) : ℝ) <
            ((z.2 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) - r := by
          dsimp [r]
          field_simp [ne_of_gt hk]
          nlinarith
        linarith
      · have hh := hcoord 1
        rw [hc1] at hh
        have hhi := (abs_lt.mp hh).2
        have hmid : ((z.2 : ℝ) + 1 / 2) / ((k : ℕ) : ℝ) + r <
            ((z.2 : ℝ) + 1) / ((k : ℕ) : ℝ) := by
          dsimp [r]
          field_simp [ne_of_gt hk]
          nlinarith
        linarith

/-- Distinct frozen half-open cells do not overlap. -/
private theorem coordinateChangeFrozenCells_noOverlap
    (k : ℕ+) (x z : ℤ × ℤ) (hne : x ≠ z)
    (u : EuclideanSpace ℝ (Fin 2))
    (hx : (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ))
    (hz : (z.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
      u 0 < ((z.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
      (z.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
      u 1 < ((z.2 : ℝ) + 1) / ((k : ℕ) : ℝ)) : False := by
  have hk : 0 < ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
  have hcoords : x.1 ≠ z.1 ∨ x.2 ≠ z.2 := by
    by_contra h
    apply hne
    exact Prod.ext (not_not.mp (not_or.mp h).1) (not_not.mp (not_or.mp h).2)
  rcases hcoords with hfirst | hsecond
  · rcases lt_or_gt_of_ne hfirst with hlt | hgt
    · have hsucc : x.1 + 1 ≤ z.1 := by omega
      have hnum : (x.1 : ℝ) + 1 ≤ (z.1 : ℝ) := by exact_mod_cast hsucc
      have hdiv := (div_le_div_iff_of_pos_right hk).2 hnum
      linarith [hx.2.1, hz.1]
    · have hsucc : z.1 + 1 ≤ x.1 := by omega
      have hnum : (z.1 : ℝ) + 1 ≤ (x.1 : ℝ) := by exact_mod_cast hsucc
      have hdiv := (div_le_div_iff_of_pos_right hk).2 hnum
      linarith [hz.2.1, hx.1]
  · rcases lt_or_gt_of_ne hsecond with hlt | hgt
    · have hsucc : x.2 + 1 ≤ z.2 := by omega
      have hnum : (x.2 : ℝ) + 1 ≤ (z.2 : ℝ) := by exact_mod_cast hsucc
      have hdiv := (div_le_div_iff_of_pos_right hk).2 hnum
      linarith [hx.2.2.2, hz.2.2.1]
    · have hsucc : z.2 + 1 ≤ x.2 := by omega
      have hnum : (z.2 : ℝ) + 1 ≤ (x.2 : ℝ) := by exact_mod_cast hsucc
      have hdiv := (div_le_div_iff_of_pos_right hk).2 hnum
      linarith [hz.2.2.2, hx.2.2.1]

/-- The smooth cell test integrates to the Kronecker delta on the frozen cells. -/
theorem coordinateChangeFrozenCellTest_cellIntegrals (k : ℕ+)
    (z x : ℤ × ℤ) :
    coordinateChangeFrozenCellIntegral k (coordinateChangeFrozenCellTest k z) x =
      if x = z then 1 else 0 := by
  unfold coordinateChangeFrozenCellIntegral
  by_cases h : x = z
  · subst x
    rw [if_pos rfl]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact (coordinateChangeFrozenCellBump k z).integral_normed
    · intro u hu
      by_contra hne
      exact hu (coordinateChangeFrozenCellTest_ne_zero_mem_cell k z u hne)
  · rw [if_neg h]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro u hu
    by_contra hne
    have hz := coordinateChangeFrozenCellTest_ne_zero_mem_cell k z u hne
    exact coordinateChangeFrozenCells_noOverlap k x z h u hu hz

/-- If all frozen cell integrals vanish except for a unit integral at `z`, `testPairing` is the
centered height at `z`. -/
theorem testPairing_eq_centered_coordinate_of_cellIntegrals
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ)
    (hcell : ∀ x, coordinateChangeFrozenCellIntegral k f x = if x = z then 1 else 0) :
    TiltedIsing.testPairing μ k f h =
      (h z : ℝ) - ∫ g, (g z : ℝ) ∂μ := by
  unfold TiltedIsing.testPairing
  calc
    ∑' x : ℤ × ℤ, ((h x : ℝ) - ∫ g, (g x : ℝ) ∂μ) *
        coordinateChangeFrozenCellIntegral k f x =
      ((h z : ℝ) - ∫ g, (g z : ℝ) ∂μ) := by
        rw [tsum_eq_single z]
        · simp [hcell]
        · intro x hx
          simp [hcell, hx]
    _ = (h z : ℝ) - ∫ g, (g z : ℝ) ∂μ := rfl

/-- The same cell calculation applies coordinatewise to any finite lattice observation vector. -/
theorem testPairing_vector_eq_centered_coordinates_of_cellIntegrals
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+) (m : ℕ)
    (f : Fin m → EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (z : Fin m → ℤ × ℤ)
    (hcell : ∀ i x, coordinateChangeFrozenCellIntegral k (f i) x =
      if x = z i then 1 else 0) :
    ∀ i, TiltedIsing.testPairing μ k (f i) h =
      (h (z i) : ℝ) - ∫ g, (g (z i) : ℝ) ∂μ := by
  intro i
  exact testPairing_eq_centered_coordinate_of_cellIntegrals μ k (f i) h (z i)
    (hcell i)

/-- The normalized smooth bump in the cell based at `z` reads exactly the centered height at
that coordinate through the frozen pairing. -/
theorem testPairing_eq_centered_coordinate_smoothCellTest
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (h : ℤ × ℤ → ℤ) (z : ℤ × ℤ) :
    TiltedIsing.testPairing μ k (coordinateChangeFrozenCellTest k z) h =
      (h z : ℝ) - ∫ g, (g z : ℝ) ∂μ := by
  exact testPairing_eq_centered_coordinate_of_cellIntegrals μ k
    (coordinateChangeFrozenCellTest k z) h z
    (coordinateChangeFrozenCellTest_cellIntegrals k z)

/-- Any finite vector of centered lattice heights is read by the matching finite family of
smooth cell tests. -/
theorem testPairing_vector_eq_centered_coordinates_smoothCellTests
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+) (m : ℕ)
    (h : ℤ × ℤ → ℤ) (z : Fin m → ℤ × ℤ) :
    ∀ i, TiltedIsing.testPairing μ k
        (coordinateChangeFrozenCellTest k (z i)) h =
      (h (z i) : ℝ) - ∫ g, (g (z i) : ℝ) ∂μ := by
  intro i
  exact testPairing_eq_centered_coordinate_smoothCellTest μ k h (z i)

/-! ### HELPER Statement — finite-coordinate cell-pairing bridge

`testPairing_eq_centered_coordinate_of_cellIntegrals` states, verbatim:

```lean
theorem testPairing_eq_centered_coordinate_of_cellIntegrals
 (μ : Measure (ℤ × ℤ → ℤ)) (k: ℕ+)
 (f: EuclideanSpace ℝ (Fin 2) → ℝ) (h: ℤ × ℤ → ℤ) (z: ℤ × ℤ)
 (hcell: ∀ x, coordinateChangeFrozenCellIntegral k f x = if x = z then 1 else 0):
 TiltedIsing.testPairing μ k f h =
 (h z: ℝ) - ∫ g, (g z: ℝ) ∂μ
```

- `z` is the lattice coordinate being read and `hcell` is the single-cell integral identity.
- `testPairing_vector_eq_centered_coordinates_of_cellIntegrals` applies the same identity to every
 coordinate of a finite vector.
- `coordinateChangeFrozenCellTest` is a normalized `ContDiffBump` centered at the center of the
 scaled cell, with outer radius `1/(4k)`. Its support lies strictly inside that cell, so its
 cell integrals are exactly the Kronecker delta; `testPairing_eq_centered_coordinate_smoothCellTest`
 is the resulting concrete identity. The finite-vector form is
 `testPairing_vector_eq_centered_coordinates_smoothCellTests`.
- Transferring a particular sequence of finite-vector laws to these scale-dependent smooth tests
 still requires the corresponding law adapter.
- Source: §6.1 [`sec:quantitative-coordinate-change`].
-/

end TiltedIsing.Impl.Transfer

end
