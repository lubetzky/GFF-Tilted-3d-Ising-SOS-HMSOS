-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Frozen.Defs.TestPairing
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeCenteringNode

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Finite-cell continuity of the frozen pairing

The frozen `testPairing` is a sum of cell integrals. When two tests vanish on all cells outside a
fixed finite set, their pairing difference is controlled by the largest cell-integral error
times the finite sum of the absolute centered heights. This is the realization-wise L¹ bound
used to pass from smooth approximants to Lipschitz sine modes (§6.1 [`sec:quantitative-coordinate-change`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory

/-- The half-open Euclidean cell in the frozen definition of `testPairing`. -/
def coordinateChangeFrozenEuclideanCell (k : ℕ+) (x : ℤ × ℤ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | (x.1 : ℝ) / (k : ℝ) ≤ u 0 ∧ u 0 < ((x.1 : ℝ) + 1) / (k : ℝ) ∧
    (x.2 : ℝ) / (k : ℝ) ≤ u 1 ∧ u 1 < ((x.2 : ℝ) + 1) / (k : ℝ)}

private def coordinateChangeFrozenCellCoordinate (k : ℕ+) (x : ℤ × ℤ)
    (i : Fin 2) : Set ℝ :=
  if i.val = 0 then Set.Ico ((x.1 : ℝ) / (k : ℝ)) (((x.1 : ℝ) + 1) / (k : ℝ))
  else Set.Ico ((x.2 : ℝ) / (k : ℝ)) (((x.2 : ℝ) + 1) / (k : ℝ))

private theorem coordinateChangeFrozenCellCoordinate_volume (k : ℕ+) (x : ℤ × ℤ)
    (i : Fin 2) :
    volume (coordinateChangeFrozenCellCoordinate k x i) =
      ENNReal.ofReal ((k : ℝ)⁻¹) := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast k.pos
  fin_cases i
  · rw [coordinateChangeFrozenCellCoordinate, if_pos rfl, Real.volume_Ico]
    have hlen : (((x.1 : ℝ) + 1) / (k : ℝ)) - (x.1 : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ := by
      field_simp [ne_of_gt hk]
      ring
    rw [hlen]
  · rw [coordinateChangeFrozenCellCoordinate, if_neg (by decide), Real.volume_Ico]
    have hlen : (((x.2 : ℝ) + 1) / (k : ℝ)) - (x.2 : ℝ) / (k : ℝ) = (k : ℝ)⁻¹ := by
      field_simp [ne_of_gt hk]
      ring
    rw [hlen]

/-- Every frozen half-open Euclidean cell has area `k⁻²`. -/
theorem coordinateChangeFrozenEuclideanCell_volume (k : ℕ+) (x : ℤ × ℤ) :
    volume (coordinateChangeFrozenEuclideanCell k x) =
      ENNReal.ofReal ((k : ℝ)⁻¹) * ENNReal.ofReal ((k : ℝ)⁻¹) := by
  have hcell : coordinateChangeFrozenEuclideanCell k x =
      (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ)) ⁻¹'
        Set.univ.pi (coordinateChangeFrozenCellCoordinate k x) := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_univ_pi,
      coordinateChangeFrozenEuclideanCell]
    constructor
    · rintro ⟨h00, h01, h10, h11⟩ i
      fin_cases i
      · simpa [coordinateChangeFrozenCellCoordinate] using And.intro h00 h01
      · simpa [coordinateChangeFrozenCellCoordinate] using And.intro h10 h11
    · intro hu
      have hu0 := hu (0 : Fin 2)
      have hu1 := hu (1 : Fin 2)
      rcases hu0 with ⟨h00, h01⟩
      rcases hu1 with ⟨h10, h11⟩
      exact ⟨h00, h01, h10, h11⟩
  rw [hcell]
  have hmeas : MeasurableSet (Set.univ.pi (coordinateChangeFrozenCellCoordinate k x)) :=
    MeasurableSet.univ_pi fun i => by
      by_cases hi : i.val = 0 <;>
        simp [coordinateChangeFrozenCellCoordinate, hi, measurableSet_Ico]
  rw [(PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet]
  rw [volume_pi_pi]
  simp_rw [coordinateChangeFrozenCellCoordinate_volume]
  simp [Fin.prod_univ_two, pow_two]
  <;> ring

/-- The sup-norm estimate on a single frozen cell. -/
theorem coordinateChangeFrozenEuclideanCell_integral_sub_bound
    (k : ℕ+) (x : ℤ × ℤ) (f g : EuclideanSpace ℝ (Fin 2) → ℝ)
    (C : ℝ)
    (hf : IntegrableOn f (coordinateChangeFrozenEuclideanCell k x) volume)
    (hg : IntegrableOn g (coordinateChangeFrozenEuclideanCell k x) volume)
    (hfg : ∀ u, |f u - g u| ≤ C) :
    |(∫ u in coordinateChangeFrozenEuclideanCell k x, f u) -
      ∫ u in coordinateChangeFrozenEuclideanCell k x, g u| ≤ C * ((k : ℝ)⁻¹) ^ 2 := by
  have hdiff := hf.sub hg
  have hcellFinite : volume (coordinateChangeFrozenEuclideanCell k x) < ⊤ := by
    rw [coordinateChangeFrozenEuclideanCell_volume]
    exact ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) (ENNReal.ofReal_lt_top)
  have hnorm := norm_setIntegral_le_of_norm_le_const hcellFinite
    (f := fun u => f u - g u) (fun u hu => by
      rw [Real.norm_eq_abs]
      exact hfg u)
  have hreal : volume.real (coordinateChangeFrozenEuclideanCell k x) =
      ((k : ℝ)⁻¹) ^ 2 := by
    change (volume (coordinateChangeFrozenEuclideanCell k x)).toReal = _
    rw [coordinateChangeFrozenEuclideanCell_volume]
    simp [pow_two]
  have hsub :
      (∫ u in coordinateChangeFrozenEuclideanCell k x, f u) -
        ∫ u in coordinateChangeFrozenEuclideanCell k x, g u =
      ∫ u in coordinateChangeFrozenEuclideanCell k x, (f u - g u) := by
    exact (integral_sub hf hg).symm
  rw [← hsub, Real.norm_eq_abs] at hnorm
  simpa only [hreal] using hnorm

/-- Finite-cell uniform-norm bound for the difference of two frozen pairings. The finite set `S`
contains every cell on which either test has nonzero integral; `B` bounds the integral of their
difference on each such cell. For tests supported in a fixed compact set, `S` is the finite set
of cells meeting that set and `B = k⁻² ‖f-g‖∞` by the cell-area estimate. -/
theorem testPairing_sub_le_finiteCellBound
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (S : Finset (ℤ × ℤ)) (B : ℝ)
    (hfzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0)
    (hgzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, g u = 0)
    (hcell : ∀ x, x ∈ S →
      |(∫ u in coordinateChangeFrozenEuclideanCell k x, f u) -
        ∫ u in coordinateChangeFrozenEuclideanCell k x, g u| ≤ B) :
    |TiltedIsing.testPairing μ k f h - TiltedIsing.testPairing μ k g h| ≤
      B * ∑ x ∈ S, |(h x : ℝ) - ∫ q, (q x : ℝ) ∂μ| := by
  classical
  let c : ℤ × ℤ → ℝ := fun x => (h x : ℝ) - ∫ q, (q x : ℝ) ∂μ
  let If : ℤ × ℤ → ℝ := fun x => ∫ u in coordinateChangeFrozenEuclideanCell k x, f u
  let Ig : ℤ × ℤ → ℝ := fun x => ∫ u in coordinateChangeFrozenEuclideanCell k x, g u
  have htf : TiltedIsing.testPairing μ k f h = ∑ x ∈ S, c x * If x := by
    unfold TiltedIsing.testPairing
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have hz : (∫ u in {u : EuclideanSpace ℝ (Fin 2) |
          (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
          u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
          (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
          u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}, f u) = 0 := by
        simpa only [coordinateChangeFrozenEuclideanCell] using hfzero x hx
      rw [hz]
      simp)]
    apply Finset.sum_congr rfl
    intro x hx
    rfl
  have htg : TiltedIsing.testPairing μ k g h = ∑ x ∈ S, c x * Ig x := by
    unfold TiltedIsing.testPairing
    rw [tsum_eq_sum (s := S) (fun x hx => by
      have hz : (∫ u in {u : EuclideanSpace ℝ (Fin 2) |
          (x.1 : ℝ) / ((k : ℕ) : ℝ) ≤ u 0 ∧
          u 0 < ((x.1 : ℝ) + 1) / ((k : ℕ) : ℝ) ∧
          (x.2 : ℝ) / ((k : ℕ) : ℝ) ≤ u 1 ∧
          u 1 < ((x.2 : ℝ) + 1) / ((k : ℕ) : ℝ)}, g u) = 0 := by
        simpa only [coordinateChangeFrozenEuclideanCell] using hgzero x hx
      rw [hz]
      simp)]
    apply Finset.sum_congr rfl
    intro x hx
    rfl
  rw [htf, htg]
  have hsum :
      |(∑ x ∈ S, c x * If x) - ∑ x ∈ S, c x * Ig x| =
        |∑ x ∈ S, c x * (If x - Ig x)| := by
    congr 1
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    ring
  rw [hsum]
  calc
    |∑ x ∈ S, c x * (If x - Ig x)| ≤
        ∑ x ∈ S, |c x * (If x - Ig x)| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ S, |c x| * |If x - Ig x| := by
      congr 1
      funext x
      rw [abs_mul]
    _ ≤ ∑ x ∈ S, |c x| * B := by
      apply Finset.sum_le_sum
      intro x hx
      exact mul_le_mul_of_nonneg_left (hcell x hx) (abs_nonneg _)
    _ = B * ∑ x ∈ S, |c x| := by rw [← Finset.sum_mul]; ring
    _ = B * ∑ x ∈ S, |(h x : ℝ) - ∫ q, (q x : ℝ) ∂μ| := by simp [c]

/-- The exact frozen-cell L¹ estimate. If both tests vanish on cells outside a finite set, the
cell-area bound gives `k⁻² ‖f-g‖∞` per cell, so the pairing difference is at most
`k⁻² ‖f-g‖∞` times the finite sum of absolute centered heights. -/
theorem testPairing_sub_le_finiteCells_supNorm
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (S : Finset (ℤ × ℤ)) (C : ℝ)
    (hfzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0)
    (hgzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, g u = 0)
    (hint : ∀ x, x ∈ S →
      IntegrableOn f (coordinateChangeFrozenEuclideanCell k x) volume ∧
      IntegrableOn g (coordinateChangeFrozenEuclideanCell k x) volume)
    (hfg : ∀ u, |f u - g u| ≤ C) :
    |TiltedIsing.testPairing μ k f h - TiltedIsing.testPairing μ k g h| ≤
      C * ((k : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ S, |(h x : ℝ) - ∫ q, (q x : ℝ) ∂μ| := by
  apply testPairing_sub_le_finiteCellBound μ k f g h S
    (C * ((k : ℝ)⁻¹) ^ 2) hfzero hgzero
  intro x hx
  exact coordinateChangeFrozenEuclideanCell_integral_sub_bound k x f g C
    (hint x hx).1 (hint x hx).2 hfg

/-- Realization-wise absolute bound for a single frozen pairing. A compactly supported test has
only finitely many contributing cells; on those cells this is exactly the frozen coefficient sum
times the cell area and the test's uniform bound. -/
theorem testPairing_abs_le_finiteCells_supNorm
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (S : Finset (ℤ × ℤ)) (C : ℝ)
    (hfzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0)
    (hint : ∀ x, x ∈ S →
      IntegrableOn f (coordinateChangeFrozenEuclideanCell k x) volume)
    (hbound : ∀ u, |f u| ≤ C) :
    |TiltedIsing.testPairing μ k f h| ≤
      C * ((k : ℝ)⁻¹) ^ 2 *
        ∑ x ∈ S, |(h x : ℝ) - ∫ q, (q x : ℝ) ∂μ| := by
  have hzero : TiltedIsing.testPairing μ k (fun _ => 0) h = 0 := by
    simp [TiltedIsing.testPairing]
  have h := testPairing_sub_le_finiteCells_supNorm μ k f (fun _ => 0) h S C
    hfzero (by intro x hx; simp)
    (by intro x hx; exact ⟨hint x hx, integrableOn_zero⟩)
    (by intro u; simpa using hbound u)
  simpa [hzero] using h

/-! ### HELPER Statement — finite-cell `testPairing` bound

The Lean statement, verbatim:

```lean
theorem testPairing_sub_le_finiteCellBound
    (μ : Measure (ℤ × ℤ → ℤ)) (k : ℕ+)
    (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℤ × ℤ → ℤ)
    (S : Finset (ℤ × ℤ)) (B : ℝ)
    (hfzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, f u = 0)
    (hgzero : ∀ x, x ∉ S →
      ∫ u in coordinateChangeFrozenEuclideanCell k x, g u = 0)
    (hcell : ∀ x, x ∈ S →
      |(∫ u in coordinateChangeFrozenEuclideanCell k x, f u) -
        ∫ u in coordinateChangeFrozenEuclideanCell k x, g u| ≤ B) :
    |TiltedIsing.testPairing μ k f h - TiltedIsing.testPairing μ k g h| ≤
      B * ∑ x ∈ S, |(h x : ℝ) - ∫ q, (q x : ℝ) ∂μ|
```

The exact frozen definition supplies the coefficients. `S` records the finitely many cells
meeting the common compact support, and `hcell` is discharged by the cell-volume bound. The
finite coefficient sum is realization-dependent; no uniformity in `h` is used.
-/

end TiltedIsing.Impl.Transfer

end
