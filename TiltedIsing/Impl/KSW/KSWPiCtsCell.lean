-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiCtsLog
public import TiltedIsing.Impl.KSW.KSWSimpson

/-! # KSW Lemma 6.4, part 3: one-dimensional cell estimates

Cell lemmas for the stencil `kswSimp1 − kswCellAvg1` (`avg^h − avgint^h`): congruence on a cell,
Simpson's bound for a function `C⁴` on an open set (far cells), the exact value for `|·|` on the
two cells around the kink, and the near-pair estimate
`(Σ over r₋, r₊)(avg − avgint) f = b h (1/12 − (ρ/h)²) + O(h²)` for `f = a₀ + b|s| + O(s²)`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory
open scoped Classical Matrix ContDiff

noncomputable section

theorem ksw_stencil_congr {f g : ℝ → ℝ} {x h : ℝ} (hh : 0 ≤ h)
    (hfg : ∀ s ∈ Icc (x - h) (x + h), f s = g s) :
    kswSimp1 f x h - kswCellAvg1 f x h = kswSimp1 g x h - kswCellAvg1 g x h := by
  have hl : x - h ∈ Icc (x - h) (x + h) := ⟨le_rfl, by linarith⟩
  have hm : x ∈ Icc (x - h) (x + h) := ⟨by linarith, by linarith⟩
  have hr : x + h ∈ Icc (x - h) (x + h) := ⟨by linarith, le_rfl⟩
  have hint : ∫ s in (x - h)..(x + h), f s = ∫ s in (x - h)..(x + h), g s := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le (by linarith)] at hs
    exact hfg s hs
  unfold kswSimp1 kswCellAvg1
  rw [hint, hfg _ hl, hfg _ hm, hfg _ hr]

/-- Far cell: Simpson's bound transferred from a function `g ∈ C⁴(U)` agreeing with `f` on the cell. -/
theorem ksw_cell_core {f g : ℝ → ℝ} {U : Set ℝ} {x h M : ℝ} (hh : 0 < h) (hU : IsOpen U)
    (hg : ContDiffOn ℝ 4 g U) (hsub : Icc (x - h) (x + h) ⊆ U)
    (hM : ∀ s ∈ Icc (x - h) (x + h), |iteratedDeriv 4 g s| ≤ M)
    (hfg : ∀ s ∈ Icc (x - h) (x + h), f s = g s) :
    |kswSimp1 f x h - kswCellAvg1 f x h| ≤ M * h ^ 4 / 180 := by
  rw [ksw_stencil_congr hh.le hfg, abs_sub_comm]
  exact ksw_simpson_avg_of_contDiffOn hU hg hh hsub hM

theorem ksw_integral_abs {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) :
    ∫ s in a..b, |s| = (a ^ 2 + b ^ 2) / 2 := by
  have h1 : ∫ s in a..0, |s| = a ^ 2 / 2 := by
    have : ∫ s in a..0, |s| = ∫ s in a..0, (-s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ha] at hs
      simp only [abs_of_nonpos hs.2]
    rw [this, intervalIntegral.integral_neg, integral_id]; ring
  have h2 : ∫ s in (0 : ℝ)..b, |s| = b ^ 2 / 2 := by
    have : ∫ s in (0 : ℝ)..b, |s| = ∫ s in (0 : ℝ)..b, s := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le hb] at hs
      simp only [abs_of_nonneg hs.1]
    rw [this, integral_id]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (continuous_abs.intervalIntegrable _ _) (continuous_abs.intervalIntegrable _ _), h1, h2]
  ring

/-- Exact value of the stencil for `a₀ + b |s|` at the two points `ρ ∓ h/2` around the kink. -/
theorem ksw_abs_pair {h ρ : ℝ} (hh : 0 < h) (hρ : |ρ| ≤ h / 2) (a0 b : ℝ) :
    (kswSimp1 (fun s => a0 + b * |s|) (ρ - h / 2) h - kswCellAvg1 (fun s => a0 + b * |s|) (ρ - h / 2) h) +
    (kswSimp1 (fun s => a0 + b * |s|) (ρ + h / 2) h - kswCellAvg1 (fun s => a0 + b * |s|) (ρ + h / 2) h)
    = b * (h / 12 - ρ ^ 2 / h) := by
  have hρ' := abs_le.mp hρ
  have cell : ∀ x : ℝ, x - h ≤ 0 → 0 ≤ x + h → kswCellAvg1 (fun s => a0 + b * |s|) x h =
      a0 + b * (((x - h) ^ 2 + (x + h) ^ 2) / (4 * h)) := by
    intro x h1 h2
    unfold kswCellAvg1
    have hi : IntervalIntegrable (fun s : ℝ => b * |s|) volume (x - h) (x + h) :=
      (continuous_const.mul continuous_abs).intervalIntegrable _ _
    rw [intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const_mul, ksw_integral_abs h1 h2]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    field_simp
    ring
  have c1 := cell (ρ - h / 2) (by linarith) (by linarith)
  have c2 := cell (ρ + h / 2) (by linarith) (by linarith)
  rw [c1, c2]
  unfold kswSimp1
  have e1 : |ρ - h / 2 - h| = h - (ρ - h / 2) := by rw [abs_of_nonpos (by linarith)]; ring
  have e2 : |ρ - h / 2| = -(ρ - h / 2) := abs_of_nonpos (by linarith)
  have e3 : |ρ - h / 2 + h| = ρ - h / 2 + h := abs_of_nonneg (by linarith)
  have e4 : |ρ + h / 2 - h| = -(ρ + h / 2 - h) := abs_of_nonpos (by linarith)
  have e5 : |ρ + h / 2| = ρ + h / 2 := abs_of_nonneg (by linarith)
  have e6 : |ρ + h / 2 + h| = ρ + h / 2 + h := abs_of_nonneg (by linarith)
  simp only [e1, e2, e3, e4, e5, e6]
  field_simp
  ring

/-- Near pair: `f = a₀ + b|s| + O(s²)` on `[-2h, 2h]`. -/
theorem ksw_near_pair {f : ℝ → ℝ} {a0 b M2 h ρ : ℝ} (hh : 0 < h) (hρ : |ρ| ≤ h / 2) (hM2 : 0 ≤ M2)
    (hcont : ContinuousOn f (Icc (-(2 * h)) (2 * h)))
    (hε : ∀ s ∈ Icc (-(2 * h)) (2 * h), |f s - a0 - b * (|s|)| ≤ M2 * s ^ 2) :
    |((kswSimp1 f (ρ - h / 2) h - kswCellAvg1 f (ρ - h / 2) h) +
      (kswSimp1 f (ρ + h / 2) h - kswCellAvg1 f (ρ + h / 2) h)) -
      b * (h / 12 - ρ ^ 2 / h)| ≤ 16 * M2 * h ^ 2 := by
  have hρ' := abs_le.mp hρ
  set L : ℝ → ℝ := fun s => a0 + b * |s| with hL
  set ε : ℝ → ℝ := fun s => f s - L s with hε_def
  have hεb : ∀ s ∈ Icc (-(2 * h)) (2 * h), |ε s| ≤ M2 * (2 * h) ^ 2 := by
    intro s hs
    have h1 := hε s hs
    have h2 : s ^ 2 ≤ (2 * h) ^ 2 := by
      have : |s| ≤ 2 * h := abs_le.mpr ⟨by linarith [hs.1], hs.2⟩
      nlinarith [abs_nonneg s, sq_abs s]
    calc |ε s| = |f s - a0 - b * (|s|)| := by simp only [hε_def, hL]; ring_nf
      _ ≤ M2 * s ^ 2 := h1
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hM2
  have point : ∀ x : ℝ, x - h ≥ -(2 * h) → x + h ≤ 2 * h →
      |(kswSimp1 f x h - kswCellAvg1 f x h) - (kswSimp1 L x h - kswCellAvg1 L x h)| ≤
        8 * M2 * h ^ 2 := by
    intro x h1 h2
    have hsub : Icc (x - h) (x + h) ⊆ Icc (-(2 * h)) (2 * h) := Icc_subset_Icc h1 h2
    have hfi : IntervalIntegrable f volume (x - h) (x + h) :=
      (hcont.mono hsub).intervalIntegrable_of_Icc (by linarith)
    have hLi : IntervalIntegrable L volume (x - h) (x + h) :=
      (continuous_const.add (continuous_const.mul continuous_abs)).intervalIntegrable _ _
    have e : (kswSimp1 f x h - kswCellAvg1 f x h) - (kswSimp1 L x h - kswCellAvg1 L x h) =
        kswSimp1 ε x h - kswCellAvg1 ε x h := by
      have hint : ∫ s in (x - h)..(x + h), ε s =
          (∫ s in (x - h)..(x + h), f s) - ∫ s in (x - h)..(x + h), L s :=
        intervalIntegral.integral_sub hfi hLi
      unfold kswSimp1 kswCellAvg1
      rw [hint]
      simp only [hε_def]
      ring
    rw [e]
    have hpt : ∀ s, s ∈ Icc (x - h) (x + h) → |ε s| ≤ M2 * (2 * h) ^ 2 :=
      fun s hs => hεb s (hsub hs)
    have hl := hpt (x - h) ⟨le_rfl, by linarith⟩
    have hm := hpt x ⟨by linarith, by linarith⟩
    have hr := hpt (x + h) ⟨by linarith, le_rfl⟩
    have hS : |kswSimp1 ε x h| ≤ M2 * (2 * h) ^ 2 := by
      unfold kswSimp1
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)]
      have := abs_add_three (ε (x - h)) (4 * ε x) (ε (x + h))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
      nlinarith
    have hC : |kswCellAvg1 ε x h| ≤ M2 * (2 * h) ^ 2 := by
      unfold kswCellAvg1
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * h))]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x - h) (b := x + h)
        (C := M2 * (2 * h) ^ 2) (f := ε) (fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          simpa using hpt s ⟨hs.1.le, hs.2⟩)
      rw [Real.norm_eq_abs, show x + h - (x - h) = 2 * h by ring, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)] at this
      calc 1 / (2 * h) * |∫ s in (x - h)..(x + h), ε s|
          ≤ 1 / (2 * h) * (M2 * (2 * h) ^ 2 * (2 * h)) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = M2 * (2 * h) ^ 2 := by field_simp
    calc |kswSimp1 ε x h - kswCellAvg1 ε x h| ≤ |kswSimp1 ε x h| + |kswCellAvg1 ε x h| := abs_sub _ _
      _ ≤ 2 * (M2 * (2 * h) ^ 2) := by linarith
      _ = 8 * M2 * h ^ 2 := by ring
  have p1 := point (ρ - h / 2) (by linarith) (by linarith)
  have p2 := point (ρ + h / 2) (by linarith) (by linarith)
  have hm := ksw_abs_pair hh hρ a0 b
  have e : ((kswSimp1 f (ρ - h / 2) h - kswCellAvg1 f (ρ - h / 2) h) +
      (kswSimp1 f (ρ + h / 2) h - kswCellAvg1 f (ρ + h / 2) h)) - b * (h / 12 - ρ ^ 2 / h) =
      ((kswSimp1 f (ρ - h / 2) h - kswCellAvg1 f (ρ - h / 2) h) -
        (kswSimp1 L (ρ - h / 2) h - kswCellAvg1 L (ρ - h / 2) h)) +
      ((kswSimp1 f (ρ + h / 2) h - kswCellAvg1 f (ρ + h / 2) h) -
        (kswSimp1 L (ρ + h / 2) h - kswCellAvg1 L (ρ + h / 2) h)) := by
    rw [← hm]; simp only [hL]; ring
  rw [e]
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ 8 * M2 * h ^ 2 + 8 * M2 * h ^ 2 := add_le_add p1 p2
    _ = 16 * M2 * h ^ 2 := by ring

end

end TiltedIsing.KSWDraft

