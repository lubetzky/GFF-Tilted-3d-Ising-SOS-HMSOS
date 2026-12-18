-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiStripSum
public import TiltedIsing.Impl.KSW.KSWPiThetaStatement

/-! # KSW Lemma 6.5, part 1: the strip decomposition `Π_V = Π_cts Π_θ`

Eq. (V) of KSW.  Per column `r`: `∑_{s∈S} (Simp₂ − avg²) log P̃ = Simp₁ (∑_s log P̃ − n intprect) +
n (Simp₁ − avg¹) intprect`, from `ksw_strip_simp`, `ksw_strip_avg` and `ksw_strip_int`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory Metric
open scoped Classical Matrix

noncomputable section

/-- Fubini on a rectangle: the inner integral is interval integrable in the outer variable. -/
theorem ksw_inner_intervalIntegrable_rect {g : ℝ → ℝ → ℝ} {α β c d : ℝ} (hαβ : α ≤ β) (hcd : c ≤ d)
    (hg : IntegrableOn (fun z : ℝ × ℝ => g z.1 z.2) (Icc α β ×ˢ Icc c d)) :
    IntervalIntegrable (fun x => ∫ v in c..d, g x v) volume α β := by
  have hint' : Integrable (fun z : ℝ × ℝ => g z.1 z.2)
      ((volume.restrict (Icc α β)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hg
  have h1 := hint'.integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hαβ]
  have h2 : IntegrableOn (fun x => ∫ y in Icc c d, g x y) (Icc α β) volume := h1
  refine (h2.mono_set Ioc_subset_Icc_self).congr_fun (fun x _ => ?_) measurableSet_Ioc
  simp only
  rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

/-- Column-wise identity: for `|x| ≤ r₁` the periodic Riemann sums over the strip give `n · intprect`. -/
theorem ksw_strip_col {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {n : ℕ}
    (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {x : ℝ} (hx : |x| ≤ kswR1 c B) :
    ∑ s ∈ S, kswCellAvg1 (kswPrect A x) s (1 / (n : ℝ)) = n * kswIntPrect A x := by
  rw [ksw_strip_avg hn hS (ksw_prect_periodic A x) (ksw_prect_col_integrable hc hA x),
    ksw_strip_int hc hA (ksw_beta_ne hc hA hx)]

/-- Per-column decomposition. -/
theorem ksw_decomp_col {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {n : ℕ}
    (hn : 0 < n) {ψ : ℝ} {S : Finset ℝ}
    (hS : ∀ s, s ∈ S ↔ (∃ j : ℤ, s = 1 / (n : ℝ) * ((j : ℝ) + ψ)) ∧ -(1 / 2) ≤ s ∧ s < 1 / 2)
    {r : ℝ} (hr : |r| + 1 / (n : ℝ) ≤ kswR1 c B) :
    ∑ s ∈ S, (kswSimp2 (kswPrect A) r s (1 / (n : ℝ)) - kswCellAvg2 (kswPrect A) r s (1 / (n : ℝ))) =
      kswSimp1 (fun r' => (∑ s ∈ S, kswPrect A r' s) - (n : ℝ) * kswIntPrect A r') r (1 / (n : ℝ)) +
      n * (kswSimp1 (kswIntPrect A) r (1 / (n : ℝ)) - kswCellAvg1 (kswIntPrect A) r (1 / (n : ℝ))) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set h : ℝ := 1 / (n : ℝ) with hh
  have hh0 : 0 < h := by positivity
  have hB0 : 0 ≤ B := by
    by_contra hneg
    have := (abs_nonneg (A 0 0)).trans (hA.2.1 0 0)
    linarith [not_le.1 hneg]
  have hr1le := ksw_R1_le hc hA
  have hr1pos := ksw_kswR1_pos hc hB0
  have hhr : h ≤ 1 / 4 := by linarith [abs_nonneg r]
  have hcell : ∀ x ∈ uIcc (r - h) (r + h), |x| ≤ kswR1 c B := by
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    rw [abs_le]; constructor <;> linarith [abs_le.1 (le_refl |r|), neg_abs_le r, le_abs_self r, hx.1, hx.2]
  rw [Finset.sum_sub_distrib]
  -- Simpson part
  have hSimp : ∑ s ∈ S, kswSimp2 (kswPrect A) r s h =
      kswSimp1 (fun x => ∑ s ∈ S, kswPrect A x s) r h := by
    have hS1 : ∀ x, ∑ s ∈ S, kswSimp1 (kswPrect A x) s h = ∑ s ∈ S, kswPrect A x s :=
      fun x => ksw_strip_simp hn hS (ksw_prect_periodic A x)
    have e : ∀ s, kswSimp2 (kswPrect A) r s h =
        (kswSimp1 (kswPrect A (r - h)) s h + 4 * kswSimp1 (kswPrect A r) s h +
          kswSimp1 (kswPrect A (r + h)) s h) / 6 := fun s => rfl
    simp only [e, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, hS1]
    rfl
  -- cell mean part
  have hAvg : ∑ s ∈ S, kswCellAvg2 (kswPrect A) r s h =
      kswCellAvg1 (fun x => (n : ℝ) * kswIntPrect A x) r h := by
    have e : ∀ s, kswCellAvg2 (kswPrect A) r s h =
        1 / (2 * h) * ∫ x in r - h..r + h, kswCellAvg1 (kswPrect A x) s h := fun s => rfl
    rw [Finset.sum_congr rfl (fun s _ => e s), ← Finset.mul_sum]
    show _ = 1 / (2 * h) * ∫ x in r - h..r + h, (n : ℝ) * kswIntPrect A x
    congr 1
    have hint : ∀ s ∈ S, IntervalIntegrable (fun x => kswCellAvg1 (kswPrect A x) s h) volume
        (r - h) (r + h) := by
      intro s hs
      obtain ⟨⟨j, hj⟩, hs1, hs2⟩ := (hS s).1 hs
      have hrect : Icc (r - h) (r + h) ×ˢ Icc (s - h) (s + h) ⊆
          closedBall (0 : ℝ × ℝ) (3 / 4) := by
        intro p hp
        rw [mem_closedBall, dist_zero_right, Prod.norm_def]
        refine max_le ?_ ?_
        · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.1.1, hp.1.2, neg_abs_le r, le_abs_self r]
        · rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hp.2.1, hp.2.2]
      have h2 := ksw_inner_intervalIntegrable_rect (g := fun x s' => kswPrect A x s')
        (α := r - h) (β := r + h) (c := s - h) (d := s + h) (by linarith) (by linarith)
        ((ksw_prect_integrableOn hc hA).mono_set hrect)
      exact h2.const_mul _
    rw [← intervalIntegral.integral_finsetSum (fun s hs => hint s hs)]
    refine intervalIntegral.integral_congr (fun x hx => ?_)
    exact ksw_strip_col hc hA hn hS (hcell x hx)
  rw [hSimp, hAvg]
  unfold kswSimp1 kswCellAvg1
  simp only [intervalIntegral.integral_const_mul]
  ring

/-- **Strip decomposition** `Π_V = Π_cts · Π_θ` (KSW Eq. (V)). -/
theorem ksw_pi_v_decomp : KSWPiVDecompStatement := by
  intro c B hc
  rcases (kswPDSet c B).eq_empty_or_nonempty with hemp | ⟨A₀, hA₀⟩
  · exact ⟨0, fun A hA => absurd hA (by simp [hemp])⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA₀.2.1 0 0)
  have hr1pos := ksw_kswR1_pos hc hB0
  obtain ⟨N, hN⟩ := ksw_eventually_small (ε := kswR1 c B / 2) (by positivity)
  refine ⟨N, fun A hA n hn φ ψ R S hRS => ?_⟩
  obtain ⟨hn1, hμr, hhr⟩ := hN n hn
  have hn0 : 0 < n := hn1
  unfold kswPiV kswPiCts kswPiTheta
  rw [Finset.sum_product, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r hr => ?_)
  have hrμ := ((hRS.1 r).1 hr).2
  rw [ksw_decomp_col hc hA hn0 hRS.2 (r := r) (by linarith)]
  ring

end

end TiltedIsing.KSWDraft

