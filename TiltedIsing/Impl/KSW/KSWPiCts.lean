-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWPiCtsCell

/-! # KSW Lemma 6.4: `Π_cts`

`log Π_cts = n ∑_{r ∈ 𝐋¹_μ} (avg^h − avgint^h) f(r)` with `f = intprect = log(G+δ)(2π·)`
(KSW (59)–(62), Lemma 6.4). With `−ζ = e^{2πiφ_min}`, `2πφ_min ∈ (−π,π]`, and
`log q = −π τ_y`, `τ_y = √det A / A₁₁`:
`log Π_cts = (−1/6 + 2 φ_min²) log q + O(1/n)`, uniformly over `A ∈ kswPDSet c B`.
(The typo `r₋` for `r₊` in the last display of the paper's proof is corrected: both near points
`r₋ ≤ 0 < r₊` contribute.) -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix Set MeasureTheory
open scoped Classical Matrix ContDiff

noncomputable section

/-- `intprect(r) = ∫_𝕋 log|P̃(e^{2πir}, e^{2πis})| ds = log(G+δ)(2πr)` (Eq. (66); see
`ksw_column_66_interval`, `ksw_column_66_value`). -/
def kswIntPrect (A : Hessian) (r : ℝ) : ℝ :=
  Real.log (kswG A (2 * Real.pi * r) + kswDelta A (2 * Real.pi * r))

/-- `log Π_cts = n ∑_{r∈R} (avg^h − avgint^h) intprect (r)`, `h = 1/n`. -/
def kswPiCts (n : ℕ) (A : Hessian) (R : Finset ℝ) : ℝ :=
  (n : ℝ) * ∑ r ∈ R, (kswSimp1 (kswIntPrect A) r (1 / (n : ℝ)) -
    kswCellAvg1 (kswIntPrect A) r (1 / (n : ℝ)))

/-- `log q = −π τ_y` with `τ_y = √det A / A₁₁` (`q = e^{−π τ_y}`). -/
def kswLogQ (A : Hessian) : ℝ := -(Real.pi * (Real.sqrt A.det / A 1 1))

theorem ksw_R1_le {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) :
    kswR1 c B ≤ 1 / 40 := by
  have hcB : c ≤ B := (ksw_pd_diag hA).1.trans ((le_abs_self _).trans (hA.2.1 0 0))
  unfold kswR1
  rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
  nlinarith

theorem ksw_intPrect_eq {c B : ℝ} (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {r : ℝ}
    (hr : |r| ≤ 1) : kswIntPrect A r = Real.log (kswAp A |r|) := by
  unfold kswIntPrect
  rw [ksw_G_add_delta hA.1 (ksw_det_pos hc hA).le hr]

section Far

variable {c B : ℝ}

theorem ksw_far_right (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {M4 : ℝ}
    (hM4 : ∀ y, |y| ≤ kswR1 c B → |iteratedDeriv 4 (fun x => Real.log (kswAp A x)) y| ≤ M4)
    {x h : ℝ} (hh : 0 < h) (hx0 : 0 ≤ x - h) (hx1 : x + h ≤ kswR1 c B) :
    |kswSimp1 (kswIntPrect A) x h - kswCellAvg1 (kswIntPrect A) x h| ≤ M4 * h ^ 4 / 180 := by
  have ha := ksw_contDiff_Ap (ksw_det_pos hc hA)
  have hU : IsOpen {y | 0 < kswAp A y} := isOpen_lt continuous_const ha.continuous
  have hR1 := ksw_R1_le hc hA
  have hin : ∀ s ∈ Icc (x - h) (x + h), 0 ≤ s ∧ s ≤ kswR1 c B := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ksw_cell_core (g := fun y => Real.log (kswAp A y)) hh hU ?_ ?_ ?_ ?_
  · exact ((ha.contDiffOn (s := {y | 0 < kswAp A y})).log (fun y hy => (ne_of_gt hy))).of_le
      (by first | exact_mod_cast (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤) | simp | norm_num | exact WithTop.coe_le_coe.2 le_top)
  · intro s hs
    have := hin s hs
    exact ksw_Ap_pos hc hA (by rw [abs_of_nonneg this.1]; exact this.2)
  · intro s hs
    have := hin s hs
    exact hM4 s (by rw [abs_of_nonneg this.1]; exact this.2)
  · intro s hs
    have := hin s hs
    rw [ksw_intPrect_eq hc hA (by rw [abs_of_nonneg this.1]; linarith), abs_of_nonneg this.1]

theorem ksw_far_left (hc : 0 < c) {A : Hessian} (hA : A ∈ kswPDSet c B) {M4 : ℝ}
    (hM4 : ∀ y, |y| ≤ kswR1 c B → |iteratedDeriv 4 (fun x => Real.log (kswAp A x)) y| ≤ M4)
    {x h : ℝ} (hh : 0 < h) (hx0 : x + h ≤ 0) (hx1 : -kswR1 c B ≤ x - h) :
    |kswSimp1 (kswIntPrect A) x h - kswCellAvg1 (kswIntPrect A) x h| ≤ M4 * h ^ 4 / 180 := by
  have ha := ksw_contDiff_Ap (ksw_det_pos hc hA)
  have hna : ContDiff ℝ ∞ (fun y => kswAp A (-y)) := ha.comp contDiff_neg
  have hU : IsOpen {y | 0 < kswAp A (-y)} := isOpen_lt continuous_const hna.continuous
  have hR1 := ksw_R1_le hc hA
  have hin : ∀ s ∈ Icc (x - h) (x + h), -kswR1 c B ≤ s ∧ s ≤ 0 := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ksw_cell_core (g := fun y => Real.log (kswAp A (-y))) hh hU ?_ ?_ ?_ ?_
  · exact ((hna.contDiffOn (s := {y | 0 < kswAp A (-y)})).log (fun y hy => (ne_of_gt hy))).of_le
      (by first | exact_mod_cast (le_top : ((4 : ℕ) : ℕ∞) ≤ ⊤) | simp | norm_num | exact WithTop.coe_le_coe.2 le_top)
  · intro s hs
    have := hin s hs
    exact ksw_Ap_pos hc hA (by rw [abs_neg, abs_of_nonpos this.2]; linarith [this.1])
  · intro s hs
    have := hin s hs
    have e := iteratedDeriv_comp_neg 4 (fun x => Real.log (kswAp A x)) s
    rw [e]
    have := hM4 (-s) (by rw [abs_neg, abs_of_nonpos this.2]; linarith [this.1])
    simpa using this
  · intro s hs
    have := hin s hs
    rw [ksw_intPrect_eq hc hA (by rw [abs_of_nonpos this.2]; linarith [this.1]),
      abs_of_nonpos this.2]

end Far

theorem ksw_card_grid {n : ℕ} (hn : 0 < n) {φ μ : ℝ} (hμ0 : 0 ≤ μ) {R : Finset ℝ}
    (hR : ∀ r, r ∈ R ↔ (∃ i : ℤ, r = 1 / (n : ℝ) * ((i : ℝ) + φ)) ∧ |r| ≤ μ) :
    (R.card : ℝ) ≤ 2 * n * μ + 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set ι : ℝ → ℤ := fun r => ⌊r * n - φ⌋ with hι
  have key : ∀ r ∈ R, ∃ i : ℤ, ι r = i ∧ r = 1 / (n : ℝ) * ((i : ℝ) + φ) := by
    intro r hr
    obtain ⟨⟨i, hi⟩, -⟩ := (hR r).1 hr
    refine ⟨i, ?_, hi⟩
    have : r * n - φ = i := by rw [hi]; field_simp; ring
    simp only [hι, this, Int.floor_intCast]
  have hbd : ∀ r ∈ R, -(n * μ) - φ ≤ (ι r : ℝ) ∧ (ι r : ℝ) ≤ n * μ - φ := by
    intro r hr
    obtain ⟨i, hi1, hi2⟩ := key r hr
    have hμ := (abs_le.mp ((hR r).1 hr).2)
    rw [hi1]
    rw [hi2] at hμ
    have e : 1 / (n : ℝ) * ((i : ℝ) + φ) * n = (i : ℝ) + φ := by field_simp
    constructor
    · nlinarith [hμ.1, mul_le_mul_of_nonneg_right hμ.1 hn0.le]
    · nlinarith [hμ.2, mul_le_mul_of_nonneg_right hμ.2 hn0.le]
  have hcard : R.card ≤ (Finset.Icc ⌈-(n * μ) - φ⌉ ⌊n * μ - φ⌋).card := by
    refine Finset.card_le_card_of_injOn ι (fun r hr => ?_) (fun r1 hr1 r2 hr2 h12 => ?_)
    · rw [Finset.mem_coe, Finset.mem_Icc]
      exact ⟨Int.ceil_le.2 (hbd r hr).1, Int.le_floor.2 (hbd r hr).2⟩
    · obtain ⟨i1, e1, f1⟩ := key r1 hr1
      obtain ⟨i2, e2, f2⟩ := key r2 hr2
      rw [f1, f2]
      have : i1 = i2 := by rw [← e1, ← e2]; exact h12
      rw [this]
  rw [Int.card_Icc] at hcard
  have hc' : (R.card : ℝ) ≤ ((⌊n * μ - φ⌋ + 1 - ⌈-(n * μ) - φ⌉).toNat : ℝ) := by exact_mod_cast hcard
  have hfl := Int.floor_le (n * μ - φ)
  have hce := Int.le_ceil (-(n * μ) - φ)
  by_cases hz : 0 ≤ ⌊n * μ - φ⌋ + 1 - ⌈-(n * μ) - φ⌉
  · have : (((⌊n * μ - φ⌋ + 1 - ⌈-(n * μ) - φ⌉).toNat : ℕ) : ℝ) =
        ((⌊n * μ - φ⌋ + 1 - ⌈-(n * μ) - φ⌉ : ℤ) : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hz]
    rw [this] at hc'
    push_cast at hc'
    linarith
  · rw [Int.toNat_of_nonpos (not_le.1 hz).le] at hc'
    have hRc : (R.card : ℝ) ≤ 0 := by simpa using hc'
    have : (0 : ℝ) ≤ 2 * n * μ + 1 := by positivity
    linarith

theorem ksw_eventually_small {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n ∧ (n : ℝ) ^ (-(4 / 5 : ℝ)) ≤ ε ∧ 1 / (n : ℝ) ≤ ε := by
  have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(4 / 5 : ℝ))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 4 / 5)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 h1 ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.1 (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)) ε hε
  refine ⟨max (max N1 N2) 1, fun n hn => ⟨le_trans (le_max_right _ _) hn, ?_, ?_⟩⟩
  · have := hN1 n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le
  · have := hN2 n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans this.le

/-- **KSW Lemma 6.4** (`Π_cts`), uniform over `A ∈ kswPDSet c B` and over `n ≥ N₀`:
`log Π_cts = (−1/6 + 2φ_min²) log q + O(1/n)`.  Here `R` is the set of points of the grid
`h(φ+ℤ)`, `h = 1/n`, in `[−μ,μ]`, `μ = n^{-4/5}`, and `−ζ = e^{2πiφ_min}` is encoded by
`φ_min ∈ (−1/2, 1/2]`, `φ_min ≡ φ + 1/2 (mod 1)`. -/
theorem ksw_pi_cts {c : ℝ} (B : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ N₀ : ℕ, ∀ A ∈ kswPDSet c B, ∀ n : ℕ, N₀ ≤ n → ∀ φ φm : ℝ,
      -(1 / 2) < φm → φm ≤ 1 / 2 → (∃ k : ℤ, φm = φ + 1 / 2 + k) →
      ∀ R : Finset ℝ, (∀ r, r ∈ R ↔ (∃ i : ℤ, r = 1 / (n : ℝ) * ((i : ℝ) + φ)) ∧
          |r| ≤ (n : ℝ) ^ (-(4 / 5 : ℝ))) →
      |kswPiCts n A R - (-(1 / 6) + 2 * φm ^ 2) * kswLogQ A| ≤ K / n := by
  obtain ⟨M4, hM40, hM4⟩ := ksw_F_fourth B hc
  obtain ⟨M2, hM20, hM2⟩ := ksw_F_taylor B hc
  rcases (kswPDSet c B).eq_empty_or_nonempty with hemp | ⟨A₀, hA₀⟩
  · exact ⟨0, le_rfl, 0, fun A hA => absurd hA (by simp [hemp])⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hA₀.2.1 0 0)
  have hr1pos := ksw_kswR1_pos hc hB0
  obtain ⟨N, hN⟩ := ksw_eventually_small (ε := kswR1 c B / 2) (by positivity)
  refine ⟨16 * M2 + M4, by positivity, N, ?_⟩
  intro A hA n hn φ φm hφ1 hφ2 hφk R hR
  obtain ⟨k, hk⟩ := hφk
  obtain ⟨hn1, hμr, hhr⟩ := hN n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  set r₁ := kswR1 c B with hr₁
  have hr1le := ksw_R1_le hc hA
  set h : ℝ := 1 / (n : ℝ) with hh_def
  set μ : ℝ := (n : ℝ) ^ (-(4 / 5 : ℝ)) with hμ_def
  have hh : 0 < h := by positivity
  have hnh : (n : ℝ) * h = 1 := by rw [hh_def]; field_simp
  have hμ0 : 0 ≤ μ := Real.rpow_nonneg hn0.le _
  have hhμ : h ≤ μ := by
    have := Real.rpow_le_rpow_of_exponent_le hn1' (show (-1 : ℝ) ≤ -(4 / 5) by norm_num)
    rwa [Real.rpow_neg_one, ← one_div] at this
  set ρ : ℝ := h * φm with hρ_def
  have hρ : |ρ| ≤ h / 2 := by
    rw [hρ_def, abs_mul, abs_of_pos hh]
    have : |φm| ≤ 1 / 2 := abs_le.2 ⟨by linarith, hφ2⟩
    nlinarith
  have hrm : ρ - h / 2 = 1 / (n : ℝ) * (((k : ℤ) : ℝ) + φ) := by
    rw [hρ_def, hk]; rw [← hh_def]; ring
  have hrp : ρ + h / 2 = 1 / (n : ℝ) * (((k + 1 : ℤ) : ℝ) + φ) := by
    rw [hρ_def, hk]; rw [← hh_def]; push_cast; ring
  have hrm_mem : ρ - h / 2 ∈ R := (hR _).2 ⟨⟨k, hrm⟩, by
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 hρ]⟩
  have hrp_mem : ρ + h / 2 ∈ R := (hR _).2 ⟨⟨k + 1, hrp⟩, by
    rw [abs_le]; constructor <;> nlinarith [abs_le.1 hρ]⟩
  have hne : ρ + h / 2 ≠ ρ - h / 2 := by intro e; linarith
  set f := kswIntPrect A with hf
  set t : ℝ → ℝ := fun r => kswSimp1 f r h - kswCellAvg1 f r h with ht
  -- sum splitting
  have hsum : ∑ r ∈ R, t r = (t (ρ - h / 2) + t (ρ + h / 2)) +
      ∑ r ∈ (R.erase (ρ - h / 2)).erase (ρ + h / 2), t r := by
    rw [← Finset.add_sum_erase R t hrm_mem,
      ← Finset.add_sum_erase (R.erase (ρ - h / 2)) t (Finset.mem_erase.2 ⟨hne, hrp_mem⟩)]
    ring
  -- far cells
  have hfar_each : ∀ r ∈ (R.erase (ρ - h / 2)).erase (ρ + h / 2), |t r| ≤ M4 * h ^ 4 / 180 := by
    intro r hr
    obtain ⟨hr1, hr2, hr3⟩ := (by simpa [Finset.mem_erase, and_assoc] using hr :
      r ≠ ρ + h / 2 ∧ r ≠ ρ - h / 2 ∧ r ∈ R)
    obtain ⟨⟨i, hi⟩, hrμ⟩ := (hR r).1 hr3
    have hrμ' := abs_le.1 hrμ
    have hM4' : ∀ y, |y| ≤ r₁ → |iteratedDeriv 4 (fun x => Real.log (kswAp A x)) y| ≤ M4 :=
      hM4 A hA
    have hρ2 := abs_le.1 hρ
    have hrm' : ρ - h / 2 = h * ((k : ℝ) + φ) := hrm
    have hrp' : ρ + h / 2 = h * ((k : ℝ) + 1 + φ) := by rw [hrp]; push_cast; ring
    rcases lt_trichotomy i k with hik | hik | hik
    · -- left of the pair
      have hi' : (i : ℝ) ≤ k - 1 := by exact_mod_cast Int.le_sub_one_of_lt hik
      have h1 : h * ((i : ℝ) + φ) ≤ h * ((k : ℝ) - 1 + φ) :=
        mul_le_mul_of_nonneg_left (by linarith) hh.le
      have h2 : h * ((k : ℝ) - 1 + φ) = h * ((k : ℝ) + φ) - h := by ring
      have hrle : r ≤ ρ - h / 2 - h := by rw [hi, hrm']; linarith
      refine ksw_far_left hc hA hM4' hh ?_ ?_
      · linarith
      · linarith
    · exact absurd (by rw [hi, hik, hrm]) hr2
    · by_cases hik2 : i = k + 1
      · exact absurd (by rw [hi, hik2, hrp]) hr1
      · have hi' : (k : ℝ) + 2 ≤ i := by exact_mod_cast (by omega : k + 2 ≤ i)
        have h1 : h * ((k : ℝ) + 2 + φ) ≤ h * ((i : ℝ) + φ) :=
          mul_le_mul_of_nonneg_left (by linarith) hh.le
        have h2 : h * ((k : ℝ) + 1 + φ) + h = h * ((k : ℝ) + 2 + φ) := by ring
        have hrge : ρ + h / 2 + h ≤ r := by rw [hi, hrp']; linarith
        refine ksw_far_right hc hA hM4' hh ?_ ?_
        · linarith
        · linarith
  have hcard := ksw_card_grid hn1 hμ0 hR
  have hfar_sum : |∑ r ∈ (R.erase (ρ - h / 2)).erase (ρ + h / 2), t r| ≤
      (2 * n * μ + 1) * (M4 * h ^ 4 / 180) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hfar_each).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    refine le_trans ?_ hcard
    exact_mod_cast (Finset.card_le_card (Finset.erase_subset _ _)).trans (Finset.card_erase_le)
  -- near pair
  have hr1_1 : r₁ ≤ 1 := hr1le.trans (by norm_num)
  have h2h : 2 * h ≤ r₁ := by linarith
  have hfs : ∀ s, |s| ≤ r₁ → f s = Real.log (kswAp A |s|) := fun s hs =>
    ksw_intPrect_eq hc hA (hs.trans hr1_1)
  have hs2 : ∀ s ∈ Icc (-(2 * h)) (2 * h), |s| ≤ r₁ := fun s hs =>
    (abs_le.2 ⟨by linarith [hs.1], hs.2⟩ : |s| ≤ 2 * h).trans h2h
  have hcont : ContinuousOn f (Icc (-(2 * h)) (2 * h)) := by
    have ha := ksw_contDiff_Ap (ksw_det_pos hc hA)
    refine ContinuousOn.congr (f := fun s => Real.log (kswAp A |s|)) ?_ (fun s hs => hfs s (hs2 s hs))
    exact ContinuousOn.log ((ha.continuous.comp continuous_abs).continuousOn)
      (fun s hs => (ksw_Ap_pos hc hA (by rw [abs_abs]; exact hs2 s hs)).ne')
  have hε : ∀ s ∈ Icc (-(2 * h)) (2 * h),
      |f s - Real.log (A 1 1) - (2 * Real.pi * Real.sqrt A.det / A 1 1) * (|s|)| ≤ M2 * s ^ 2 := by
    intro s hs
    have hs' : |s| ≤ r₁ := hs2 s hs
    rw [hfs s hs']
    have := hM2 A hA |s| ⟨abs_nonneg s, hs'⟩
    rwa [sq_abs] at this
  have hnear := ksw_near_pair (f := f) (a0 := Real.log (A 1 1))
    (b := 2 * Real.pi * Real.sqrt A.det / A 1 1) (M2 := M2) hh hρ hM20 hcont hε
  -- assemble
  have hmain : (n : ℝ) * ((2 * Real.pi * Real.sqrt A.det / A 1 1) * (h / 12 - ρ ^ 2 / h)) =
      (-(1 / 6) + 2 * φm ^ 2) * kswLogQ A := by
    have e1 : ρ ^ 2 / h = h * φm ^ 2 := by rw [hρ_def]; field_simp
    rw [e1]
    have e2 : (n : ℝ) * ((2 * Real.pi * Real.sqrt A.det / A 1 1) * (h / 12 - h * φm ^ 2)) =
        (2 * Real.pi * Real.sqrt A.det / A 1 1) * ((n : ℝ) * h) * (1 / 12 - φm ^ 2) := by ring
    rw [e2, hnh]
    unfold kswLogQ
    ring
  have hμ1 : μ ≤ 1 := by linarith
  have hh1 : h ≤ 1 := by linarith
  have hcard3 : (2 * n * μ + 1) ≤ 3 * (n : ℝ) := by
    have : (n : ℝ) * μ ≤ n := mul_le_of_le_one_right hn0.le hμ1
    linarith
  have hT : kswPiCts n A R = (n : ℝ) * ∑ r ∈ R, t r := rfl
  rw [hT, hsum]
  set near := t (ρ - h / 2) + t (ρ + h / 2) with hnear_def
  set far := ∑ r ∈ (R.erase (ρ - h / 2)).erase (ρ + h / 2), t r with hfar_def
  set main := (2 * Real.pi * Real.sqrt A.det / A 1 1) * (h / 12 - ρ ^ 2 / h) with hmain_def
  have e : (n : ℝ) * (near + far) - (-(1 / 6) + 2 * φm ^ 2) * kswLogQ A =
      (n : ℝ) * (near - main) + (n : ℝ) * far := by rw [← hmain]; ring
  rw [e]
  have hb1 : |(n : ℝ) * (near - main)| ≤ 16 * M2 * h := by
    rw [abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |near - main| ≤ (n : ℝ) * (16 * M2 * h ^ 2) :=
          mul_le_mul_of_nonneg_left hnear hn0.le
      _ = 16 * M2 * h * ((n : ℝ) * h) := by ring
      _ = 16 * M2 * h := by rw [hnh]; ring
  have hb2 : |(n : ℝ) * far| ≤ M4 * h := by
    rw [abs_mul, abs_of_pos hn0]
    calc (n : ℝ) * |far| ≤ (n : ℝ) * ((2 * n * μ + 1) * (M4 * h ^ 4 / 180)) :=
          mul_le_mul_of_nonneg_left hfar_sum hn0.le
      _ ≤ (n : ℝ) * (3 * (n : ℝ) * (M4 * h ^ 4 / 180)) := by
          gcongr
      _ = M4 * h ^ 2 / 60 * ((n : ℝ) * h) ^ 2 := by ring
      _ = M4 * h ^ 2 / 60 := by rw [hnh]; ring
      _ ≤ M4 * h := by
          have h3 : h ^ 2 ≤ h := pow_le_of_le_one hh.le hh1 (by norm_num)
          have h4 : M4 * h ^ 2 ≤ M4 * h := mul_le_mul_of_nonneg_left h3 hM40
          have h5 : 0 ≤ M4 * h ^ 2 := mul_nonneg hM40 (sq_nonneg h)
          linarith
  calc _ ≤ |(n : ℝ) * (near - main)| + |(n : ℝ) * far| := abs_add_le _ _
    _ ≤ 16 * M2 * h + M4 * h := add_le_add hb1 hb2
    _ = (16 * M2 + M4) / n := by rw [hh_def]; ring

end

end TiltedIsing.KSWDraft

