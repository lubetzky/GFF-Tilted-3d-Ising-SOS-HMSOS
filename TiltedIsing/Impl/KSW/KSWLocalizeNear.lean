-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeNearCore
public import TiltedIsing.Impl.KSW.KSWLocalizeNearModel

/-! # KSW Lemma 6.3, S3 and S4 (corrected statements)

Both are stated on `t = max |r| |s| ≤ 3/4` (which contains the points `max ≤ 1/2 + h` visited by the
Simpson cells of the near-node squares once `h = 1/n ≤ 1/4`; `P̃` vanishes at the periodic zeros
`ℤ²`, so a bound on all of `max ≤ 1` is false) and share the scale quantifier
`∃ c₁ > 0, ∀ c₀ ∈ (0, c₁], ∃ K D, ⋯` with `n = ⌊c₀ √det E⌋`. -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix ContDiff

noncomputable section

variable {P : TorusPoint → ℝ} {m : ℕ} {zeros : Fin (m + 1) → TorusPoint}
  {H : Fin (m + 1) → Hessian}

theorem ksw_quadratic_smul_left (c : ℝ) (A : Hessian) (x : I2 → ℝ) :
    quadratic (c • A) x = c * quadratic A x := by
  simp only [ksw_quadratic_apply, Matrix.smul_apply, smul_eq_mul]; ring

theorem ksw_quadratic_smul_right (c : ℝ) (A : Hessian) (x : I2 → ℝ) :
    quadratic A (c • x) = c ^ 2 * quadratic A x := by
  simp only [ksw_quadratic_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The model Hessian reproduces the quadratic form of `H` in the scaled coordinates. -/
theorem ksw_quadratic_kswF (E : PeriodMatrix) (n : ℕ) (H : Hessian) (v : ℝ × ℝ) :
    quadratic H (kswF E n v) = quadratic (((n : ℝ) ^ 2) • transformed E H) ![v.1, v.2] := by
  rw [ksw_quadratic_smul_left, ksw_quadratic_transformed, kswF, ksw_quadratic_smul_right]

/-- Uniform membership of the model Hessians in a `kswPDSet`. -/
theorem ksw_A_mem (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ cH BH : ℝ, 0 < cH ∧ 0 < BH ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 → ∀ E : PeriodMatrix,
      wellShaped C E → 4 / c₀ ^ 2 ≤ (E.det : ℝ) → ∀ j,
        (((kswScale c₀ E : ℕ) : ℝ) ^ 2) • transformed E (H j) ∈ kswPDSet (c₀ ^ 2 * cH / 4) BH := by
  have hj := fun j => kswWellShaped_uniform (ksw_positiveNode_posDef (hS.2.2.2 j)) C
  choose c B mm RR hc hB hm hmem using hj
  have : Nonempty (Fin (m + 1)) := ⟨0⟩
  refine ⟨Finset.univ.inf' Finset.univ_nonempty c, Finset.univ.sup' Finset.univ_nonempty B,
    (Finset.lt_inf'_iff _).2 fun j _ => hc j,
    lt_of_lt_of_le (hB 0) (Finset.le_sup' B (Finset.mem_univ 0)), fun c₀ hc₀ hc₀1 E hw hdet j => ?_⟩
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet
  have hd : (0 : ℝ) < E.det := by exact_mod_cast hw.1
  set n := kswScale c₀ E with hn
  have hsd : Real.sqrt (E.det : ℝ) ^ 2 = E.det := Real.sq_sqrt hd.le
  have hnp : (1 : ℝ) ≤ n := by linarith
  set ρ : ℝ := (n : ℝ) ^ 2 / E.det with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρlo : c₀ ^ 2 / 4 ≤ ρ := by
    rw [hρ, le_div_iff₀ hd]
    have : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 ≤ (n : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn2 2
    have e : (c₀ * Real.sqrt (E.det : ℝ) / 2) ^ 2 = c₀ ^ 2 / 4 * E.det := by
      rw [div_pow, mul_pow, hsd]; ring
    linarith
  have hρhi : ρ ≤ 1 := by
    rw [hρ, div_le_one hd]
    have : (n : ℝ) ^ 2 ≤ (c₀ * Real.sqrt (E.det : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hn1 2
    have e : (c₀ * Real.sqrt (E.det : ℝ)) ^ 2 = c₀ ^ 2 * E.det := by
      rw [mul_pow, hsd]
    have hc2 : c₀ ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc2 hd.le]
  have hT := (hmem j E hw).1
  have e : ((n : ℝ) ^ 2) • transformed E (H j) = ρ • ((E.det : ℝ) • transformed E (H j)) := by
    rw [smul_smul, hρ, div_mul_cancel₀ _ hd.ne']
  rw [e]
  have := ksw_kswPDSet_smul hρ0 hT
  refine kswPDSet_mono ?_ ?_ this
  · have hcj : Finset.univ.inf' Finset.univ_nonempty c ≤ c j := Finset.inf'_le _ (Finset.mem_univ j)
    have hcH : 0 < Finset.univ.inf' Finset.univ_nonempty c := (Finset.lt_inf'_iff _).2 fun j _ => hc j
    calc c₀ ^ 2 * Finset.univ.inf' Finset.univ_nonempty c / 4
        = c₀ ^ 2 / 4 * Finset.univ.inf' Finset.univ_nonempty c := by ring
      _ ≤ ρ * c j := mul_le_mul hρlo hcj hcH.le hρ0.le
  · have hBj : B j ≤ Finset.univ.sup' Finset.univ_nonempty B := Finset.le_sup' B (Finset.mem_univ j)
    calc ρ * B j ≤ 1 * B j := mul_le_mul_of_nonneg_right hρhi (hB j).le
      _ ≤ _ := by linarith

/-- Logarithm comparison: `|log x − log y| ≤ |x − y| / min x y`. -/
theorem ksw_abs_log_sub_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log x - Real.log y| ≤ |x - y| / min x y := by
  have hm : 0 < min x y := lt_min hx hy
  have h1 : Real.log x - Real.log y ≤ |x - y| / min x y := by
    have : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    rw [Real.log_div hx.ne' hy.ne'] at this
    have e : x / y - 1 = (x - y) / y := by field_simp
    rw [e] at this
    refine this.trans ?_
    calc (x - y) / y ≤ |x - y| / y := div_le_div_of_nonneg_right (le_abs_self _) hy.le
      _ ≤ |x - y| / min x y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_right _ _)
  have h2 : Real.log y - Real.log x ≤ |x - y| / min x y := by
    have : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at this
    have e : y / x - 1 = (y - x) / x := by field_simp
    rw [e] at this
    refine this.trans ?_
    calc (y - x) / x ≤ |x - y| / x := by
          rw [abs_sub_comm]; exact div_le_div_of_nonneg_right (le_abs_self _) hx.le
      _ ≤ |x - y| / min x y := div_le_div_of_nonneg_left (abs_nonneg _) hm (min_le_left _ _)
  rw [abs_le]; constructor <;> linarith

/-- Data of the near-node comparison for `E`, `c₀`: scale facts. -/
theorem ksw_E_data {C : ℝ} (hC : 1 ≤ C) {E : PeriodMatrix} (hw : wellShaped C E) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hdet : 4 / c₀ ^ 2 ≤ (E.det : ℝ)) :
    let n := kswScale c₀ E
    (∀ v : ℝ × ℝ, ∀ t : ℝ, |v.1| ≤ t → |v.2| ≤ t → ‖kswF E n v‖ ≤ 2 * c₀ * Real.sqrt C * t) ∧
    (∀ v : ℝ × ℝ, ∀ t : ℝ, t = max |v.1| |v.2| → c₀ * t / (4 * Real.sqrt C) ≤ ‖kswF E n v‖) := by
  obtain ⟨h2, hn1, hn2⟩ := ksw_scale_bounds hc₀ hdet
  exact ⟨fun v t h0 h1 => ksw_kswF_upper hw hc₀ hn1 h0 h1,
    fun v t ht => ksw_kswF_lower hC hw hc₀ hn2 ht⟩

/-- The `kswPskew` slices are `log P` along lines `x + s w`. -/
theorem ksw_pskew_slice_fst (hS : KSWHyp P zeros H) (j : Fin (m + 1)) (E : PeriodMatrix) (n : ℕ)
    (v : ℝ × ℝ) :
    (fun r => kswPskew P E n (zeros j) (r, v.2)) =
      fun s : ℝ => Real.log ((P ∘ torusChart) (kswNodes zeros j +
        (v.2 • kswF E n (0, 1) + s • kswF E n (1, 0)))) := by
  funext r
  rw [hS.pskew_eq, ksw_kswF_decomp, add_comm (r • kswF E n (1, 0)) (v.2 • kswF E n (0, 1))]

theorem ksw_pskew_slice_snd (hS : KSWHyp P zeros H) (j : Fin (m + 1)) (E : PeriodMatrix) (n : ℕ)
    (v : ℝ × ℝ) :
    (fun s => kswPskew P E n (zeros j) (v.1, s)) =
      fun s : ℝ => Real.log ((P ∘ torusChart) (kswNodes zeros j +
        (v.1 • kswF E n (1, 0) + s • kswF E n (0, 1)))) := by
  funext r
  rw [hS.pskew_eq, ksw_kswF_decomp]

/-- **S3** (corrected): `t⁻⁴` bounds for the fourth derivatives of `log P_skew` and `log P̃`. -/
theorem ksw_loc_deriv_near (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ (j : Fin (m + 1)) (v : ℝ × ℝ),
        0 < max |v.1| |v.2| → max |v.1| |v.2| ≤ 3 / 4 →
          |iteratedDeriv 4 (fun r => kswPskew P E (kswScale c₀ E) (zeros j) (r, v.2)) v.1| ≤
              K / max |v.1| |v.2| ^ 4 ∧
          |iteratedDeriv 4 (fun s => kswPskew P E (kswScale c₀ E) (zeros j) (v.1, s)) v.2| ≤
              K / max |v.1| |v.2| ^ 4 ∧
          |iteratedDeriv 4 (fun r => kswPrect (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j))
              r v.2) v.1| ≤ K / max |v.1| |v.2| ^ 4 ∧
          |iteratedDeriv 4 (fun s => kswPrect (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j))
              v.1 s) v.2| ≤ K / max |v.1| |v.2| ^ 4 := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  obtain ⟨δ, hδ, hcore⟩ := ksw_slice_core hS
  obtain ⟨cH, BH, hcH, hBH, hA⟩ := ksw_A_mem hS C'
  refine ⟨min δ 1 / (2 * Real.sqrt C'), by positivity, fun c₀ hc₀ hc₀₁ => ?_⟩
  have hc₀2 : 2 * c₀ * Real.sqrt C' ≤ min δ 1 := by
    have := mul_le_mul_of_nonneg_right hc₀₁ (by positivity : 0 ≤ 2 * Real.sqrt C')
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hc₀1 : c₀ ≤ 1 := by
    have : min δ 1 / (2 * Real.sqrt C') ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [min_le_right δ 1]
    linarith
  obtain ⟨K1, hK1⟩ := hcore (c₀ / (4 * Real.sqrt C')) (2 * c₀ * Real.sqrt C') (by positivity)
    (by positivity)
  obtain ⟨K2, hK20, hK2⟩ := ksw_prect_log4 (cc := c₀ ^ 2 * cH / 4) (B := BH) (by positivity)
  refine ⟨|K1| + K2 + 1, 4 / c₀ ^ 2, by positivity, by positivity, fun E hw hdet j v ht0 ht1 => ?_⟩
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  set t := max |v.1| |v.2| with htdef
  have hr : |v.1| ≤ t := le_max_left _ _
  have hs : |v.2| ≤ t := le_max_right _ _
  have ht1' : t ≤ 1 := by linarith
  obtain ⟨hup, hlo⟩ := ksw_E_data hC1 hw' hc₀ hdet
  have hKle : K1 / t ^ 4 ≤ (|K1| + K2 + 1) / t ^ 4 :=
    div_le_div_of_nonneg_right (by linarith [le_abs_self K1]) (by positivity)
  have hK2le : K2 / t ^ 4 ≤ (|K1| + K2 + 1) / t ^ 4 :=
    div_le_div_of_nonneg_right (by linarith [abs_nonneg K1]) (by positivity)
  have hF1 : ‖kswF E (kswScale c₀ E) (1, 0)‖ ≤ 1 := by
    have := hup (1, 0) 1 (by simp) (by simp)
    linarith [min_le_right δ 1]
  have hF0 : ‖kswF E (kswScale c₀ E) (0, 1)‖ ≤ 1 := by
    have := hup (0, 1) 1 (by simp) (by simp)
    linarith [min_le_right δ 1]
  have hy_up : ‖kswF E (kswScale c₀ E) v‖ ≤ (2 * c₀ * Real.sqrt C') * t := hup v t hr hs
  have hy_lo : c₀ / (4 * Real.sqrt C') * t ≤ ‖kswF E (kswScale c₀ E) v‖ := by
    have := hlo v t rfl
    rwa [mul_div_right_comm] at this
  have hΛδ : 2 * c₀ * Real.sqrt C' ≤ δ := hc₀2.trans (min_le_left _ _)
  have hpt : v.2 • kswF E (kswScale c₀ E) (0, 1) + v.1 • kswF E (kswScale c₀ E) (1, 0) =
      kswF E (kswScale c₀ E) v := by
    rw [add_comm, ← ksw_kswF_decomp]
  have hpt' : v.1 • kswF E (kswScale c₀ E) (1, 0) + v.2 • kswF E (kswScale c₀ E) (0, 1) =
      kswF E (kswScale c₀ E) v := by
    rw [← ksw_kswF_decomp]
  have hAm := hA c₀ hc₀ hc₀1 E hw' hdet j
  obtain ⟨m1, m2⟩ := hK2 _ hAm v.1 v.2 t hr hs rfl ht0 ht1
  refine ⟨?_, ?_, m1.trans hK2le, m2.trans hK2le⟩
  · rw [ksw_pskew_slice_fst hS j E]
    refine (hK1 j (v.2 • kswF E (kswScale c₀ E) (0, 1)) (kswF E (kswScale c₀ E) (1, 0)) v.1 t
      ht0 ht1' hF1 ?_ ?_ hΛδ).trans hKle
    · rw [show v.2 • kswF E (kswScale c₀ E) (0, 1) + v.1 • kswF E (kswScale c₀ E) (1, 0) =
        kswF E (kswScale c₀ E) v from hpt]; exact hy_lo
    · rw [show v.2 • kswF E (kswScale c₀ E) (0, 1) + v.1 • kswF E (kswScale c₀ E) (1, 0) =
        kswF E (kswScale c₀ E) v from hpt]; exact hy_up
  · rw [ksw_pskew_slice_snd hS j E]
    refine (hK1 j (v.1 • kswF E (kswScale c₀ E) (1, 0)) (kswF E (kswScale c₀ E) (0, 1)) v.2 t
      ht0 ht1' hF0 ?_ ?_ hΛδ).trans hKle
    · rw [show v.1 • kswF E (kswScale c₀ E) (1, 0) + v.2 • kswF E (kswScale c₀ E) (0, 1) =
        kswF E (kswScale c₀ E) v from hpt']; exact hy_lo
    · rw [show v.1 • kswF E (kswScale c₀ E) (1, 0) + v.2 • kswF E (kswScale c₀ E) (0, 1) =
        kswF E (kswScale c₀ E) v from hpt']; exact hy_up

/-- **S4** (corrected): `|log P_skew − log P̃| ≤ K t` on `t = max |r| |s| ≤ 3/4`. -/
theorem ksw_loc_taylor (hS : KSWHyp P zeros H) (C : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ c₁ → ∃ K D : ℝ, 0 < K ∧ 0 < D ∧
      ∀ E : PeriodMatrix, wellShaped C E → D ≤ (E.det : ℝ) → ∀ (j : Fin (m + 1)) (v : ℝ × ℝ),
        0 < max |v.1| |v.2| → max |v.1| |v.2| ≤ 3 / 4 →
          |kswPskew P E (kswScale c₀ E) (zeros j) v -
              kswPrect (((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j)) v.1 v.2| ≤
            K * max |v.1| |v.2| := by
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hsC : 1 ≤ Real.sqrt C' := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC1
  obtain ⟨c4, hc4, δ4, hδ4, hnear⟩ := hS.near_lower
  obtain ⟨Cn, hCn, hcub⟩ := hS.near_cubic
  obtain ⟨cH, BH, hcH, hBH, hA⟩ := ksw_A_mem hS C'
  refine ⟨min δ4 1 / (2 * Real.sqrt C'), by positivity, fun c₀ hc₀ hc₀₁ => ?_⟩
  have hc₀2 : 2 * c₀ * Real.sqrt C' ≤ min δ4 1 := by
    have := mul_le_mul_of_nonneg_right hc₀₁ (by positivity : 0 ≤ 2 * Real.sqrt C')
    rw [div_mul_cancel₀ _ (by positivity)] at this
    linarith
  have hc₀1 : c₀ ≤ 1 := by
    have : min δ4 1 / (2 * Real.sqrt C') ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [min_le_right δ4 1]
    linarith
  set Λ := 2 * c₀ * Real.sqrt C' with hΛ
  set l := c₀ / (4 * Real.sqrt C') with hl
  have hl0 : 0 < l := by positivity
  have hΛ0 : 0 < Λ := by positivity
  set cc := c₀ ^ 2 * cH / 4 with hcc
  have hcc0 : 0 < cc := by positivity
  set Bp := max BH 1 with hBp
  have hBp0 : 0 < Bp := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ℓ : ℝ := 8 * cc ^ 2 / (9 * Bp) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set μ := min (c4 * l ^ 2) ℓ with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) hℓ0
  refine ⟨(Cn * Λ ^ 3 + 2048 * Bp) / μ, 4 / c₀ ^ 2, by positivity, by positivity,
    fun E hw hdet j v ht0 ht1 => ?_⟩
  have hw' : wellShaped C' E := kswWellShaped_mono (le_max_left _ _) hw
  set t := max |v.1| |v.2| with htdef
  have hr : |v.1| ≤ t := le_max_left _ _
  have hs : |v.2| ≤ t := le_max_right _ _
  obtain ⟨hup, hlo⟩ := ksw_E_data hC1 hw' hc₀ hdet
  set y := kswF E (kswScale c₀ E) v with hy
  have hy_up : ‖y‖ ≤ Λ * t := hup v t hr hs
  have hy_lo : l * t ≤ ‖y‖ := by
    have := hlo v t rfl
    rwa [mul_div_right_comm] at this
  have hyδ : ‖y‖ ≤ δ4 := by
    have : Λ * t ≤ Λ := by nlinarith
    linarith [min_le_left δ4 1]
  have hAm := hA c₀ hc₀ hc₀1 E hw' hdet j
  set A := ((kswScale c₀ E : ℕ) : ℝ) ^ 2 • transformed E (H j) with hAdef
  set a := (P ∘ torusChart) (kswNodes zeros j + y) with ha
  set b := kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * v.1) (2 * Real.pi * v.2) with hb
  have hpsk : kswPskew P E (kswScale c₀ E) (zeros j) v = Real.log a := hS.pskew_eq j E _ v
  have hpr : kswPrect A v.1 v.2 = Real.log b := ksw_prect_eq A v.1 v.2
  have ha_lo : μ * t ^ 2 ≤ a := by
    have h1 := hnear j y hyδ
    have h2 : (l * t) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by positivity) hy_lo 2
    have h3 : c4 * l ^ 2 * t ^ 2 ≤ c4 * ‖y‖ ^ 2 := by
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa [mul_comm] using h2) hc4.le
    have h4 : μ ≤ c4 * l ^ 2 := min_le_left _ _
    exact (mul_le_mul_of_nonneg_right h4 (sq_nonneg t)).trans (h3.trans h1)
  have hb_lo : μ * t ^ 2 ≤ b := by
    have := ksw_prect_lower hcc0 hAm (r := v.1) (s := v.2) rfl ht1
    have h4 : μ ≤ ℓ := min_le_right _ _
    exact (mul_le_mul_of_nonneg_right h4 (sq_nonneg t)).trans this
  have hcub' := hcub j y
  have htay := ksw_prect_taylor hAm hr hs ht1
  rw [← ksw_quadratic_kswF] at htay
  have hy3 : ‖y‖ ^ 3 ≤ (Λ * t) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hy_up 3
  have hab : |a - b| ≤ (Cn * Λ ^ 3 + 2048 * Bp) * t ^ 3 := by
    have e : a - b = (a - 4 * Real.pi ^ 2 * quadratic (H j) y) -
        (b - 4 * Real.pi ^ 2 * quadratic (H j) y) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have : Cn * ‖y‖ ^ 3 ≤ Cn * (Λ * t) ^ 3 := mul_le_mul_of_nonneg_left hy3 hCn.le
    nlinarith [mul_pow Λ t 3]
  have hpos_t : 0 < t ^ 2 := by positivity
  have hmin : μ * t ^ 2 ≤ min a b := le_min ha_lo hb_lo
  have hmin0 : 0 < min a b := lt_of_lt_of_le (by positivity) hmin
  rw [hpsk, hpr]
  refine (ksw_abs_log_sub_le (lt_of_lt_of_le (by positivity) ha_lo)
    (lt_of_lt_of_le (by positivity) hb_lo)).trans ?_
  calc |a - b| / min a b ≤ ((Cn * Λ ^ 3 + 2048 * Bp) * t ^ 3) / (μ * t ^ 2) :=
        div_le_div₀ (by positivity) hab (by positivity) hmin
    _ = (Cn * Λ ^ 3 + 2048 * Bp) / μ * t := by field_simp

end

end TiltedIsing.KSWDraft

