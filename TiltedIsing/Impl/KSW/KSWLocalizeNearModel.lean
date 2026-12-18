-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.KSW.KSWLocalizeModelDeriv
public import TiltedIsing.Impl.KSW.KSWLocalizeDefs
public import TiltedIsing.Impl.KSW.KSWModelSymbol
public import TiltedIsing.Impl.KSW.KSWWellShapedExtra

/-! # KSW Lemma 6.3, S3/S4 (model part), in terms of `kswPrect` and `kswPDSet`

For `A ∈ kswPDSet cc B` (`cc > 0`): `t⁻⁴` bounds for the fourth derivatives of `kswPrect A` along
both coordinate directions, the quadratic lower bound of `P̃`, and the cubic Taylor estimate, all
for `t = max |r| |s| ≤ 3/4` (so that the distance to `ℤ²` is `t`; `P̃` vanishes at `ℤ²`). -/

@[expose] public section

namespace TiltedIsing.KSWDraft

open Matrix
open scoped Classical Matrix ContDiff

noncomputable section

theorem ksw_prect_eq (A : Hessian) (r s : ℝ) :
    kswPrect A r s =
      Real.log (kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r) (2 * Real.pi * s)) := by
  unfold kswPrect
  rw [ksw_symbol_real, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rfl

theorem kswPDSet_mono {c c' B B' : ℝ} (hc : c' ≤ c) (hB : B ≤ B') {A : Hessian}
    (hA : A ∈ kswPDSet c B) : A ∈ kswPDSet c' B' := by
  rw [ksw_mem_kswPDSet_iff] at hA ⊢
  obtain ⟨hs, hb, hq⟩ := hA
  refine ⟨hs, fun i j => (hb i j).trans hB, fun x => ?_⟩
  have := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ x 0 ^ 2 + x 1 ^ 2)
  linarith [hq x]

/-- Lower bound of the model symbol on `max |r| |s| ≤ 3/4`. -/
theorem ksw_prect_lower {cc B : ℝ} (hcc : 0 < cc) {A : Hessian} (hA : A ∈ kswPDSet cc B)
    {r s t : ℝ} (ht : t = max |r| |s|) (ht1 : t ≤ 3 / 4) :
    8 * cc ^ 2 / (9 * max B 1) * t ^ 2 ≤
      kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r) (2 * Real.pi * s) := by
  obtain ⟨h0, h1⟩ := ksw_pd_diag hA
  have hdet := ksw_pd_det hcc hA
  have hs := hA.1
  have hdet' : cc ^ 2 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, ← hs] at hdet; linarith
  have hB := hA.2.1
  have hBp : 0 < max B 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have h00 : A 0 0 ≤ max B 1 := ((le_abs_self _).trans (hB 0 0)).trans (le_max_left _ _)
  have h11 : A 1 1 ≤ max B 1 := ((le_abs_self _).trans (hB 1 1)).trans (le_max_left _ _)
  have := ksw_realForm_lower_sup (A := A) (by linarith) (by linarith) (by nlinarith) ht ht1
  refine le_trans ?_ this
  have hq : cc ^ 2 / (2 * max B 1) ≤ (A 0 0 * A 1 1 - A 0 1 ^ 2) / (A 0 0 + A 1 1) := by
    apply div_le_div₀ (by nlinarith) hdet' (by linarith) (by linarith)
  have e : 8 * cc ^ 2 / (9 * max B 1) = 4 * (cc ^ 2 / (2 * max B 1)) * (4 / 9) := by
    field_simp; ring
  rw [e]
  have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
  gcongr

/-- `t⁻⁴` bounds for the fourth derivatives of `kswPrect A` along both coordinate directions. -/
theorem ksw_prect_log4 {cc B : ℝ} (hcc : 0 < cc) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ A ∈ kswPDSet cc B, ∀ r s t : ℝ, |r| ≤ t → |s| ≤ t → t = max |r| |s| →
      0 < t → t ≤ 3 / 4 →
        |iteratedDeriv 4 (fun r' => kswPrect A r' s) r| ≤ K / t ^ 4 ∧
        |iteratedDeriv 4 (fun s' => kswPrect A r s') s| ≤ K / t ^ 4 := by
  set Bp := max B 1 with hBp
  have hBp0 : 0 < Bp := lt_of_lt_of_le one_pos (le_max_right _ _)
  set ℓ : ℝ := 8 * cc ^ 2 / (9 * Bp) with hℓ
  have hℓ0 : 0 < ℓ := by positivity
  set X : ℝ := 6 * Bp * (2 * Real.pi) ^ 4 / ℓ with hX
  refine ⟨6 * X ^ 4 + 12 * X ^ 3 + 7 * X ^ 2 + X, by positivity, fun A hA r s t hr hs ht ht0 ht1 => ?_⟩
  have hB := hA.2.1
  have hlow := ksw_prect_lower hcc hA ht ht1
  have h00 : |A 0 0| ≤ Bp := (hB 0 0).trans (le_max_left _ _)
  have h11 : |A 1 1| ≤ Bp := (hB 1 1).trans (le_max_left _ _)
  have h01 : |A 0 1| ≤ Bp := (hB 0 1).trans (le_max_left _ _)
  have ht1' : t ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · simp only [ksw_prect_eq]
    exact ksw_R_log4 (a := A 0 0) (b := A 1 1) (c := A 0 1) h00 h01 hℓ0 hr hs ht0 ht1' hlow
  · simp only [ksw_prect_eq]
    have e : (fun s' => Real.log (kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r)
        (2 * Real.pi * s'))) =
        fun s' => Real.log (kswR (A 1 1) (A 0 0) (A 0 1) (2 * Real.pi * s')
          (2 * Real.pi * r)) := by
      funext s'; rw [kswR_swap]
    rw [e]
    have hlow' : ℓ * t ^ 2 ≤ kswR (A 1 1) (A 0 0) (A 0 1) (2 * Real.pi * s) (2 * Real.pi * r) := by
      rw [← kswR_swap]; exact hlow
    exact ksw_R_log4 (a := A 1 1) (b := A 0 0) (c := A 0 1) h11 h01 hℓ0 hs hr ht0 ht1' hlow'

/-- Cubic Taylor estimate for `P̃` against `4π² q_A`. -/
theorem ksw_prect_taylor {cc B : ℝ} {A : Hessian} (hA : A ∈ kswPDSet cc B) {r s t : ℝ}
    (hr : |r| ≤ t) (hs : |s| ≤ t) (ht1 : t ≤ 3 / 4) :
    |kswR (A 0 0) (A 1 1) (A 0 1) (2 * Real.pi * r) (2 * Real.pi * s) -
        4 * Real.pi ^ 2 * quadratic A ![r, s]| ≤ 2048 * max B 1 * t ^ 3 := by
  have hB := hA.2.1
  have h00 : |A 0 0| ≤ max B 1 := (hB 0 0).trans (le_max_left _ _)
  have h11 : |A 1 1| ≤ max B 1 := (hB 1 1).trans (le_max_left _ _)
  have h01 : |A 0 1| ≤ max B 1 := (hB 0 1).trans (le_max_left _ _)
  have := ksw_R_taylor h00 h11 h01 hr hs ht1
  have e : quadratic A ![r, s] = A 0 0 * r ^ 2 + 2 * A 0 1 * r * s + A 1 1 * s ^ 2 := by
    rw [ksw_quadratic_expand]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← hA.1]; ring
  rw [e]
  exact this

end

end TiltedIsing.KSWDraft

