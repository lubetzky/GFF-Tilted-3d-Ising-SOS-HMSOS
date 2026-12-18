-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeChiralFarEnvelopeBounds
import TiltedIsing.Impl.RG.ReferenceLatticeUVShellMeasurability
import Mathlib.Tactic

/-! # Row and column masses for the localized high-band operator, -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG

/-- Row and column estimates for the sum of the absolute high-band kernels.
The pointwise weighted sum controls columns and the far part of each row.
Each row sees at most `d` nearby pieces, controlled using their individual
weighted amplitudes. The constant is independent of the period lattice. -/
theorem referenceLatticeChiralBand_schur_masses_le (χ : ReferenceLatticeProfile) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
      (N : ℕ) (ω : Bool) (n d : ℕ) (M : Fin n → ℕ) (A : Fin n → (ℝ × ℝ) → ℂ)
      (u : Fin n → ℝ≥0∞) (η : ℝ≥0∞) (near : (ℝ × ℝ) → Finset (Fin n)),
      let D := ZSpan.fundamentalDomain (referenceLatticePeriodBasis B hB)
      let w := fun i => ENNReal.ofReal ((2 : ℝ) ^ (-(M i : ℤ)))
      let k := fun x y => ∑ i,
        ‖referenceLatticeChiralBandKernel χ B N (M i) ω (y - x)‖ₑ * ‖A i y‖ₑ
      (∀ i, Measurable (A i)) →
      (∀ i, w i * u i ≤ η) → (∀ i y, ‖A i y‖ₑ ≤ u i) →
      (∀ y, ∑ i, w i * ‖A i y‖ₑ ≤ η) → (∀ x, (near x).card ≤ d) →
      (∀ x y i, i ∉ near x → A i y ≠ 0 → ∀ m : ℤ × ℤ,
        1 ≤ momentumNorm (-(y - x) + referenceLatticePeriodHom B m)) →
      (∀ x, (∫⁻ y in D, k x y) ≤ C * (d + 1 : ℕ) * η) ∧
      (∀ y, (∫⁻ x in D, k x y) ≤ C * η) := by
  classical
  obtain ⟨b, hb, hbmass⟩ := referenceLatticeChiralBandKernel_translated_mass_bound χ
  obtain ⟨a, c, ha, hc, hfar⟩ := referenceLatticeChiralBandKernel_far_enorm_le χ
  obtain ⟨L, hL, hLmass⟩ := referenceLatticeChiralFarEnvelope_translated_mass a ha
  let bE := ENNReal.ofReal b
  let cE := ENNReal.ofReal c
  let C := max bE (cE * L)
  refine ⟨C, max_lt ENNReal.ofReal_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hL), ?_⟩
  intro B hB N ω n d M A u η near D w k hA hu hAu hweight hdegree hsep
  let μ : Measure (ℝ × ℝ) := volume.restrict D
  let g := fun i (z : ℝ × ℝ) => ‖referenceLatticeChiralBandKernel χ B N (M i) ω z‖ₑ
  let E := referenceLatticeChiralFarEnvelope B a
  have hg (i : Fin n) : Measurable (g i) := by
    unfold g referenceLatticeChiralBandKernel
    exact (continuous_finsetSum _ fun _ _ =>
      referenceLatticeTorusShellImageKernel_continuous χ B hB _ ω).enorm.measurable
  have hgm (i : Fin n) (x : ℝ × ℝ) : (∫⁻ y, g i (y - x) ∂μ) ≤ bE * w i := by
    rw [← ENNReal.ofReal_mul hb.le]
    exact hbmass B hB N (M i) ω x
  have hge (x : ℝ × ℝ) : Measurable (fun y => E (y - x)) :=
    (referenceLatticeChiralFarEnvelope_measurable B a).comp (measurable_id.sub measurable_const)
  have hsub (i : Fin n) (x : ℝ × ℝ) : Measurable (fun y => g i (y - x)) :=
    (hg i).comp (measurable_id.sub measurable_const)
  have hcol (y : ℝ × ℝ) : (∫⁻ x, k x y ∂μ) ≤ C * η := by
    have hs (i : Fin n) : Measurable (fun x => g i (y - x)) :=
      (hg i).comp (measurable_const.sub measurable_id)
    change (∫⁻ x, ∑ i, g i (y - x) * ‖A i y‖ₑ ∂μ) ≤ _
    rw [lintegral_finsetSum _ (fun i _ => (hs i).mul_const _)]
    calc
      _ ≤ ∑ i, (bE * w i) * ‖A i y‖ₑ := by
        apply Finset.sum_le_sum
        intro i _
        rw [lintegral_mul_const _ (hs i)]
        have he : (∫⁻ x, g i (y - x) ∂μ) = ∫⁻ x, g i (x - y) ∂μ := by
          apply lintegral_congr
          intro x
          simp only [g, ← neg_sub x y, referenceLatticeChiralBandKernel_neg, enorm_neg]
        rw [he]
        exact mul_le_mul (hgm i y) le_rfl (by positivity) (by positivity)
      _ = bE * ∑ i, w i * ‖A i y‖ₑ := by simp only [Finset.mul_sum, mul_assoc]
      _ ≤ C * η := mul_le_mul (le_max_left _ _) (hweight y) (by positivity) (by positivity)
  refine ⟨?_, hcol⟩
  intro x
  let J := (Finset.univ : Finset (Fin n)) \ near x
  let P := fun y => ∑ i ∈ near x, g i (y - x) * u i
  have hP : Measurable P := Finset.measurable_sum _ fun i _ => (hsub i x).mul_const _
  have hpoint (y : ℝ × ℝ) : k x y ≤ P y + (cE * E (y - x)) * η := by
    have hsplit :
        k x y = (∑ i ∈ near x, g i (y - x) * ‖A i y‖ₑ) +
          ∑ i ∈ J, g i (y - x) * ‖A i y‖ₑ := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ (near x))]
    rw [hsplit]
    apply add_le_add
    · exact Finset.sum_le_sum fun i _ =>
        mul_le_mul le_rfl (hAu i y) (by positivity) (by positivity)
    · calc
        _ ≤ ∑ i ∈ J, (cE * E (y - x)) * (w i * ‖A i y‖ₑ) := by
          apply Finset.sum_le_sum
          intro i hi
          by_cases hAi : A i y = 0
          · simp [hAi]
          have hz := hfar B N (M i) ω (y - x)
            (hsep x y i (Finset.mem_sdiff.mp hi).2 hAi)
          change g i (y - x) ≤ ENNReal.ofReal (c * (2 : ℝ)^(-(M i : ℤ))) * E (y - x) at hz
          rw [ENNReal.ofReal_mul hc.le] at hz
          calc
            _ ≤ ((cE * w i) * E (y - x)) * ‖A i y‖ₑ :=
              mul_le_mul hz le_rfl (by positivity) (by positivity)
            _ = _ := by ac_rfl
        _ = (cE * E (y - x)) * ∑ i ∈ J, w i * ‖A i y‖ₑ := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul le_rfl
          ((Finset.sum_le_sum_of_subset (Finset.subset_univ J)).trans (hweight y))
          (by positivity) (by positivity)
  have hnear : (∫⁻ y, P y ∂μ) ≤ (d : ℝ≥0∞) * (bE * η) := by
    unfold P
    rw [lintegral_finsetSum _ (fun i _ => (hsub i x).mul_const _)]
    calc
      _ ≤ ∑ i ∈ near x, bE * η := by
        apply Finset.sum_le_sum
        intro i _
        rw [lintegral_mul_const _ (hsub i x)]
        calc
          _ ≤ (bE * w i) * u i :=
            mul_le_mul (hgm i x) le_rfl (by positivity) (by positivity)
          _ = bE * (w i * u i) := mul_assoc _ _ _
          _ ≤ _ := mul_le_mul le_rfl (hu i) (by positivity) (by positivity)
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast hdegree x) le_rfl (by positivity) (by positivity)
  have hF : (∫⁻ y, (cE * E (y - x)) * η ∂μ) = (cE * L) * η := by
    have hh : Measurable (fun y => cE * E (y - x)) := measurable_const.mul (hge x)
    rw [lintegral_mul_const _ hh, lintegral_const_mul _ (hge x)]
    change cE * (∫⁻ y, E (y - x) ∂μ) * η = _
    rw [hLmass B hB x]
  calc
    _ ≤ ∫⁻ y, P y + (cE * E (y - x)) * η ∂μ := lintegral_mono hpoint
    _ = (∫⁻ y, P y ∂μ) + (cE * L) * η := by rw [lintegral_add_left hP, hF]
    _ ≤ (d : ℝ≥0∞) * (bE * η) + C * η := add_le_add hnear
      (mul_le_mul (le_max_right _ _) le_rfl (by positivity) (by positivity))
    _ ≤ (d : ℝ≥0∞) * (C * η) + C * η := by gcongr; exact le_max_left _ _
    _ = _ := by push_cast; ring

/-- A capped dyadic split has inverse-scale control on active high bands
and the forward-scale control needed to sum intermediate shells. Apply it
with `r = κ * a_Q` for the local amplitude `a_Q`. -/
theorem referenceLatticeChiralBand_exists_adaptive_scale (N : ℕ) (r : ℝ) :
    ∃ M : ℕ, M ≤ N ∧
      (M < N → r * (2 : ℝ) ^ (-(M : ℤ)) ≤ 1) ∧
      (0 < M → (2 : ℝ) ^ M ≤ 2 * r) := by
  let m := Nat.clog 2 ⌈r⌉₊
  let M := min N m
  have hMN : M ≤ N := min_le_left _ _
  have hMm : M ≤ m := min_le_right _ _
  refine ⟨M, hMN, ?_, ?_⟩
  · intro h
    have heq : M = m := by
      by_contra hn
      have hm : N ≤ m := le_of_not_gt fun h' => hn (min_eq_right h'.le)
      rw [show M = N from min_eq_left hm] at h
      exact (lt_irrefl N) h
    have hpow : r ≤ (2 : ℝ) ^ M := by
      refine (Nat.le_ceil r).trans ?_
      rw [heq]
      exact_mod_cast (Nat.le_pow_clog (by decide : 1 < 2) ⌈r⌉₊)
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    exact (div_le_one (by positivity)).mpr hpow
  · intro h
    have hm : 0 < m := h.trans_le hMm
    have hr : 1 < ⌈r⌉₊ := by
      by_contra hn
      exact hm.ne' (Nat.clog_of_right_le_one (le_of_not_gt hn) 2)
    have hp : (2 : ℝ) ^ (m - 1) < r := by
      have hpNat : (2 : ℕ) ^ (m - 1) < ⌈r⌉₊ :=
        Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hr
      exact_mod_cast Nat.lt_ceil.mp hpNat
    have heq : m = (m - 1) + 1 := by omega
    calc
      _ ≤ (2 : ℝ) ^ m := by
        gcongr
        norm_num
      _ = (2 : ℝ) ^ (m - 1) * 2 := by
        conv_lhs => rw [heq]
        rw [pow_succ]
      _ ≤ 2 * r := by linarith

end TiltedIsing.Impl.RG
