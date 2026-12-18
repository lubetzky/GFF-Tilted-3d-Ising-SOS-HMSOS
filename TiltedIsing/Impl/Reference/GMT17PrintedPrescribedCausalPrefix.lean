-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedCausalFromFixedRatio
import TiltedIsing.Impl.Reference.GMT17PrintedCausalPrefix
import TiltedIsing.Impl.Reference.GMT17PrintedCausalRatioInduction
import TiltedIsing.Impl.Reference.GMT17PrintedPrescribedTopJets
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioNative
import Mathlib.Tactic

/-! # Causal guard for constructing the printed prefix in units -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51

/-- Guarded native successors with real jets suffice to construct the
prescribed prefix. The already established fixed-ratio and Taylor
bounds keep the ratios and divisors admissible on every eligible
resize, with the common witnesses of Lemma 5.23 [`lem:reference-localization-comparison`]. -/
theorem printedPrescribedPrefixV2_of_guardedJets_on_resizes
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) {rN : ℝ} (hrN : 0 < rN)
    (hNative : ∀ (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ rN → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∃ (V : Action (j + 2)) (ell out : ℝ),
        Functional.Step a (j + 1) (fun k => (w k, z k)) V ∧ Jets (j + 2) V ell out) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val),
            ∀ (e : ℝ), 0 < e → e ≤ r → ∀ (J : ℕ) (u : ℕ → ℝ) (a : ℝ),
              bareCoordinate a = 4 * u 0 → (∀ k ≤ J, |u k| ≤ e) →
              ∃ (V : (k : ℕ) → Action k) (ell z : ℕ → ℝ), PrintedPrescribedPrefix a u J V ell z := by
  obtain ⟨S₁, r₁, g₁, A₁, _, hS₁, hr₁, hg₁, hA₁, _, Hfixed⟩ :=
    printedFixedRatioErrorV2_of_step_on_resizes E support hsupport
  obtain ⟨S₂, r₂, g, _, _, L, hS₂, hr₂, hg, hgg₁, hg192, _, _, hL, Htaylor⟩ :=
    printedCausalTaylorReadoutsV2_on_resizes support hsupport hg₁
  obtain ⟨S₃, r₃, A₃, _, hS₃, hr₃, hA₃, _, Htop⟩ :=
    printedFixedRatioTopPrefixV2_on_resizes support hsupport
  obtain ⟨rT, hrT, HrealTop⟩ := printedTopStep_exists_with_realJets
  let A := max A₁ A₃
  have hA : 0 ≤ A := hA₁.le.trans (le_max_left _ _)
  obtain ⟨r₄, hr₄, Hsmall⟩ := printedPrepared_causalRatio_smallness hg hA hL.le
  let S := min S₁ (min S₂ S₃)
  let r := min 4 (min (rN / 4) (min (rT / 4) (min r₁ (min r₂ (min r₃ r₄)))))
  refine ⟨S, r, lt_min hS₁ (lt_min hS₂ hS₃),
    lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
      (lt_min hr₁ (lt_min hr₂ (lt_min hr₃ hr₄))))), ?_⟩
  intro W s b P hs i y B cut hcut e he her J u a ha hu
  let D := criticalResizeCutoff B cut hcut
  let Δ := |D.A.toLinearEquiv.toLinearMap.det|
  let t (k : ℕ) := Δ * u k
  let T := (criticalCausalNormalization (criticalCanonicalNormalizationJet D t)).z
  have hs₁ := hs.trans (min_le_left _ _)
  have hs' := hs.trans (min_le_right _ _)
  have hs₂ := hs'.trans (min_le_left _ _)
  have hs₃ := hs'.trans (min_le_right _ _)
  have he₄ : e ≤ 4 := her.trans (min_le_left _ _)
  have her' := her.trans (min_le_right _ _)
  have heN := her'.trans (min_le_left _ _)
  have her'' := her'.trans (min_le_right _ _)
  have heT := her''.trans (min_le_left _ _)
  have he' := her''.trans (min_le_right _ _)
  have he₁ := he'.trans (min_le_left _ _)
  have he'' := he'.trans (min_le_right _ _)
  have he₂ := he''.trans (min_le_left _ _)
  have he''' := he''.trans (min_le_right _ _)
  have he₃ := he'''.trans (min_le_left _ _)
  have ht : ∀ k ≤ J + 1, |T k| ≤ g / 2 :=
    (Htaylor W s b P hs₂ i y cut hcut e he he₂ J u hu).1
  obtain ⟨hsmall, hcontract⟩ := Hsmall e he.le (he'''.trans (min_le_right _ _))
  have hau : plaquetteParameter (4 * u 0) = a := by
    rw [← ha]
    unfold plaquetteParameter bareCoordinate
    rw [show 1 - -32 * (Real.exp a - 1) / 32 = Real.exp a by ring, Real.log_exp]
  have haSmall : |a| ≤ |u 0| / 4 := by
    rw [← hau]
    exact abs_plaquetteParameter_four_mul_le ((hu 0 (Nat.zero_le _)).trans he₄)
  have hSteps : ∀ j ≤ J, ∀ zp : Fin (j + 1) → ℝ, zp 0 = 0 → (∀ k, |zp k| < g) →
      ∃ (V : Action (j + 1)) (ell out : ℝ),
        Functional.Step a j (fun k => (4 * u k.val, zp k)) V ∧ Jets (j + 1) V ell out ∧
        |T (j + 1) - out| ≤ A * e * memory (1 / 2) j 0 +
          L * e ^ 2 * ∑ k : Fin j, memory (3 / 4) j k.val * |T (k.val + 1) - zp k.succ| := by
    intro j hj zp hz₀ hzg
    let zin := criticalExtendPrefix zp
    have hzin (k : Fin (j + 1)) : zin k.val = zp k := by
      simp only [zin, criticalExtendPrefix, dite_eq_left k.isLt]
    have hzin₀ : zin 0 = 0 := (hzin 0).trans hz₀
    have hgP (k : ℕ) (hk : k ≤ j) : |zin k| < g := by
      simpa only [hzin ⟨k, Nat.lt_succ_of_le hk⟩] using hzg ⟨k, Nat.lt_succ_of_le hk⟩
    have huP (k : ℕ) (hk : k ≤ j) : |u k| ≤ e := hu k (hk.trans hj)
    have hJet : ∃ (V : Action (j + 1)) (ell out : ℝ),
        Functional.Step a j (fun k => (4 * u k.val, zin k.val)) V ∧ Jets (j + 1) V ell out := by
      cases j with
      | zero =>
        obtain ⟨V, ell, out, hS, hJ⟩ := HrealTop a (by rw [ha, abs_mul]; norm_num; linarith [huP 0 le_rfl])
        refine ⟨V, ell, out, ?_, hJ⟩
        convert hS using 1
        funext k
        have hk : k.val = 0 := by have := k.isLt; omega
        rw [hk, ← ha, hzin₀]
      | succ j =>
        let wp := criticalExtendPrefix (fun k : Fin (j + 2) => 4 * u k.val)
        have hwp (k : Fin (j + 2)) : wp k.val = 4 * u k.val := by
          simp only [wp, criticalExtendPrefix, dite_eq_left k.isLt]
        have hw (k : ℕ) : |wp k| ≤ 4 * e := by
          by_cases hk : k < j + 2
          · rw [show wp k = 4 * u k from hwp ⟨k, hk⟩, abs_mul, abs_of_pos (by norm_num : 0 < (4 : ℝ))]
            exact mul_le_mul_of_nonneg_left (huP k (by omega)) (by norm_num)
          · simp [wp, criticalExtendPrefix, hk, he.le]
        have hz (k : ℕ) : |zin k| ≤ 1 / 96 := by
          by_cases hk : k ≤ j + 1
          · exact (hgP k hk).le.trans (hg192.trans (by norm_num))
          · simp [zin, criticalExtendPrefix, show ¬ k < j + 2 by omega]
        obtain ⟨V, ell, out, hS, hJ⟩ := hNative a wp zin (4 * e) j (by positivity)
          (by linarith) (by linarith [huP 0 (Nat.zero_le _)]) ((hwp 0).trans ha.symm) hzin₀ hw hz
        exact ⟨V, ell, out, (by simpa only [hwp] using hS), hJ⟩
    obtain ⟨V, ell, out, hS, hJ⟩ := hJet
    let zout (k : ℕ) := if k = j + 1 then out else zin k
    have hzout₀ : zout 0 = 0 := by simpa [zout] using hzin₀
    have hzout (k : ℕ) (hk : k ≤ j) : zout k = zin k := by simp [zout, show k ≠ j + 1 by omega]
    have hOut : zout (j + 1) = out := by simp [zout]
    have hfeedback := ((Htaylor W s b P hs₂ i y cut hcut e he he₂ j u huP).2 zout hzout₀
      (fun k hk => (hzout k hk).symm ▸ hgP k hk)).2.2
    have hp : (fun k : Fin (j + 1) => (zout k.val : ℂ)) = fun k => (zin k.val : ℂ) := by
      funext k
      rw [hzout k.val (Nat.le_of_lt_succ k.isLt)]
    rw [hOut, hp] at hfeedback
    have hFixed :
        ‖criticalComplexPrefixScalar D j ((fun k => (t k.val : ℂ)), (fun k => (zin k.val : ℂ))) -
            (out : ℂ)‖ ≤ A * e * memory (1 / 2) j 0 := by
      cases j with
      | zero =>
        have h := (Htop W s b P hs₃ i y cut hcut e he.le he₃ u zin (huP 0 le_rfl) hzin₀
          V ell out (hau.symm ▸ hS) hJ).1
        have hm : memory (1 / 2) 0 0 = 1 := by simp [memory]
        rw [hm, mul_one]
        exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
      | succ j =>
        have h := (Hfixed W s b P hs₁ i y cut hcut e he he₁ (j + 1) (Nat.succ_pos _) u zin a
          ha huP hzin₀ (fun k hk => (hgP k hk).trans_le hgg₁) V ell out hS hJ).1
        have hm : 0 ≤ memory (1 / 2) (j + 1) 0 := by unfold memory; positivity
        exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le) hm)
    refine ⟨V, ell, out, ?_, hJ, ?_⟩
    · simpa only [hzin] using hS
    have h := hfeedback.trans (add_le_add hFixed le_rfl)
    rw [← Fin.sum_univ_eq_sum_range] at h
    have hpre (k : Fin j) : zout (k.val + 1) = zp k.succ :=
      (hzout (k.val + 1) (by have := k.isLt; omega)).trans (hzin k.succ)
    simpa only [hpre] using h
  obtain ⟨V, ell, z, hP, _, _⟩ := printedPrescribedPrefix_of_guardedStep a u T J
    he.le hg (hg192.trans (by norm_num)) hA hL.le hsmall hcontract ht hSteps
  exact ⟨V, ell, z, hP⟩

end TiltedIsing.Impl.Reference.GMT17Printed
