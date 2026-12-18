-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedAnalytic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceEarlierReadout
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceZeroRatioReadout
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Prescribed scalar-coordinate bounds on the common reference polydisc -/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

private theorem referenceExtend_update {j : ℕ} (z : Fin (j + 1) → ℂ)
    (k : Fin (j + 1)) (t : ℂ) :
    criticalExtendComplexPrefix (Function.update z k t) =
      Function.update (criticalExtendComplexPrefix z) k.val t := by
  funext h
  by_cases hj : h < j + 1
  · by_cases hh : h = k.val
    · subst h
      simp only [criticalExtendComplexPrefix, dite_eq_left k.isLt, Function.update_self]
    · have hne : (⟨h, hj⟩ : Fin (j + 1)) ≠ k := fun he => hh (congrArg Fin.val he)
      simp only [criticalExtendComplexPrefix, dite_eq_left hj, Function.update_of_ne hne,
        Function.update_of_ne hh]
  · have hh : h ≠ k.val := fun he => hj (he ▸ k.isLt)
    simp only [criticalExtendComplexPrefix, dite_eq_right hj, Function.update_of_ne hh]

set_option backward.isDefEq.respectTransparency false in
/-- Both prescribed ratio marks have a quadratic activity factor and
the reference decay rate, including the shell-zero coordinate.
The constant and activity threshold precede the chart and the marked prefix. -/
theorem coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ E : ℝ, 0 < e₀ ∧ 0 < E ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ j (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)),
          v ∈ ball 0 (4 * e) ×ˢ ball 0 C.ε₀ → ∀ k : Fin (j + 1),
            ‖fderiv ℂ (criticalComplexPrefixScalar D j) v (0, Pi.single k 1)‖ ≤
              (E * e ^ 2) * jetFlowDecay ^ (j - k.val) ∧
            ‖fderiv ℂ (coefficientRgPrescribedReferencePrefixBeta D j) v (0, Pi.single k 1)‖ ≤
              (E * e ^ 2) * jetFlowDecay ^ (j - k.val) := by
  obtain ⟨r, hr, hAna⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm
      (b := 1 / 96) (by norm_num) le_rfl
  obtain ⟨s, T, hs, hT, hterminal⟩ :=
    coefficientRgPrescribedReferenceMarks_le_of_analytic_and_shellControl C bounds hm
  obtain ⟨p, B, hp, hB, hearlier⟩ := coefficientRgReferenceEarlier_marks_le_of_shellControl C bounds hm
  obtain ⟨q, Z, hq, hZ, hroot⟩ := coefficientRgReferenceZeroRatio_marks_le_of_shellControl C bounds hm
  have hdec : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  let E := 16 * max T (max B Z / jetFlowDecay)
  refine ⟨min (r / 12) (min (s / 8) (min p q / 4)), E,
    lt_min (div_pos hr (by norm_num)) (lt_min (div_pos hs (by norm_num))
      (div_pos (lt_min hp hq) (by norm_num))),
    mul_pos (by norm_num) (hT.trans_le (le_max_left _ _)), ?_⟩
  intro D e he he₀ hlin hShell j v hv k
  let a := 4 * e
  have ha : 0 < a := by dsimp [a]; positivity
  have har : 3 * a ≤ r := by dsimp [a]; linarith [he₀.trans (min_le_left _ _)]
  have has : 2 * a ≤ s := by dsimp [a]; linarith [(he₀.trans (min_le_right _ _)).trans (min_le_left _ _)]
  have hapq : a ≤ min p q := by
    dsimp [a]
    linarith [(he₀.trans (min_le_right _ _)).trans (min_le_right _ _)]
  have hl₀ : ‖v.1‖ ≤ a := (mem_ball_zero_iff.mp hv.1).le
  have hz₀ : ‖v.2‖ ≤ C.ε₀ := (mem_ball_zero_iff.mp hv.2).le
  have hrad := @JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds
  have hz₁ := hz₀.trans hrad
  obtain ⟨hSa, hBa⟩ := hAna D (3 * a) (by positivity) har hlin hShell j
  by_cases hterm : k.val = j
  · have hS := (hterminal D j a ha has hlin (fun u hu i _ => hShell u hu i)
      _ (Or.inl rfl) hSa v hl₀ hz₁ k).2
    have hB := (hterminal D j a ha has hlin (fun u hu i _ => hShell u hu i)
      _ (Or.inr rfl) hBa v hl₀ hz₁ k).2
    simp only [hterm, Nat.sub_self, pow_zero, mul_one]
    have hh : T * a ^ 2 ≤ E * e ^ 2 := by
      rw [show T * a ^ 2 = (16 * T) * e ^ 2 by dsimp [a]; ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)) (sq_nonneg _)
    exact ⟨hS.trans hh, hB.trans hh⟩
  let n := j - (k.val + 1)
  have hj : k.val + 1 + n = j := by dsimp [n]; omega
  let l := criticalExtendComplexPrefix v.1
  let z := criticalExtendComplexPrefix v.2
  let z' (u : ℂ) := Function.update z k.val u
  have hL (i : ℕ) (hi : i ≤ j) : ‖l i‖ ≤ a := by
    simpa only [l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hi)] using
      (norm_le_pi_norm v.1 (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (j + 1))).trans hl₀
  have hzSmall (i : ℕ) : ‖z i‖ ≤ C.ε₀ := by
    by_cases hi : i < j + 1
    · simpa only [z, criticalExtendComplexPrefix, dite_eq_left hi] using
        (norm_le_pi_norm v.2 (⟨i, hi⟩ : Fin (j + 1))).trans hz₀
    · simpa only [z, criticalExtendComplexPrefix, dite_eq_right hi, norm_zero] using C.epsilon_pos.le
  have hS (u : ℂ) (hu : ‖u‖ < 1 / 96) (i : ℕ) :
      Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D (z' u) true i))
        C.κ (infraredScale D.shell i) C.c₁ C.cΓ) := by
    have heq : criticalComplexShells D (z' u) true i =
        criticalComplexShells D (fun _ => z' u i) true i := by
      funext w x
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [heq]
    apply hShell _ _ i
    by_cases hi : i = k.val
    · subst i
      simpa only [z', Function.update_self] using hu.le
    · simpa only [z', Function.update_of_ne hi] using
        ((hzSmall i).trans hrad).trans (by norm_num : (1 / 192 : ℝ) ≤ 1 / 96)
  let S (u : ℂ) := criticalComplexPrescribedScalar D l (z' u) j
  let B' (u : ℂ) := criticalComplexPrescribedReferenceBeta D l (z' u) j
  have ht : ‖v.2 k‖ ≤ 1 / 192 := (norm_le_pi_norm v.2 k).trans hz₁
  have hmark : ∃ dS dB : ℂ, HasDerivAt S dS (v.2 k) ∧ HasDerivAt B' dB (v.2 k) ∧
      ‖dS‖ ≤ max B Z * jetFlowDecay ^ n * a ^ 2 ∧
      ‖dB‖ ≤ max B Z * jetFlowDecay ^ n * a ^ 2 := by
    cases hk : k.val with
    | zero =>
      have hj' : 1 + n = j := by omega
      obtain ⟨dS, dB, hdS, hdB, hSd, hBd⟩ := hroot D l z n a ha.le
        (hapq.trans (min_le_right _ _)) hlin (fun i hi => hL i (hi.trans_eq hj'))
        (fun i _ _ => hzSmall i) (fun u hu i _ => by simpa only [z', hk] using hS u hu i)
        (v.2 k) ht
      refine ⟨dS, dB, ?_, ?_, ?_, ?_⟩
      · simpa only [S, z', hk, hj'] using hdS
      · simpa only [B', z', hk, hj'] using hdB
      · exact hSd.trans (by gcongr; exact le_max_right _ _)
      · exact hBd.trans (by gcongr; exact le_max_right _ _)
    | succ i =>
      have hj' : i + 2 + n = j := by omega
      obtain ⟨dS, dB, hdS, hdB, hSd, hBd⟩ := hearlier D l z i n a ha.le
        (hapq.trans (min_le_left _ _)) hlin (fun b hb => hL b (hb.trans_eq hj'))
        (fun b _ _ => hzSmall b) (fun u hu b _ => by simpa only [z', hk] using hS u hu b)
        (v.2 k) ht
      refine ⟨dS, dB, ?_, ?_, ?_, ?_⟩
      · simpa only [S, z', hk, hj'] using hdS
      · simpa only [B', z', hk, hj'] using hdB
      · exact hSd.trans (by gcongr; exact le_max_left _ _)
      · exact hBd.trans (by gcongr; exact le_max_left _ _)
  obtain ⟨dS, dB, hdS, hdB, hSd, hBd⟩ := hmark
  let path (u : ℂ) := (v.1, Function.update v.2 k u)
  have hp : HasDerivAt path (0, Pi.single k 1) (v.2 k) := by
    apply HasDerivAt.prodMk (hasDerivAt_const _ _)
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = k
    · subst i
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id' _
    · simp only [Function.update_of_ne hi, Pi.single_eq_of_ne hi]
      exact hasDerivAt_const _ _
  have hv' : v ∈ ball 0 (3 * a) ×ˢ ball 0 (1 / 96) :=
    ⟨mem_ball_zero_iff.mpr (hl₀.trans_lt (by linarith)), mem_ball_zero_iff.mpr (hz₁.trans_lt (by norm_num))⟩
  have hchain {f : ((Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) → ℂ}
      (hf : AnalyticAt ℂ f v) :
      HasDerivAt (f ∘ path) (fderiv ℂ f v (0, Pi.single k 1)) (v.2 k) := by
    have hpath : path (v.2 k) = v := by simp [path]
    have hf' : HasFDerivAt f (fderiv ℂ f v) (path (v.2 k)) := by
      rw [hpath]
      exact hf.differentiableAt.hasFDerivAt
    exact hf'.comp_hasDerivAt _ hp
  have heqS : criticalComplexPrefixScalar D j ∘ path = S := by
    funext u
    simp only [Function.comp_apply, criticalComplexPrefixScalar, path, S, l, z', z, referenceExtend_update]
  have heqB : coefficientRgPrescribedReferencePrefixBeta D j ∘ path = B' := by
    funext u
    simp only [Function.comp_apply, coefficientRgPrescribedReferencePrefixBeta, path, B', l, z', z,
      referenceExtend_update]
  have hFinal : max B Z * jetFlowDecay ^ n * a ^ 2 ≤ (E * e ^ 2) * jetFlowDecay ^ (j - k.val) := by
    rw [show j - k.val = n + 1 by omega, pow_succ]
    calc
      _ = ((16 * (max B Z / jetFlowDecay)) * e ^ 2) * (jetFlowDecay ^ n * jetFlowDecay) := by
        dsimp [a]
        field_simp [hdec.ne']
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)) (sq_nonneg _)) (by positivity)
  have hhS := hchain (hSa v hv')
  have hhB := hchain (hBa v hv')
  rw [heqS] at hhS
  rw [heqB] at hhB
  rw [hhS.unique hdS, hhB.unique hdB]
  exact ⟨hSd.trans hFinal, hBd.trans hFinal⟩

end TiltedIsing.Impl.RG
