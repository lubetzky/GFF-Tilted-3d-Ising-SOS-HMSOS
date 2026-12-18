-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4LocalReplacementEnvelope
import Mathlib.Tactic

/-! # The combined Taylor directions at a prescribed local birth -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal

/-- The two prescribed Taylor directions carry at most four fields.
Their joined incoming norm pays the local variation and the ratio
variation multiplied by the ordinary quartic activity. -/
theorem KernelChart.item4_taylorLocalDirections_joined (D : KernelChart) (hD : D.loc = .taylor)
    (j : ℕ) (κ b : ℝ) (ζ q : ℂ) (v : JetFlowLocalVector × ℂ) (ε : ℝ)
    (hε : 0 ≤ ε) (hζ : ‖ζ‖ ≤ 2) (hq : ‖q‖ ≤ ε) :
    let s := infraredScale D.shell (j + 1)
    let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
      else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
    (∀ i n, 4 < n → ∀ a x, (K i).value n a x = 0) ∧
    (∑' i, wickJoinedNormAt (K i) κ b s) ≤
      ENNReal.ofReal ((6 * b ^ 2 + 5 * b ^ 4) * (‖v.1‖ + ε * ‖v.2‖)) := by
  intro s K
  have hs : 0 < s := div_pos D.shell.dStar.property (by positivity)
  let A := ‖v.1‖ + ε * ‖v.2‖
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hDg (i : Bool) (n : ℕ) (hn : 4 < n) (a : Fin n → JetLeg) (x : Fin n → Pt) :
      (K i).value n a x = 0 := by
    cases i
    · simp only [K, Bool.false_eq_true, ite_false, KernelChart.embed, hD]
      exact JetKernel.localize_value_eq_zero_of_four_lt _ _ _ _ hn _ _
    · have he : n ≠ 4 := by omega
      simp [K, jetLocalQuartic, JetKernel.onsite, he]
  have hNu w : ‖v.1.1 w‖ ≤ A :=
    (norm_le_pi_norm _ w).trans ((norm_fst_le _).trans (le_add_of_nonneg_right (by positivity)))
  have hSlope w a : ‖v.1.2.1 w a‖ ≤ A :=
    (norm_le_pi_norm _ a).trans ((norm_le_pi_norm _ w).trans ((norm_fst_le _).trans
      ((norm_snd_le _).trans (le_add_of_nonneg_right (by positivity)))))
  have hqv : ‖v.1.2.2‖ ≤ ‖v.1‖ := (norm_snd_le _).trans (norm_snd_le _)
  have hq' : ‖ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2‖ ≤ 4 * A := by
    refine (norm_add_le _ _).trans ?_
    simp only [norm_mul, norm_pow, Complex.norm_ofNat]
    have h₁ := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hζ 2) hqv (norm_nonneg _) (by norm_num)
    have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left hζ (by norm_num : 0 ≤ (2 : ℝ))) hq
      (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ) * 2)
    have h₂ := mul_le_mul_of_nonneg_right h₂ (norm_nonneg v.2)
    dsimp only [A]
    nlinarith only [h₁, h₂]
  have hF : wickJoinedNormAt (K false) κ b s ≤ ENNReal.ofReal ((6 * b ^ 2 + b ^ 4) * A) := by
    refine (wickJoinedNormAt_le_normAt_of_degree_le_four _ _ _ _ hs.le (hDg false)).trans ?_
    simp only [K, Bool.false_eq_true, ite_false, KernelChart.embed, hD]
    exact JetKernel.localize_normAt_le_of_coefficients_le _ _ _ _ hs _ A hA hNu hSlope
      (by simpa only [norm_zero] using hA)
  have hT : wickJoinedNormAt (K true) κ b s ≤ ENNReal.ofReal (4 * b ^ 4 * A) := by
    refine (wickJoinedNormAt_jetLocalQuartic_le _ _ κ b s hs).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have h := mul_le_mul_of_nonneg_left hq' (show 0 ≤ b ^ 4 by positivity)
    linarith only [h]
  refine ⟨hDg, ?_⟩
  rw [tsum_fintype, Fintype.sum_bool]
  refine (add_le_add hT hF).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

/-- A local Taylor replacement, its unary contraction and its branching
contractions all pay one marked activity, with the actual field divisor
and the initial occurrence enumeration. -/
theorem KernelChart.item4_taylorLocalBirth_pretrim_of_joined (D : KernelChart) (hD : D.loc = .taylor)
    {j : ℕ} (H : Hist (j + 1)) (R : KernelRoots D.p) (g : JetKernelOneStepPairingData D.p)
    (κ b c₁ cΓ x ε : ℝ) (hb : 1 ≤ b) (hκ : 0 ≤ κ) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (q : ℂ) (v : JetFlowLocalVector × ℂ) (hq : ‖q‖ ≤ ε) :
    let s := infraredScale D.shell (j + 1)
    let ζ := 1 + KernelChart.z H
    JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ →
    ‖ζ - 1‖ ≤ 1 / 96 → 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / b) ≤ 1 →
    (c₁ / cΓ) * x ≤ 1 →
    let U := D.taylorMarkInput H R
    (∑' i, wickJoinedNormAt (U.term i) κ b s) ≤ ENNReal.ofReal x →
    let K (i : Bool) := if i then jetLocalQuartic D.p (ζ ^ 2 * v.1.2.2 + 2 * ζ * q * v.2)
      else D.embed (j + 1) ⟨v.1.1, v.1.2.1, 0⟩
    let F (i : EndpointMarkStepIx U.Ix Bool) := (U.endpointMarkedContract g K i).normalize ζ
    let A := (6 * b ^ 2 + 5 * b ^ 4) * (‖v.1‖ + ε * ‖v.2‖)
    (∑' i, (wickJoinedReweight (F i) κ s).pretrimNorm κ b s) ≤ ENNReal.ofReal
      ((10 + 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2) * A) := by
  intro s ζ S hz hGram hsmall U hU K F A
  have hζn := norm_sub_norm_le (1 : ℂ) ζ
  rw [norm_one, norm_sub_rev] at hζn
  have hζlow : (1 / 2 : ℝ) ≤ ‖ζ‖ := by linarith only [hζn, hz]
  have hζhi : ‖ζ‖ ≤ 2 := by
    have h := norm_add_le (ζ - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith only [h, hz]
  have hζ : ζ ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hζlow)
  have hb' := zero_lt_one.trans_le hb
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  obtain ⟨hDeg, hK⟩ := D.item4_taylorLocalDirections_joined hD j κ b ζ q v ε hε hζhi hq
  let N (W : JetKernel D.p) := (wickJoinedReweight W κ s).pretrimNorm κ b s
  have hCarry : (∑' i, N ((K i).normalize ζ)) ≤ ENNReal.ofReal (8 * A) := by
    refine (ENNReal.tsum_le_tsum fun i => item4_normalize_joinedPretrim_le_of_degree_four
      (K i) hb' S.scale_pos ζ hζlow (hDeg i)).trans ?_
    rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by norm_num : 0 ≤ (8 : ℝ)), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hK _
  let V : KernelRoots D.p := ⟨Bool, K, fun _ => false⟩
  have hFin (i : Bool) : wickJoinedNormAt (K i) κ b s < ⊤ :=
    (ENNReal.le_tsum i).trans_lt (hK.trans_lt ENNReal.ofReal_lt_top)
  let L := 4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / b) ^ 2
  have hL : 0 ≤ L := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    have hn : 0 ≤ jetKernelOneStepSelfConstant := by linarith only [h]
    dsimp only [L]
    positivity
  have hSelf : (∑' a : JetKernelOneStepCanonicalSelfIndex × Bool,
      N ((JetKernel.oneStepCanonicalSelf g a.1 (K a.2)).normalize ζ)) ≤ ENNReal.ofReal (L * A) := by
    refine (V.self_joinedPretrimMass_of_joined S hκ hb' ζ hz hGram hFin).trans ?_
    rw [ENNReal.ofReal_mul hL]
    exact mul_le_mul_right hK _
  let B (a : SingleMarkBranchIx U.Ix Bool) :=
    N (((JetKernel.oneStepColorContraction g (a.1 + 2) a.2.1
      (singleMarkChildren U.term K a.2.2.1 a.2.2.2.1 a.2.2.2.2)).smul
      ((a.1 + 2).factorial : ℂ)⁻¹).normalize ζ)
  let weight (W : JetKernel D.p) := wickJoinedNormAt W κ b s
  have hBranch : (∑' a, B a) ≤ ENNReal.ofReal (2 * A) := by
    have hB : (∑' a, B a) ≤ ENNReal.ofReal (2 * (c₁ / cΓ) * x * A) := by
      apply singleMarkBranchSeries_le_of_tuple_mass U.term K weight (c₁ / cΓ) x A
        (div_nonneg S.line_pos.le S.gram_pos.le) hx hA hsmall hU hK B
      intro r slot mark siblings
      let f := singleMarkChildren U.term K slot mark siblings
      have hf i : wickJoinedNormAt (f i) κ b s < ⊤ := by
        refine Fin.succAboveCases slot ?_ (fun a => ?_) i
        · change wickJoinedNormAt (Fin.insertNth (α := fun _ => JetKernel D.p) slot (K mark) (fun l => U.term (siblings l)) slot) κ b s < ⊤
          rw [Fin.insertNth_apply_same]
          exact hFin mark
        · change wickJoinedNormAt
            (Fin.insertNth (α := fun _ => JetKernel D.p) slot (K mark) (fun l => U.term (siblings l)) (slot.succAbove a)) κ b s < ⊤
          rw [Fin.insertNth_apply_succAbove]
          exact (ENNReal.le_tsum (siblings a)).trans_lt (hU.trans_lt ENNReal.ofReal_lt_top)
      have h := wickJoined_canonical_branching_pretrim_estimate_of_finite S hb' hκ ζ
        (r := r + 1) (by omega) hζ hGram f hf
      simpa only [B, N, weight, f, show r + 2 - 1 = r + 1 by omega, one_div, inv_pow] using h
    exact hB.trans (ENNReal.ofReal_le_ofReal (by nlinarith only [mul_le_mul_of_nonneg_right hsmall hA]))
  change (∑' i, N (F i)) ≤ ENNReal.ofReal ((10 + L) * A)
  simp only [F, KernelRoots.endpointMarkedContract, Sum.elim_inl, Sum.elim_inr,
    ENNReal.summable.tsum_sum ENNReal.summable]
  refine (add_le_add hCarry (add_le_add hSelf hBranch)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact congrArg ENNReal.ofReal (by ring)

end TiltedIsing.Impl.RG.Packet3
