-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexHistory
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.CriticalFlowScalarJetStep
import TiltedIsing.Impl.RG.JetKernelSharpFlowBound
import TiltedIsing.Impl.RG.JetKernelSharpSmallness
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Uniform bounds on the sampled complex reference scalar -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- A finite complex reference prefix with the same line and Gram constants at
every shell has a quadratic scalar readout at its end. The degree
reserve, radius and scalar constant are chosen before the chart and
terminal shell. The scalar at the terminal shell is read before its
output normalization, so the assumed bounds end at that prefix
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgComplexReferencePrefix_scalar_le_of_shellControl
    (κ₀ c₁ cΓ : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (D : AdaptedInfraredCutoffData)
      (l z : ℕ → ℂ) (j : ℕ) (e : ℝ), 0 ≤ e → e ≤ r →
      (∀ k ≤ j, ‖l k‖ ≤ e) →
      (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
      (∀ k ≤ j, Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true k))
        κ₀ (infraredScale D.shell k) c₁ cΓ)) →
      let U := criticalComplexCanonicalUnrescaled D (criticalComplexPureHistory l)
        (JetKernel.zero D.shell.p) z true j
      ‖(U.localReadout (infraredScale D.shell (j + 1))).slope 0 0 /
        linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ≤
        K * e ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨c, hc, hstep⟩ := jetCanonicalIrrelevant_step
  let κ := min κ₀ c
  have hκ : 0 < κ := lt_min hκ₀ hc
  obtain ⟨cR, hcR, hstep⟩ := hstep κ hκ (min_le_right _ _)
  let q₀ : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let q : ℝ := (2 : ℝ) ^ (-(7 / 8 : ℝ))
  let Cs := jetKernelOneStepSelfConstant
  obtain ⟨ρ, hρ, hgap, hreserve⟩ := jetSharp_degree_reserve q₀ cR Cs cΓ q jetSharp_rate_gap
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  let τ := Real.sqrt cΓ / ρ
  let ratio := c₁ / cΓ
  have hratio : 0 < ratio := div_pos hc₁ hcΓ
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let L := 6 * ρ ^ 2 + ρ ^ 4
  let F := 4 * cR * ratio * L ^ 2 / (1 - q)
  have hL : 0 < L := by dsimp [L]; positivity
  have hF : 0 < F := by dsimp [F]; positivity
  have hCs : 0 ≤ Cs := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    exact zero_le_one.trans h
  obtain ⟨r₀, hr₀, hsmall⟩ := jetSharpScalar_smallness q₀ (4 * cR * Cs * τ ^ 2)
    (4 * cR * ratio) ratio L 0 q (by positivity) hratio.le le_rfl hgap
  obtain ⟨CL, hCL, hscalar⟩ := criticalReferenceComplexScalarReadout_le_of_oneStepEstimate κ hκ
  let r := min r₀ 1
  let K := CL * ρ⁻¹ ^ 2 * (4 * Cs * τ ^ 2 * F + 2 * ratio * (L + F) ^ 2)
  have hK : 0 < K := mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  refine ⟨r, K, lt_min hr₀ zero_lt_one, hK, ?_⟩
  intro D l z j e he her hl hz hS U
  let g k := sourceRGShellPairing D (criticalComplexShells D z true k)
  let G := jetKernelCanonicalIntegration g
  let H : JetKernelPrescribedHistory :=
    ⟨fun k => ⟨0, 0, l k⟩, fun k => if k < j then 1 + z (k + 1) else 1⟩
  let V₀ := JetKernel.zero D.shell.p
  let I := G.irrelevantFlow D.shell H V₀
  have hS' (k : ℕ) (hk : k ≤ j) :
      Nonempty (JetKernelTreeShellControl (g k) κ (infraredScale D.shell k) c₁ cΓ) := by
    obtain ⟨T⟩ := hS k hk
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le (min_le_left _ _)
  have hζ (k : ℕ) : ‖H.normalization k - 1‖ ≤ 1 / 96 := by
    by_cases hk : k < j
    · simpa [H, hk] using hz (k + 1) (Nat.succ_le_of_lt hk)
    · simp [H, hk]
  have hlocal (k : ℕ) (hk : k ≤ j) :
      (JetKernel.localize D.shell.p (infraredScale D.shell k)
        (H.localCoefficients k)).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal (L * e) := by
    have hs : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
    exact JetKernel.localize_normAt_le_of_coefficients_le D.shell.p κ ρ _ hs
      ⟨0, 0, l k⟩ e he (fun _ => by simpa using he) (fun _ _ => by simpa using he)
      (hl k hk)
  have hzero : I 0 = V₀ := by
    exact V₀.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
      (fun _ _ _ h => absurd rfl h) D.shell 0
  have hnum := hsmall e 0 he (her.trans (min_le_left _ _)) he
  have hbranch : ratio * (L * e + 0 + 4 * cR * ratio * (L * e) ^ 2 / (1 - q)) ≤ 1 := by
    simpa using hnum.2
  have hflow := jetCanonicalIrrelevant_bound_through_of_sharp_step g D.shell H V₀ j
    κ ρ q₀ cR Cs τ ratio (L * e) 0 q (by linarith) hratio.le (mul_nonneg hL.le he) le_rfl
    hq.le hq1 (by simpa using hnum.1) hbranch
    (show (I 0).normAt κ ρ (infraredScale D.shell 0) ≤ _ by
      rw [hzero, JetKernel.zero_normAt, ENNReal.ofReal_zero]) hlocal
    (by
      intro k hk i x hi hx hI hV hb
      obtain ⟨T⟩ := hS' k hk
      let _ := T.normedGroup
      let _ := T.innerSpace
      exact hstep D.shell.p T.gramSpace g D.shell H V₀ k ρ c₁ cΓ (1 / 96) i x
        hρpos hc₁ hcΓ hi hx (coefficientRgReferenceSampler_valid D (k + 1)) le_rfl
        (hζ k) (hreserve _ (hζ k))
        ⟨T.left, T.right, T.gram, T.left_bound, T.right_bound, T.line_summable, T.line_bound⟩
        hI hV hb)
  have hFform : 4 * cR * ratio * (L * e) ^ 2 / (1 - q) = F * e ^ 2 := by
    dsimp [F]
    ring
  have hIj : (I j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (F * e ^ 2) := by
    simpa only [mul_zero, zero_add, hFform] using hflow j (Nat.le_succ j)
  have hxe : L * e + F * e ^ 2 ≤ (L + F) * e := by
    have her' := her.trans (min_le_right r₀ 1)
    nlinarith [mul_nonneg (mul_nonneg hF.le he) (sub_nonneg.mpr her')]
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have hVj : (G.flowInput D.shell H V₀ j).normAt κ ρ (infraredScale D.shell j) ≤
      ENNReal.ofReal (L * e + F * e ^ 2) := by
    refine (JetKernel.add_normAt_le _ _ _ _ _ hs.le).trans ((add_le_add (hlocal j le_rfl) hIj).trans_eq ?_)
    exact (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  obtain ⟨T⟩ := hS' j le_rfl
  have hB : ratio * (L * e + F * e ^ 2) ≤ 1 := by
    simpa only [add_zero, hFform] using hbranch
  have hread := hscalar D g j (I j) (l j) ρ c₁ cΓ Cs 0 _ _
    (T.oneStepEstimate ρ 0 1 hρpos (by norm_num)) le_rfl (hreserve 1 (by simp))
    hρ hCs (by positivity) (by positivity) hVj hIj
    (G.irrelevantFlow_isIrrelevant D.shell H V₀ j) hratio.le hB
  have hout : U = G.integration j (G.flowInput D.shell H V₀ j) := by
    have hHlocal : (fun k => (⟨fun w => ((criticalComplexPureHistory l).q k).1 w / 2,
        ((criticalComplexPureHistory l).q k).2, (criticalComplexPureHistory l).lambda k⟩ :
        JetLocalCoefficients)) = H.localCoefficients := by
      funext k
      simp [H, criticalComplexPureHistory, Pi.zero_def]
    unfold U criticalComplexCanonicalUnrescaled JetKernelIntegration.flowInput
    rw [hHlocal]
    exact congrArg (fun K => G.integration j
      ((JetKernel.localize D.shell.p (infraredScale D.shell j) (H.localCoefficients j)).add K))
      (coefficientRgReferenceSampler_flow D G H V₀ j).symm
  rw [hout]
  have heq : G.flowInput D.shell H V₀ j =
      (JetKernel.localize D.shell.p (infraredScale D.shell j) ⟨0, 0, l j⟩).add (I j) := rfl
  rw [heq]
  simp only [neg_div, norm_neg] at hread
  refine hread.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ CL * ρ⁻¹ ^ 2 * (4 * Cs * τ ^ 2 * (F * e ^ 2) + 2 * ratio * ((L + F) * e) ^ 2) := by
      gcongr
    _ = K * e ^ 2 := by dsimp [K]; ring

/-- Quadratic smallness of the sampled complex scalar recursion follows
on an entire history ball from the physical reference-shell estimates.
Only shells through the current scale enter each induction step
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgComplexScalarHistory_small_of_referenceShells
    {ι : Type*} (D : ι → AdaptedInfraredCutoffData) {a κ c₁ cΓ m : ℝ}
    (ha : 0 < a) (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hm : 0 < m)
    (hden : ∀ i, m ≤ ‖linearDispersion (D i).shell 0 (jetMomentumBasis 0)‖)
    (hshell : ∀ i (z : ℕ → ℂ), (∀ k, ‖z k‖ ≤ a) →
      ∀ j, SourceRGShellBounds (D i) j κ c₁ cΓ (criticalComplexShells (D i) z true j)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (i : ι) (l : ℕ → ℂ) (e : ℝ),
      0 ≤ e → e ≤ r → (∀ k, ‖l k‖ ≤ e) →
      ∀ j, ‖criticalComplexScalarHistory (D i) l j‖ ≤ C * e ^ 2 := by
  obtain ⟨r₀, K, hr₀, hK, hprefix⟩ :=
    coefficientRgComplexReferencePrefix_scalar_le_of_shellControl κ c₁ cΓ hκ hc₁ hcΓ
  let C := K / m
  let b := min a (1 / 96 : ℝ)
  let r := min r₀ (Real.sqrt (b / C))
  have hC : 0 < C := div_pos hK hm
  have hb : 0 < b := lt_min ha (by norm_num)
  refine ⟨r, C, lt_min hr₀ (Real.sqrt_pos.mpr (div_pos hb hC)), hC, ?_⟩
  intro i l e he her hl j
  have hsmall : C * e ^ 2 ≤ b := by
    have hs := pow_le_pow_left₀ he (her.trans (min_le_right _ _ : r ≤ _)) 2
    rw [Real.sq_sqrt (div_nonneg hb.le hC.le)] at hs
    exact (mul_le_mul_of_nonneg_left hs hC.le).trans_eq (by field_simp)
  let z := criticalComplexScalarHistory (D i) l
  change ‖z j‖ ≤ C * e ^ 2
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero =>
      simp only [z, criticalComplexScalarHistory, norm_zero]
      positivity
    | succ j =>
      let z₀ (k : ℕ) : ℂ := if k ≤ j then z k else 0
      have hinit (k : ℕ) (hk : k ≤ j) : z k = z₀ k := by simp [z₀, hk]
      have hz (k : ℕ) (hk : k ≤ j) : ‖z₀ k‖ ≤ b :=
        (by simpa only [z₀, ite_eq_left hk] using ih k (Nat.lt_succ_of_le hk) :
          ‖z₀ k‖ ≤ C * e ^ 2).trans hsmall
      have hzball (k : ℕ) : ‖z₀ k‖ ≤ a := by
        by_cases hk : k ≤ j
        · exact (hz k hk).trans (min_le_left _ _)
        · simpa [z₀, hk] using ha.le
      have h := hprefix (D i) l z₀ j e he (her.trans (min_le_left _ _)) (fun k _ => hl k)
        (fun k hk => (hz k hk).trans (min_le_right _ _))
        (fun k _ => (hshell i z₀ hzball k).1.2)
      have hread := criticalComplexCanonicalUnrescaled_congr_prefix (D i)
        (criticalComplexPureHistory l) (JetKernel.zero (D i).shell.p) true j hinit
      change ‖criticalComplexScalarHistory (D i) l (j + 1)‖ ≤ _
      rw [criticalComplexScalarHistory_step, hread]
      exact h.trans (by
        change _ ≤ K / m * e ^ 2
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_left (by positivity) hm (hden i))

end TiltedIsing.Impl.RG
