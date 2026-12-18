-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgUniformReferenceSampler
public import TiltedIsing.Impl.RG.CoefficientRgUniformAbsorbedReferenceShell
import TiltedIsing.Impl.RG.CriticalFlowScalarJetStep
import TiltedIsing.Impl.RG.JetKernelSharpFlowBound
import TiltedIsing.Impl.RG.JetKernelSharpSmallness
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Scalar readouts on uniformly controlled reference prefixes -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG

/-- The shell control survives decreasing the spatial weight. The Gram
realization is independent of that weight. -/
theorem coefficientRgReferenceTreeControl_of_smallerWeight
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
    {κ κ' s c₁ cΓ : ℝ} (S : JetKernelTreeShellControl g κ s c₁ cΓ)
    (hκ' : 0 ≤ κ') (hκ : κ' ≤ κ) :
    Nonempty (JetKernelTreeShellControl g κ' s c₁ cΓ) := by
  have hmono (l m : JetLeg) (x : ℤ × ℤ) :
      ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x ≤
        ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ s x := by
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold jetKernelOneStepLineWeight
    gcongr
  have hsum (l m : JetLeg) : Summable
      (fun x => ‖g.value (l, x) (m, 0)‖ * jetKernelOneStepLineWeight κ' s x) :=
    (S.line_summable l m).of_nonneg_of_le
      (fun x => by unfold jetKernelOneStepLineWeight; positivity) (hmono l m)
  exact ⟨{ S with
    kappa_nonneg := hκ'
    line_summable := hsum
    line_bound := fun l m => ((hsum l m).tsum_le_tsum (hmono l m)
      (S.line_summable l m)).trans (S.line_bound l m) }⟩

/-- A finite reference prefix with the same line and Gram constants at
every shell has a quadratic scalar readout at its end. The degree
reserve, radius and scalar constant are chosen before the chart and
terminal shell. The scalar at the terminal shell is read before its
output normalization, so the assumed bounds end at that prefix
(§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgCanonicalReferencePrefix_scalar_le_of_shellControl
    (κ₀ c₁ cΓ : ℝ) (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ (D : AdaptedInfraredCutoffData)
      (l z : ℕ → ℝ) (j : ℕ) (e : ℝ), 0 ≤ e → e ≤ r →
      (∀ k ≤ j, |l k| ≤ e) →
      (∀ k ≤ j, |z k| ≤ 1 / 96) →
      (∀ k ≤ j, Nonempty (JetKernelTreeShellControl (criticalCanonicalReferencePairing D z k)
        κ₀ (infraredScale D.shell k) c₁ cΓ)) →
      |criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D l z j)| ≤
        K * e ^ 2 / ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ := by
  letI : JetSamplingKernel := coefficientRgReferenceSampler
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
  obtain ⟨CL, hCL, hscalar⟩ := criticalReferenceScalarReadout_le_of_oneStepEstimate κ hκ
  let r := min r₀ 1
  let K := CL * ρ⁻¹ ^ 2 * (4 * Cs * τ ^ 2 * F + 2 * ratio * (L + F) ^ 2)
  have hK : 0 < K := mul_pos (by positivity) (add_pos_of_nonneg_of_pos (by positivity) (by positivity))
  refine ⟨r, K, lt_min hr₀ zero_lt_one, hK, ?_⟩
  intro D l z j e he her hl hz hS
  let g := criticalCanonicalReferencePairing D z
  let G := jetKernelCanonicalIntegration g
  let H := criticalCanonicalReadoutHistory l z j
  let V₀ := JetKernel.zero D.shell.p
  let I := G.irrelevantFlow D.shell H V₀
  have hS' (k : ℕ) (hk : k ≤ j) :
      Nonempty (JetKernelTreeShellControl (g k) κ (infraredScale D.shell k) c₁ cΓ) := by
    obtain ⟨T⟩ := hS k hk
    exact coefficientRgReferenceTreeControl_of_smallerWeight T hκ.le (min_le_left _ _)
  have hζ (k : ℕ) : ‖H.normalization k - 1‖ ≤ 1 / 96 := by
    by_cases hk : k < j
    · simpa [H, criticalCanonicalReadoutHistory, criticalPureReferenceHistory, hk,
        Real.norm_eq_abs] using hz (k + 1) (Nat.succ_le_of_lt hk)
    · simp [H, criticalCanonicalReadoutHistory, hk]
  have hlocal (k : ℕ) (hk : k ≤ j) :
      (JetKernel.localize D.shell.p (infraredScale D.shell k)
        (H.localCoefficients k)).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal (L * e) := by
    have hs : 0 < infraredScale D.shell k := div_pos D.shell.dStar.property (by positivity)
    exact JetKernel.localize_normAt_le_of_coefficients_le D.shell.p κ ρ _ hs
      ⟨0, 0, (l k : ℂ)⟩ e he (fun _ => by simpa using he) (fun _ _ => by simpa using he)
      (by simpa [Real.norm_eq_abs] using hl k hk)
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
      letI := T.normedGroup
      letI := T.innerSpace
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
  have hread := hscalar D g j (I j) (l j : ℂ) ρ c₁ cΓ Cs 0 _ _
    (T.oneStepEstimate ρ 0 1 hρpos (by norm_num)) le_rfl (hreserve 1 (by simp))
    hρ hCs (by positivity) (by positivity) hVj hIj
    (G.irrelevantFlow_isIrrelevant D.shell H V₀ j) hratio.le hB
  have hout :
      criticalCanonicalReferenceUnrescaled D l z j = G.integration j (G.flowInput D.shell H V₀ j) := by
    unfold criticalCanonicalReferenceUnrescaled JetKernelIntegration.flowInput
    rw [coefficientRgReferenceSampler_flow D G H V₀ j]
  rw [hout]
  refine hread.trans (div_le_div_of_nonneg_right ?_ (norm_nonneg _))
  calc
    _ ≤ CL * ρ⁻¹ ^ 2 * (4 * Cs * τ ^ 2 * (F * e ^ 2) + 2 * ratio * ((L + F) * e) ^ 2) := by
      gcongr
    _ = K * e ^ 2 := by dsimp [K]; ring

end TiltedIsing.Impl.RG
