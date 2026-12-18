-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowComplexShellInterpolation
public import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesSourcePropagatorMemory
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelSharpFlowBound
import TiltedIsing.Impl.RG.JetKernelSharpReserve
import TiltedIsing.Impl.RG.JetKernelSharpSmallness
import TiltedIsing.Impl.RG.JetKernelTrimLocal
import Mathlib.Tactic

/-! # Incoming kernels along the sampled curvature comparison -/

public section

namespace TiltedIsing.Impl.RG

open scoped ENNReal

/-- A pure quartic prefix with prescribed field ratios has an incoming
sampled interaction of size `K * e`, uniformly in its length. The shell
pairings may vary independently. This is the incoming-kernel bound used
when replacing a single propagator in the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]. -/
theorem coefficientRgSampledQuarticInput_normAt_le_of_shellControl
    {κ₀ c₁ Γ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hΓ : 0 < Γ) :
    ∃ κ ρ r K : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ ρ ∧ 0 < r ∧ 0 < K ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * Γ) / ρ) ≤ 1) ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j : ℕ)
        (g : ℕ → JetKernelOneStepPairingData D.shell.p) (e : ℝ),
        0 ≤ e → e ≤ r → (∀ k ≤ j, ‖l k‖ ≤ e) →
        (∀ k ≤ j, ‖z k‖ ≤ 1 / 96) →
        (∀ k < j, Nonempty (JetKernelTreeShellControl (g k) κ₀
          (infraredScale D.shell k) c₁ Γ)) →
        letI : JetSamplingKernel := jetF54SamplingKernel D
        ((jetKernelCanonicalIntegration g).flowInput D.shell (criticalComplexCurvatureHistory l z j)
          (JetKernel.zero D.shell.p) j).normAt κ ρ (infraredScale D.shell j) ≤ ENNReal.ofReal (K * e) := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨c, hc, hstep⟩ := jetCanonicalIrrelevant_step
  let κ := min κ₀ c
  have hκ : 0 < κ := lt_min hκ₀ hc
  let q₀ : ℝ := (2 : ℝ) ^ (-(15 / 16 : ℝ))
  let q : ℝ := (2 : ℝ) ^ (-(7 / 8 : ℝ))
  let Cs := jetKernelOneStepSelfConstant
  obtain ⟨cR, hcR, hstep⟩ := hstep κ hκ (min_le_right _ _)
  obtain ⟨ρ, hρ, hgap₂, hreserve₂⟩ := jetSharp_degree_reserve q₀ cR Cs (2 * Γ) q jetSharp_rate_gap
  have hCs : 0 ≤ Cs := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    dsimp only [Cs]
    linarith
  have hρpos := zero_lt_one.trans_le hρ
  have hsqrt : Real.sqrt Γ / ρ ≤ Real.sqrt (2 * Γ) / ρ :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) hρpos.le
  have hgap : q₀ + 4 * cR * Cs * (Real.sqrt Γ / ρ) ^ 2 < q := by
    refine lt_of_le_of_lt ?_ hgap₂
    gcongr
  have hreserve (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) :
      (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt Γ / ρ) ≤ 1 := by
    linarith [hreserve₂ ζ hζ]
  let τ := Real.sqrt Γ / ρ
  let ratio := c₁ / Γ
  let L := 6 * ρ ^ 2 + ρ ^ 4
  let F := 4 * cR * ratio * L ^ 2 / (1 - q)
  have hL : 0 < L := by dsimp [L]; positivity
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hF : 0 ≤ F := div_nonneg (by dsimp [ratio]; positivity) (sub_nonneg.mpr hq1.le)
  have hratio : 0 ≤ ratio := div_nonneg hc₁.le hΓ.le
  obtain ⟨r, hr, hsmall⟩ := jetSharpScalar_smallness q₀ (4 * cR * Cs * τ ^ 2)
    (4 * cR * ratio) ratio L 0 q (by positivity) hratio le_rfl hgap
  refine ⟨κ, ρ, min r 1, L + F, hκ, min_le_left _ _, hρ, lt_min hr zero_lt_one,
    add_pos_of_pos_of_nonneg hL hF, hreserve₂, ?_⟩
  intro D l z j g e he her hl hz hS
  let G := jetKernelCanonicalIntegration g
  let H := criticalComplexCurvatureHistory l z j
  let V := JetKernel.zero D.shell.p
  let s := infraredScale D.shell
  have hs (k : ℕ) : 0 < s k := div_pos D.shell.dStar.property (by positivity)
  have hlocal (k : ℕ) (hk : k ≤ j) :
      (JetKernel.localize D.shell.p (s k) (H.localCoefficients k)).normAt κ ρ (s k) ≤
        ENNReal.ofReal (L * e) := by
    have hcoeff : H.localCoefficients k = ⟨0, 0, l k⟩ := by
      simp [H, criticalComplexCurvatureHistory, criticalComplexPureHistory, Pi.zero_def]
    rw [hcoeff]
    exact JetKernel.localize_normAt_le_of_coefficients_le D.shell.p κ ρ _ (hs k)
      ⟨0, 0, l k⟩ e he (fun _ => by simpa using he) (fun _ _ => by simpa using he) (hl k hk)
  have hzero : G.irrelevantFlow D.shell H V 0 = V :=
    V.trim_eq_zero_of_onsite_quadratic_zeroJets (fun _ _ _ _ => rfl)
      (fun _ _ _ h => absurd rfl h) D.shell 0
  have hI : (G.irrelevantFlow D.shell H V j).normAt κ ρ (s j) ≤ ENNReal.ofReal (F * e ^ 2) := by
    cases j with
    | zero =>
      rw [hzero, JetKernel.zero_normAt]
      exact zero_le
    | succ n =>
      have hnum := hsmall e 0 he (her.trans (min_le_left _ _)) he
      obtain ⟨habsorb, hbranch⟩ := hnum
      have hinit : (G.irrelevantFlow D.shell H V 0).normAt κ ρ (s 0) ≤ ENNReal.ofReal 0 := by
        rw [hzero, JetKernel.zero_normAt, ENNReal.ofReal_zero]
      have hflow := jetCanonicalIrrelevant_bound_through_of_sharp_step g D.shell H V n
        κ ρ q₀ cR Cs τ ratio (L * e) 0 q (by linarith) hratio (mul_nonneg hL.le he) le_rfl
        hq.le hq1 (by simpa using habsorb) (by simpa using hbranch) hinit
        (fun k hk => hlocal k (hk.trans (Nat.le_succ _))) (by
          intro k hk i x hi hx hIr hV hb
          have hkn := Nat.lt_succ_of_le hk
          obtain ⟨S⟩ := hS k hkn
          obtain ⟨T⟩ := coefficientRgReferenceTreeControl_of_smallerWeight S hκ.le (min_le_left _ _)
          let _ := T.normedGroup
          let _ := T.innerSpace
          have hζ : ‖H.normalization k - 1‖ ≤ 1 / 96 := by
            change ‖(if k < n + 1 then 1 + z (k + 1) else 1) - 1‖ ≤ 1 / 96
            rw [ite_eq_left hkn, add_sub_cancel_left]
            exact hz (k + 1) (Nat.succ_le_of_lt hkn)
          exact hstep D.shell.p T.gramSpace g D.shell H V k ρ c₁ Γ (1 / 96) i x
            (zero_lt_one.trans_le hρ) hc₁ hΓ hi hx (coefficientRgReferenceSampler_valid D (k + 1))
            le_rfl hζ (hreserve _ hζ)
            ⟨T.left, T.right, T.gram, T.left_bound, T.right_bound, T.line_summable, T.line_bound⟩
            hIr hV hb)
      have hFform : 4 * cR * ratio * (L * e) ^ 2 / (1 - q) = F * e ^ 2 := by dsimp [F]; ring
      simpa only [mul_zero, zero_add, hFform] using hflow (n + 1) le_rfl
  have he₁ : e ≤ 1 := her.trans (min_le_right _ _)
  have hFe : F * e ^ 2 ≤ F * e :=
    mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he (sub_nonneg.mpr he₁)]) hF
  change ((JetKernel.localize D.shell.p (s j) (H.localCoefficients j)).add
    (@JetKernelIntegration.irrelevantFlow (jetF54SamplingKernel D) _ G D.shell H V j)).normAt
      κ ρ (s j) ≤ _
  rw [← coefficientRgReferenceSampler_flow D G H V j]
  refine (JetKernel.add_normAt_le _ _ κ ρ _ (hs j).le).trans
    ((add_le_add (hlocal j le_rfl) hI).trans ?_)
  rw [← ENNReal.ofReal_add (mul_nonneg hL.le he) (mul_nonneg hF (sq_nonneg e))]
  apply ENNReal.ofReal_le_ofReal
  change L * e + F * e ^ 2 ≤ (L + F) * e
  rw [add_mul L F e]
  exact add_le_add le_rfl hFe

/-- On the actual complex curvature path, the entering kernel uses
the full shells strictly below the marked scale. The reference suffix
and the interpolation parameter do not enter its norm estimate
(the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]). -/
theorem coefficientRgCurvaturePathInput_normAt_le_of_shellBounds
    {κ₀ c₁ Γ : ℝ} (hκ₀ : 0 < κ₀) (hc₁ : 0 < c₁) (hΓ : 0 < Γ) :
    ∃ κ ρ r K : ℝ, 0 < κ ∧ κ ≤ κ₀ ∧ 1 ≤ ρ ∧ 0 < r ∧ 0 < K ∧
      (∀ ζ : ℂ, ‖ζ - 1‖ ≤ 1 / 96 →
        (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt (2 * Γ) / ρ) ≤ 1) ∧
      ∀ (D : AdaptedInfraredCutoffData) (l z : ℕ → ℂ) (j k : ℕ) (t : ℂ) (e : ℝ),
        k ≤ j → 0 ≤ e → e ≤ r → (∀ i ≤ k, ‖l i‖ ≤ e) →
        (∀ i ≤ k, ‖z i‖ ≤ 1 / 96) →
        (∀ i < k, SourceRGShellBounds D i κ₀ c₁ Γ (criticalComplexShells D z false i)) →
        letI : JetSamplingKernel := jetF54SamplingKernel D
        let ref i := sourceRGShellPairing D (criticalComplexShells D z true i)
        let full i := sourceRGShellPairing D (criticalComplexShells D z false i)
        let g i := if i < k then full i else if i = k then jetPropagatorMarkConvex (ref i) (full i) t else ref i
        ((jetKernelCanonicalIntegration g).flowInput D.shell (criticalComplexCurvatureHistory l z j)
          (JetKernel.zero D.shell.p) k).normAt κ ρ (infraredScale D.shell k) ≤ ENNReal.ofReal (K * e) := by
  obtain ⟨κ, ρ, r, K, hκ, hκ₀', hρ, hr, hK, hreserve, hbound⟩ :=
    coefficientRgSampledQuarticInput_normAt_le_of_shellControl hκ₀ hc₁ hΓ
  refine ⟨κ, ρ, r, K, hκ, hκ₀', hρ, hr, hK, hreserve, ?_⟩
  intro D l z j k t e hk he her hl hz hShell ref full g
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let V := JetKernel.zero D.shell.p
  have hh := canonicalIrrelevantFlow_congr_prefix D.shell V k (g := g) (g' := full)
    (H := criticalComplexCurvatureHistory l z j) (H' := criticalComplexCurvatureHistory l z k)
    (fun i hi => ite_eq_left hi) (fun _ _ => rfl) (fun i hi => by
      simp [criticalComplexCurvatureHistory, hi, hi.trans_le hk])
  have hin : (jetKernelCanonicalIntegration g).flowInput D.shell (criticalComplexCurvatureHistory l z j) V k =
      (jetKernelCanonicalIntegration full).flowInput D.shell (criticalComplexCurvatureHistory l z k) V k := by
    unfold JetKernelIntegration.flowInput
    rw [hh]
    rfl
  rw [hin]
  exact hbound D l z k full e he her hl hz (fun i hi => (hShell i hi).1.2)

end TiltedIsing.Impl.RG
