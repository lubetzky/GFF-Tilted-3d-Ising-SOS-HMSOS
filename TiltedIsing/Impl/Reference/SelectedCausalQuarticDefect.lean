-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.QuarticRestartDefect
public import TiltedIsing.Impl.Reference.C3QuarticRestartRatioVariation
public import TiltedIsing.Impl.Reference.ReceivingInteraction
public import TiltedIsing.Impl.Reference.C3SelectedFamily
public import TiltedIsing.Impl.Reference.C3QuarticLimit
import all TiltedIsing.Impl.Reference.C3QuarticRestartCausalMemory
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import Mathlib.Tactic

/-! # Recomputed reference ratios on the selected quartic prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51

private theorem quartic_halfRate_of_guardedEndpointForcing_of_shellControl
    (C : JetFlowConstants) (hCalc : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e η : ℝ, 0 < e ∧ 0 < η ∧
      ∀ (D : AdaptedInfraredCutoffData),
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1/96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ (q z : ℕ → ℂ) (g : ℂ) (J : ℕ) (F : ℝ),
          let σ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
          let τ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
          0 ≤ F → (∀ k ≤ J, ‖q k‖ ≤ e) → (∀ k ≤ J, ‖z k‖ ≤ η) →
          ‖z 0‖ ≤ F * ‖g‖ →
          (∀ j ≤ J,
            ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤
              F * ‖g‖ * σ^j ∧
            ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j
              (fun k => q k, fun k => z k)‖ ≤ F * ‖g‖ * σ^j) →
          ‖(q (J+1) - q J) - coefficientRgComplexReferencePrefixBeta D J (fun k => q k.val)‖ ≤
            (F * (1 + τ/σ)) * ‖g‖ * τ^J := by
  obtain ⟨r, K, hr, hK, hVariation⟩ :=
    packet7C3Restart_normalizedRatioVariation_of_shellControl C hCalc hm
  let η := min (C.ε₀ / 2) (1/96)
  have hη : 0 < η := lt_min (half_pos C.epsilon_pos) (by norm_num)
  have hηC : η < C.ε₀ := (min_le_left _ _).trans_lt (half_lt_self C.epsilon_pos)
  obtain ⟨rA, A, hrA, _, hCausal⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C hCalc hm hη (min_le_right _ _)
  let σ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let τ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hστ : σ < τ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hGap : 0 < 1 - σ/τ := sub_pos.mpr ((div_lt_one hτ).mpr hστ)
  let B := τ * (1 - σ/τ) / (2*K)
  have hB : 0 < B := by dsimp [B]; positivity
  let e := min r (min rA (Real.sqrt B))
  have he : 0 < e := lt_min hr (lt_min hrA (Real.sqrt_pos.mpr hB))
  refine ⟨e, η, he, hη, ?_⟩
  intro D hlin hTree q z g J F σ' τ' hF hq hz hzero hSeed
  have heSq : e^2 ≤ B := (pow_le_pow_left₀ he.le
    ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq (Real.sq_sqrt hB.le)
  have hFeedback : K * e^2 * (1-σ/τ)⁻¹ ≤ τ/2 := by
    calc
      _ ≤ K * B * (1-σ/τ)⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left heSq hK.le) (inv_nonneg.mpr hGap.le)
      _ = τ/2 := by
        dsimp only [B]
        field_simp [hK.ne', hGap.ne']
  let p (n : ℕ) : ℂ := if n ≤ J then q n else 0
  have hp n : ‖p n‖ ≤ e := by
    by_cases hn : n ≤ J
    · simpa only [p, ite_eq_left hn] using hq n hn
    · simpa only [p, ite_eq_right hn, norm_zero] using he.le
  have hRatio k (hk : k ≤ J) : ‖criticalComplexScalarHistory D q k‖ < η := by
    have hEq (n : ℕ) (hn : n ≤ J) : q n = p n := (ite_eq_left hn).symm
    rw [causalScalar_congr_quartic_prefix D J hEq k (by omega)]
    exact (hCausal D p e he.le ((min_le_right _ _).trans (min_le_left _ _)) hlin hp
      (fun u hu => hTree u (hu.trans (min_le_right _ _))) k).2
  refine packet7C3Restart_halfRate_of_threeQuarterForcing D q z J g hF (by positivity : 0 ≤ K * e^2)
    hFeedback hzero hSeed ?_
  intro j hj u v X
  let l : Fin (j+1) → ℂ := fun k => q k.val
  have hIdx (k : Fin (j+1)) : k.val ≤ J := (Nat.le_of_lt_succ k.isLt).trans hj
  have hl : ‖l‖ < 4*e := ((pi_norm_le_iff_of_nonneg he.le).2
    (fun k => hq k.val (hIdx k))).trans_lt (by linarith)
  have hu : ‖u‖ < C.ε₀ :=
    ((pi_norm_le_iff_of_nonneg hη.le).2 (fun k => hz k.val (hIdx k))).trans_lt hηC
  have hv : ‖v‖ < C.ε₀ :=
    ((pi_norm_le_iff_of_nonneg hη.le).2 (fun k => (hRatio k.val (hIdx k)).le)).trans_lt hηC
  have hD : jetFlowDecay ≤ σ := by
    unfold jetFlowDecay σ
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hx : K * e^2 * (∑ k : Fin (j+1), jetFlowDecay^(j-k.val) * ‖v k - u k‖) ≤ X := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro k _
    rw [norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold jetFlowDecay; positivity) hD _)
      (norm_nonneg _)
  obtain ⟨hS', hB'⟩ := hVariation D e he (min_le_left _ _) hlin hTree j l u v hl hu hv
  constructor
  · calc
      _ = ‖criticalComplexPrefixScalar D j (l, v) - criticalComplexPrefixScalar D j (l, u)‖ :=
        norm_sub_rev _ _
      _ ≤ _ := hS'.trans hx
  · calc
      _ = ‖coefficientRgPrescribedReferencePrefixBeta D j (l, v) -
          coefficientRgPrescribedReferencePrefixBeta D j (l, u)‖ := norm_sub_rev _ _
      _ ≤ _ := hB'.trans hx

/-- On the selected charts, the common-history endpoint estimates imply
the half-rate quartic defect against the reference with causal ratios.
The quartic and native ratio ceilings are selected before the member. -/
theorem selectedNativeQuartic_halfRate_of_guardedEndpointForcing
    (support : ℝ) (hsupport : 0 < support) :
    ∃ S e η : ℝ, 0 < S ∧ 0 < e ∧ 0 < η ∧
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℂ) (J : ℕ) (F : ℝ),
          let D := packet7C3SelectedChart P i
          let q (k : ℕ) := packet7C3ComplexQuartic D k g
          let z := nativeStepRatio D g
          let σ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
          let τ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
          0 ≤ F → (∀ k ≤ J, ‖q k‖ ≤ e) → (∀ k ≤ J, ‖z k‖ ≤ η) →
          ‖z 0‖ ≤ F * ‖g‖ →
          (∀ j ≤ J,
            ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤
              F * ‖g‖ * σ^j ∧
            ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j
              (fun k => q k, fun k => z k)‖ ≤ F * ‖g‖ * σ^j) →
          ‖(q (J+1) - q J) - coefficientRgComplexReferencePrefixBeta D J (fun k => q k.val)‖ ≤
            (F * (1 + τ/σ)) * ‖g‖ * τ^J := by
  obtain ⟨S, m, C, hS, hm, hCalc, hShell⟩ :=
    physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨e, η, he, hη, hDefect⟩ := quartic_halfRate_of_guardedEndpointForcing_of_shellControl C hCalc hm
  refine ⟨S, e, η, hS, he, hη, ?_⟩
  intro W b s P hs i g J F D q z σ τ
  obtain ⟨hlin, hControl⟩ := hShell W s b P hs i.1 i.2
  exact hDefect D hlin (fun u hu k => (hControl (fun _ => u) k hu).1.2) q z g J F

end TiltedIsing.Impl.Reference.Packet7R1
