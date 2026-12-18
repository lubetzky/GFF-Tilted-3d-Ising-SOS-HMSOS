-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPrescribedCausalDefect
import TiltedIsing.Impl.Reference.QuarticPrefixBootstrap
public import TiltedIsing.Impl.Reference.C3QuarticFlatGate
import TiltedIsing.Impl.Reference.GMT17PrintedComparison

/-! # A uniform quartic cap from signed endpoint forcing on a prefix -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Weak51

/-- The guarded signed forcing and flat-prefix beta bound yield a
running quartic cap linear in the bare coupling. The same constants
apply up to every supplied finite stopping index. -/
theorem selectedPrescribedQuartic_cap_of_guardedForcing_and_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (A F Cflat rFlat : ℝ) (hA : 0 ≤ A) (hF : 0 ≤ F) (hFlat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) :
    ∃ ε η d K : ℝ, 0 < ε ∧ ε < rFlat ∧ 0 < η ∧ 0 < d ∧ 0 ≤ K ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b)
        (q z : ℕ → ℂ) (g : ℂ) (J : ℕ),
        let D := packet7C3SelectedChart P i
        let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
        let τ := (2 : ℝ) ^ (-(1/2 : ℝ))
        ‖g‖ < d → ‖q 0‖ ≤ A*‖g‖ → ‖z 0‖ ≤ F*‖g‖ →
        (∀ k < J, ‖z k‖ ≤ η) →
        (∀ j < J, (∀ k ≤ j, ‖q k‖ ≤ ε) →
          ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤
            F*‖g‖*σ^j ∧
          ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j
            (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*σ^j) →
        (∀ j < J, (∀ k ≤ j, ‖q k‖ ≤ ε) →
          ‖coefficientRgComplexReferencePrefixBeta D j (fun _ => q j)‖ ≤ Cflat*‖q j‖^2*τ^j) →
        ∀ j ≤ J, ‖q j‖ ≤ K*‖g‖ := by
  obtain ⟨e,η,he,hη,hHalfRate⟩ := selectedPrescribedQuartic_halfRate_of_guardedEndpointForcing P
  obtain ⟨r,L,hr,hL,hIncrement⟩ := selectedPrescribedQuartic_prefixIncrement_of_flatBeta_and_halfRateDefect P
  let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
  let τ := (2 : ℝ) ^ (-(1/2 : ℝ))
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by norm_num) _
  have hτ : 0 < τ := Real.rpow_pos_of_pos (by norm_num) _
  have hστ : σ < τ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hτ₁ : τ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let F' := F * (1 + τ/σ)
  have hF' : 0 ≤ F' := mul_nonneg hF (by positivity)
  let C := max (F'+Cflat) L
  have hC : 0 ≤ C := hL.trans (le_max_right _ _)
  let M := (1-τ)⁻¹ + (1-σ/τ)⁻¹
  have hM : 0 ≤ M := add_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hτ₁.le))
    (inv_nonneg.mpr (sub_nonneg.mpr (div_le_one_of_le₀ hστ.le hτ.le)))
  have hden : 0 < 2*(1+C*M) := by positivity
  let ε := min (min e (min r (rFlat/2))) (min 1 (2*(1+C*M))⁻¹)
  have hε : 0 < ε := lt_min (lt_min he (lt_min hr (half_pos hrFlat)))
    (lt_min one_pos (inv_pos.mpr hden))
  have hεe : ε ≤ e := (min_le_left ..).trans (min_le_left ..)
  have hεmin : ε ≤ min r (rFlat/2) := (min_le_left ..).trans (min_le_right ..)
  have hεr : ε ≤ r := hεmin.trans (min_le_left ..)
  have hεFlat : ε < rFlat := (hεmin.trans (min_le_right ..)).trans_lt (half_lt_self hrFlat)
  have hε₁ : ε ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hNumer : ε*(2*(1+C*M)) ≤ 1 :=
    (le_div_iff₀ hden).mp (by
      rw [one_div]
      exact (min_le_right ..).trans (min_le_right ..))
  have hFeedback : C*ε*M ≤ 1/2 := by nlinarith only [hNumer, hε.le]
  let K := A + 2*C*(1+A)/(1-τ)
  have hK : 0 ≤ K := add_nonneg hA (div_nonneg (by positivity) (sub_nonneg.mpr hτ₁.le))
  let d := ε/(1+K)
  have hd : 0 < d := div_pos hε (by positivity)
  refine ⟨ε,η,d,K,hε,hεFlat,hη,hd,hK,?_⟩
  intro i q z g J D σ' τ' hg hq₀ hz₀ hz hForcing hConstant
  have hCap : A + 2*C*(1+ε*A)/(1-τ) ≤ K := by
    dsimp only [K]
    refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (sub_nonneg.mpr hτ₁.le))
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left hA hε₁)) (by positivity)
  have hSmall : (A + 2*C*(1+ε*A)/(1-τ)) * ‖g‖ ≤ ε := by
    have h := (lt_div_iff₀ (by positivity : 0 < 1+K)).mp hg
    exact (mul_le_mul_of_nonneg_right hCap (norm_nonneg _)).trans (by
      nlinarith only [h.le,norm_nonneg g])
  have hRun := packet7C3_quarticBootstrap_of_prefixIncrementInequality_upTo q J hτ hτ₁ hσ.le hστ
    hA hC hε.le (norm_nonneg g) hq₀ hFeedback hSmall
  refine fun j hj => ((hRun ?_).1 j hj).trans (mul_le_mul_of_nonneg_right hCap (norm_nonneg _))
  intro k hk hPrefix
  have hDefect := hHalfRate i q z g k F hF (fun l hl => (hPrefix l hl).trans hεe)
    (fun l hl => hz l (hl.trans_lt hk)) hz₀
    (fun l hl => hForcing l (hl.trans_lt hk) fun n hn => hPrefix n (hn.trans hl))
  exact hIncrement i g q k hε hεr hFlat hF' hPrefix (hConstant k hk hPrefix) hDefect

/-- The GMT17 Proposition 10 input supplies the flat-prefix beta estimate on an eligible selected
scale. Only the first coefficient, ratio guards and signed forcing remain
as prefix inputs to the running quartic bound. -/
theorem selectedPrescribedQuartic_cap_of_proposition10_and_guardedForcing
    (support : ℝ) (hsupport : 0 < support) (hPrinted : GMT17Printed.GMT17Proposition10Input) :
    ∃ S > (0 : ℝ),
      ∀ {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
      ∀ (A F : ℝ), 0 ≤ A → 0 ≤ F →
      ∃ ε η d K : ℝ, 0 < ε ∧ 0 < η ∧ 0 < d ∧ 0 ≤ K ∧
        ∀ (i : W.weights × DressedSourceParameter s.val b)
          (q z : ℕ → ℂ) (g : ℂ) (J : ℕ),
          let D := packet7C3SelectedChart P i
          let σ := (2 : ℝ) ^ (-(3/4 : ℝ))
          ‖g‖ < d → ‖q 0‖ ≤ A*‖g‖ → ‖z 0‖ ≤ F*‖g‖ →
          (∀ k < J, ‖z k‖ ≤ η) →
          (∀ j < J, (∀ k ≤ j, ‖q k‖ ≤ ε) →
            ‖z (j+1) - criticalComplexPrefixScalar D j (fun k => q k, fun k => z k)‖ ≤
              F*‖g‖*σ^j ∧
            ‖(q (j+1) - q j) - coefficientRgPrescribedReferencePrefixBeta D j
              (fun k => q k, fun k => z k)‖ ≤ F*‖g‖*σ^j) →
          ∀ j ≤ J, ‖q j‖ ≤ K*‖g‖ := by
  obtain ⟨S₀,hS₀,hV2⟩ := GMT17Printed.physicalPacketFour_referenceLocalizationComparisonV2 support hsupport
  obtain ⟨S,r,C,hS,_,hr,hC,hFlat⟩ :=
    packet7C3Selected_complexFlatBeta_of_printedLocalizationV2 support hsupport S₀ hS₀ hV2 hPrinted
  refine ⟨S,hS,?_⟩
  intro W b s P hs A F hA hF
  obtain ⟨ε,η,d,K,hε,hεr,hη,hd,hK,hCap⟩ :=
    selectedPrescribedQuartic_cap_of_guardedForcing_and_flatBeta P A F C r hA hF hC.le hr
  refine ⟨ε,η,d,K,hε,hη,hd,hK,?_⟩
  intro i q z g J D σ hg hq₀ hz₀ hz hForcing
  exact hCap i q z g J hg hq₀ hz₀ hz hForcing fun j _ hq =>
    hFlat W s b P hs i j (q j) ((hq j le_rfl).trans_lt hεr)

end TiltedIsing.Impl.Reference.Packet7R1
