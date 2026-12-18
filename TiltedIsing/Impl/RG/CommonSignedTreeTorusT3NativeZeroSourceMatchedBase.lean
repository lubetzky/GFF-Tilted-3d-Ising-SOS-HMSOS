-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceMatchedPlanar
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3SuccessorOrdinaryBudget
import TiltedIsing.Impl.RG.JetKernelLocalBound
import TiltedIsing.Impl.RG.JetKernelReadoutChart
import Mathlib.Tactic

/-! # The first incoming budgets at the working weights of the native comparison -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open PhysicalT3Successor
open scoped ENNReal

/-- At the working weights, the stronger cold endpoint pays shell zero
and the two shell-one trims. The causal match determines the shell-one
locals and field ratio from the shell-zero dictionary. The marked input
is needed only in the initial positive source sectors. -/
theorem physicalT3_nativeIncomingBase_of_matchedSeed
    (c₁ cΓ : ℝ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ κCap > (0 : ℝ), ∀ κ, 0 < κ → κ ≤ κCap →
    ∀ {ρ η ε : ℝ}, 1 ≤ ρ → 0 ≤ η → 0 < ε →
      4*(Real.sqrt cΓ/ρ) ≤ 1/4 →
    ∃ d > (0 : ℝ), ∀ {x : ℝ}, 0 < x → x ≤ d →
    ∀ (A : AdaptedInfraredCutoffData) (V : JetKernel A.shell.p) (K : PosWord → Raw) (cP : ℝ),
      let D := physicalNativeShellChart A
      let g := PhysicalT2BulkHistory.shells A V
      let s := infraredScale D.shell
      ∀ {κFlow ρFlow C r : ℝ} (O : CoefficientRgSampledMatchedBulkFlowOutput D κFlow ρFlow),
        O.FlowIsCausal → V.PhysicalReal → O.initialInteraction = V → O.UniformBounds C r →
        0 < r → 2*(C*O.dBeta) ≤ x → C*O.dBeta^2 ≤ η →
        IncomingHistoryControls A V K κ ρ c₁ cΓ cP η ε →
        SourceRGShellBounds D 0 (Real.sqrt 2*κ) c₁ cΓ (g 0) →
        V.normAt (2*(Real.sqrt 2*κ)) (2*ρ) (s 0) ≤ ENNReal.ofReal x →
        (∀ m, 0 < m → ∀ typ : Fin m → Fin 3,
          Summable (correctionSectorRow (sourceInput A V K 0) typ κ ρ (s 0))) →
        ∀ j ≤ 1, IncomingBudget A V K κ ρ c₁ cΓ η ε j := by
  obtain ⟨κBase, hκBase, hBase⟩ := physicalT3_nativeFirstTrim_of_coldSeed
  obtain ⟨κStep, hκStep, hStep⟩ := incomingBudgets_through_of_preparations_and_referenceBounds
  obtain ⟨κInit, hκInit, hInit⟩ := incomingBudget_zero_of_endpointNorm c₁ cΓ hc₁ hcΓ
  refine ⟨min (min κBase κStep) κInit, lt_min (lt_min hκBase hκStep) hκInit, ?_⟩
  intro κ hκ hκCap ρ η ε hρ hη hε hGram
  have hρpos : 0 < ρ := zero_lt_one.trans_le hρ
  obtain ⟨Cinput, Ctrim, hCinput, hCtrim, hBase⟩ :=
    hBase κ hκ ((hκCap.trans (min_le_left ..)).trans (min_le_left ..)) hρ hc₁ hcΓ hGram
  obtain ⟨dInit, hdInit, hInit⟩ := hInit κ hκ (hκCap.trans (min_le_right ..)) ρ hρ η ε hη hε
  let b₀ := cΓ/(4*c₁)
  let b₁ := 1 + (6*ρ^2+ρ^4) + Ctrim
  let d := min dInit (min (cΓ/(c₁*Cinput)) (min (b₀/b₁) ε))
  have hb₀ : 0 < b₀ := by dsimp only [b₀]; positivity
  have hb₁ : 0 < b₁ := by dsimp only [b₁]; positivity
  have hd : 0 < d := lt_min hdInit (lt_min (by positivity) (lt_min (by positivity) hε))
  have hb₀Small : 2*(c₁/cΓ)*b₀ < 1 := by
    have h : (c₁/cΓ)*b₀ = 1/4 := by dsimp only [b₀]; field_simp
    linarith only [h]
  refine ⟨d, hd, ?_⟩
  intro x hx hxcap A V K cP D g s κFlow ρFlow C r O hCausal hReal hSeed hUniform hr
    hLocalSmall hRatio hHistory hShell hWide hSectors
  have hRoot : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
  have hWeight : 2*κ ≤ 2*(Real.sqrt 2*κ) := by
    linarith only [mul_le_mul_of_nonneg_right hRoot hκ.le]
  have hs₀ : 0 ≤ s 0 := div_nonneg D.shell.dStar.property.le (by positivity)
  have hWide' := ((V.normAt_le_of_spatialWeight_le (ρ := 2*ρ) hs₀ hWeight).trans hWide)
  let H := PhysicalT2BulkHistory.prescription A V
  have hBudget₀ := hInit A V K (hWide'.trans (ENNReal.ofReal_le_ofReal
    (hxcap.trans (min_le_left ..)))) hSectors
  have hDict := bulkDictionary_of_budgets_and_shellControls A V K 0 hκ hρpos hc₁.le hcΓ hGram
    (fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hBudget₀)
    (fun j hj => hHistory.shell j ((Nat.eq_zero_of_le_zero hj).symm ▸ hBudget₀))
  have hLoc := (physicalT3_nativeLocalMagnitude_le_of_matchedSeed_and_dictionary
    A V K 0 O hCausal hReal hSeed hUniform hr hDict 1 le_rfl).trans hLocalSmall
  have hMatched := physicalT3_matched_prefix_of_seed_and_dictionary A V 1 O hCausal hReal hSeed
    (fun j hj => (hDict.2.1 j (by omega)).1) hDict.1
  have hNextRatio : ‖H.normalization 0 - 1‖ ≤ η := by
    change ‖PhysicalT2BulkHistory.divisor A V 0 - 1‖ ≤ η
    rw [hMatched.2.2 0 (by decide), O.normalization_eq_referenceRatio_of_causal hCausal 0,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact (hUniform.2.2.2 0).trans hRatio
  have hDiv := (hHistory.shell 0 hBudget₀).2.2.2
  have hSmall : (c₁/cΓ)*(Cinput*x) ≤ 1 := by
    have h := (le_div_iff₀ (mul_pos hc₁ hCinput)).mp
      (hxcap.trans ((min_le_right ..).trans (min_le_left ..)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hcΓ, one_mul]
    convert h using 1
    ring
  obtain ⟨hN, hS⟩ := hBase A V hShell hDiv x hx.le hSmall hWide
  let _ : JetSamplingKernel := jetF54SamplingKernel D
  let J := JetKernel.localize D.shell.p (s 1) (H.localCoefficients 1)
  have hs₁ : 0 < s 1 := div_pos D.shell.dStar.property (by positivity)
  have hJ : J.normAt κ ρ (s 1) ≤ ENNReal.ofReal ((6*ρ^2+ρ^4)*x) :=
    (JetKernel.localize_normAt_le D.shell.p κ ρ (s 1) hs₁ _).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLoc (by positivity)))
  have hAdd (U : JetKernel D.shell.p) (hU : U.normAt κ ρ (s 1) ≤ ENNReal.ofReal (Ctrim*x)) :
      (J.add U).normAt κ ρ (s 1) < ENNReal.ofReal (b₁*x) := by
    refine ((J.add_normAt_le U κ ρ (s 1) hs₁.le).trans (add_le_add hJ hU)).trans_lt ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply (ENNReal.ofReal_lt_ofReal_iff (mul_pos hb₁ hx)).mpr
    dsimp only [b₁]
    nlinarith only [hx]
  have hStepSmall : 2*(c₁/cΓ)*(b₁*x) < 1 := by
    have h := (le_div_iff₀' hb₁).mp (hxcap.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_left ..))))
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_lt hb₀Small
  apply hStep A V K 0 1 hκ ((hκCap.trans (min_le_left ..)).trans (min_le_right ..))
    hρpos hc₁.le hcΓ hGram (mul_pos hb₁ hx) hStepSmall hHistory
    (fun j hj => (Nat.eq_zero_of_le_zero hj).symm ▸ hBudget₀)
  · intro j _ hj
    have h : j = 0 := by omega
    subst j
    refine ⟨hNextRatio, ?_⟩
    let local₁ := H.localCoefficients 1
    have h := (norm_snd_le (jetFlowLocalEncode local₁).2).trans
      ((norm_snd_le (jetFlowLocalEncode local₁)).trans ((jetFlowLocalEncode_norm_le_magnitude local₁).trans hLoc))
    exact h.trans (by linarith only [hxcap.trans ((min_le_right ..).trans
      ((min_le_right ..).trans (min_le_right ..)))])
  · intro j _ hj
    have h : j = 0 := by omega
    subst j
    refine ⟨?_, ?_⟩
    · rw [PhysicalT2BulkHistory.input_succ A V 0]
      exact hAdd _ hN
    · rw [sourceRGSampledSourceFreeInput_eq_add_trim D g H V 1]
      exact (hAdd _ hS).le

end TiltedIsing.Impl.RG.Packet3
