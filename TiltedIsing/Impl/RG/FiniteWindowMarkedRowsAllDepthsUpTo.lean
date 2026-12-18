-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsSuccessorUpTo
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorOnSelected

/-! # Iteration of the joint physical sector step on the selected member -/

public section

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The selected ordinary trajectory supplies the ordinary table and
vacuum price at every step of the joint induction. The UV seed and
finite-window regularity are carried on this same selection. -/
theorem selectedP267MarkedRowsUpTo_allDepths_of_seed_and_regularity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat dZ : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ Bmin > (0 : ℝ), ∀ B : ℝ, Bmin ≤ B →
      ∃ ρmin > (0 : ℝ), ∀ ρ : ℝ, ρmin ≤ ρ →
        ∃ η d : ℝ, 0 < η ∧ 0 < d ∧
          ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
          let D := packet7C3SelectedChart P i
          ∀ (κ κ' : ℝ), 0 < κ → κ < κ' → κ' ≤ η → ∀ (a : Fin 3 → Bool → ℂ),
          (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
            let w : Window := ⟨D,L,hL,N⟩
            ∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
              ScalarHistoryRegularity w g (packet9BareProfileFourier F
                (packet9InitialDensity D g)) (jointStop w)) →
          ∀ cap, 2 ≤ cap → P267MarkedRowsUpTo D g κ κ' ρ B 0 cap a →
          ∀ j, P267MarkedRowsUpTo D g κ κ' ρ B j cap a := by
  obtain ⟨Bmin,Γ,K,hBmin,hΓ,hK,HStep⟩ := selectedP267MarkedRowsUpTo_succ_of_ordinaryTable_and_readGuards P
  obtain ⟨Γv,θ,_,hθ,HLog⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_ordinarySuccessorTable P
  let ε₀ : ℝ := (64*(1+Real.sqrt 1000))⁻¹
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hsmall₀ : Real.sqrt 1000 * ε₀ ≤ 1/64 := by
    dsimp [ε₀]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨d₀,hd₀,HZero⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε₀ hε₀ hsmall₀
  refine ⟨Bmin,hBmin,?_⟩
  intro B hBminB
  have hB := hBmin.trans_le hBminB
  let ε := min (1/(2*B)) (1/(2*θ))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨ρ₀,hρ₀,HOrd⟩ := selectedFiniteWindow_ordinarySuccessorTables_of_flatBeta P D₀
    K Cflat rFlat dZ ε hε hK hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let ρmin := max ρ₀ (max (16*Real.sqrt Γ) (16*Real.sqrt Γv))
  refine ⟨ρmin,hρ₀.trans_le (le_max_left ..),?_⟩
  intro ρ hρmin
  have hρ : 0 < ρ := (hρ₀.trans_le (le_max_left ..)).trans_le hρmin
  have hρΓ : 16*Real.sqrt Γ ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans hρmin)
  have hρΓv : 16*Real.sqrt Γv ≤ ρ := (le_max_right ..).trans ((le_max_right ..).trans hρmin)
  obtain ⟨η,dO,hη,hηK,hdO,HOrd⟩ := HOrd ρ ((le_max_left ..).trans hρmin)
  refine ⟨η,min dO (min d₀ dZ),hη,lt_min hdO (lt_min hd₀ hdZ),?_⟩
  intro i g hg D κ κ' hκ hκ' hκ'η a hReg cap hCap hSeed
  have hgO := hg.trans_le (min_le_left ..)
  have hg₀ := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgZ := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hBounds := hNative i g hgZ
  have hLimit := hPeriod i g hgZ
  have hCutoff := hCut i g hgZ
  have hPilot := HZero i g hg₀
  have hOrd := HOrd i g hgO κ κ' (hκ'.le.trans hκ'η) hκ'η
  intro j
  induction j with
  | zero => exact hSeed
  | succ j ih =>
    obtain ⟨O,hO⟩ := hOrd j
    obtain ⟨O',hO'⟩ := hOrd (j+1)
    have hθcap : ENNReal.ofReal θ * (∑' p, envelopeActivity ρ 1 j O.price p) ≤ (2 : ℝ≥0∞)⁻¹ := by
      refine (mul_le_mul' le_rfl (hO.le.trans (ENNReal.ofReal_le_ofReal (min_le_right ..)))).trans ?_
      rw [← ENNReal.ofReal_mul hθ.le]
      have hEq : θ*(1/(2*θ)) = (2 : ℝ)⁻¹ := by field_simp
      rw [hEq,ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_ofNat]
    have hG := MarkedSuccessor.cutoff_guards_of_ratioPassages D g j (Z i g) hBounds hLimit hCutoff
    have hV := HLog i g j κ κ' ρ (hκ.trans hκ').le hρ hρΓv O hθcap (by
      filter_upwards [hG,hPilot] with L hG hP hL
      filter_upwards [(hG hL).2.2.2.2,hP hL] with N hN hP
      exact ⟨hN.1,(hP Fin.elim0).2 j⟩)
    have hOsmall : (∑' p, envelopeActivity ρ 0 (j+1) O'.price p) < ENNReal.ofReal (1/(2*B)) :=
      ((ENNReal.tsum_le_tsum (envelopeActivity_zero_le_one ρ (j+1) O'.price)).trans_lt hO').trans_le
        (ENNReal.ofReal_le_ofReal (min_le_left ..))
    refine HStep B hBminB i g j cap hCap κ κ' ρ hκ hκ' (hκ'η.trans hηK) hρ hρΓ a (Z i g)
      hBounds hLimit hCutoff ih O' hOsmall ?_
    filter_upwards [hPilot,hReg,hV] with L hP hR hV hL
    filter_upwards [hP hL,hR hL,hV hL] with N hP hR hV
    exact ⟨fun J => (hP J).2 (j+1),fun F => hR F,hV⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
