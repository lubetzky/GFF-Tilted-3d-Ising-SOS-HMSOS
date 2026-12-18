-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedPreparedKineticLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedContacts
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.Reference.PositionRowContactLimit
import TiltedIsing.Impl.Reference.GMT17PureLocalBetaEstimate

/-! # Signed auxiliary quartic limits through the selected joint stop -/

public section

open Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- The actual ordinary trajectory has an auxiliary quartic limit at
every positive stopped depth, on one real disc and one iterated tail. -/
theorem selectedStagedStoppedAuxiliaryQuartic_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ j < jointStop w, ∃ q : ℂ, Tendsto (fun B : ℝ =>
          (finiteLocalValues (packet7InitialRadius w.D) B (ordinary w g (j+1) B)).quartic)
          atTop (𝓝 q) := by
  obtain ⟨θ,Γ,κM,hθ,_,hκM,HM⟩ := selectedStagedAuxiliary_localMeshLimits_of_maskedRows P
  obtain ⟨κS,ρS,hκS,_,HS⟩ := selectedStagedFirstAuxiliaryQuartic_of_planeSeedFibres P D₀
  obtain ⟨κP,hκP,HP⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  let κ' := min κP (min κM κS)
  have hκ' : 0 < κ' := lt_min hκP (lt_min hκM hκS)
  obtain ⟨κ,ρ,ρplus,A,K,E,dP,hκ,hκCap,_,_,hρ,_,hA,_,hAE,hdP,HP⟩ :=
    HP (κ'/2) (max (16*Real.sqrt Γ) ρS) (half_pos hκ')
  have hκlt : κ < κ' := hκCap.trans_lt (half_lt_self hκ')
  obtain ⟨dS,hdS,HS⟩ := HS κ κ' ρ A hκ hκlt
    ((min_le_right ..).trans (min_le_right ..)) ((le_max_right ..).trans hρ) hA.le
  obtain ⟨dK,hdK,HK⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  have hE : 0 ≤ E := hA.le.trans hAE
  let dM := (1+4*θ*E)⁻¹
  have hdM : 0 < dM := by dsimp only [dM]; positivity
  refine ⟨min (min dP dS) (min dK dM), lt_min (lt_min hdP hdS) (lt_min hdK hdM), ?_⟩
  intro i g hg
  by_cases hg₀ : g = 0
  · subst g
    refine .of_forall fun L hL => .of_forall fun N => ?_
    intro w j _
    refine ⟨0, ?_⟩
    simpa only [finiteWindow_ordinary_zero_coupling,finiteLocalValues_zero'] using
      (show Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0) from tendsto_const_nhds)
  have hSmall : ENNReal.ofReal θ * (2 * ENNReal.ofReal (E*|g|)) ≤ (1/2 : ℝ≥0∞) := by
    have h := (lt_div_iff₀ (show 0 < 1+4*θ*E by positivity)).mp
      ((hg.trans_le ((min_le_right ..).trans (min_le_right ..))).trans_eq (one_div _).symm)
    have hReal : θ*(2*(E*|g|)) ≤ 1/2 := by nlinarith only [h,abs_nonneg g]
    have h := ENNReal.ofReal_le_ofReal hReal
    rwa [ENNReal.ofReal_mul hθ.le, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ENNReal.ofReal_ofNat, one_div, ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (2 : ℝ)),
      ENNReal.ofReal_ofNat, ← one_div] at h
  filter_upwards [HP i g (abs_pos.mpr hg₀) (hg.trans_le ((min_le_left ..).trans (min_le_left ..))),
    HS i g (hg.trans_le ((min_le_left ..).trans (min_le_right ..))),
    HK i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))] with L hP hS hK
  intro hL
  filter_upwards [hP hL,hS hL,hK hL] with N hP hS hK
  intro w j hj
  obtain ⟨v,u,hSeed,hBudget,hAux⟩ := hP
  have hPlane := hBudget.to_planeBudget (show κ' ≤ κP from min_le_left ..)
  obtain ⟨_,_,_,_,_,_,_,hPrefix,_,_⟩ := hBudget
  have hRatio := (hPrefix j hj).2.1.trans_lt (by norm_num : (1/201 : ℝ) < 1/4)
  by_cases hj₀ : j = 0
  · subst j
    obtain ⟨hZero,hMass⟩ := hPlane 0 hj
    exact hS (v 0) hRatio hSeed hZero
      (by simpa only [stagedScale,pow_zero,inv_one] using hMass)
  · obtain ⟨hState,hScalar⟩ := hAux j (Nat.pos_of_ne_zero hj₀) hj
    obtain ⟨_,_,hRows,hEnvelope⟩ := hState
    let Side := {B : ℝ // 0 < B}
    obtain ⟨_,hMass⟩ := hPlane j hj
    have hQuartic := (HM i g κ κ' ρ L hL N j (ENNReal.ofReal (E*|g|)) (u j) (v j) hκ hκlt
      ((min_le_right ..).trans (min_le_left ..)) ((le_max_left ..).trans hρ)
      hRatio ENNReal.ofReal_lt_top hSmall hEnvelope (by
        filter_upwards [(show Tendsto (Subtype.val : Side → ℝ) (comap Subtype.val atTop) atTop
          from tendsto_comap).eventually hRows] with B h
        obtain ⟨_,hRead⟩ := h
        exact hRead.2.2.2.2)
      (hMass.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAE (abs_nonneg g))))
      hScalar (hK j hj).2.1).2
    exact ⟨_, (tendsto_dite_pos_of_subtype hQuartic).congr'
      ((eventually_gt_atTop (0 : ℝ)).mono (fun _ hB => dite_eq_left hB))⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
