-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedProducer
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryStateKinetic
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedWindingInput
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedProducedCutLimits
import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedSeedOrder
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary
import all TiltedIsing.Impl.Reference.FreeRun

/-! # The signed kinetic read on every positive stopped prepared table -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- In the constructed run the auxiliary kinetic read and its order
price hold at every positive stopped depth. The plane table in the
signed limit is the same grouped table as in the ordinary cap. -/
theorem selectedStagedPreparedKineticLimits_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ρfloor Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ' ρ A K d : ℝ, 0 < κ' ∧ 1 ≤ ρ ∧ ρfloor ≤ ρ ∧ 0 < A ∧ 0 ≤ K ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
        ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
          ∃ v : ℕ → ∀ p : SectorWord 0, VM p.1 0,
            FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
            StagedOrdinaryGroupedPlaneBudget w g κ' ρ A K v ∧
            ∀ j, 0 < j → j < jointStop w →
              P267Step w g j ∧ ‖zAt w g (j+1)‖ ≤ 1/201 ∧
              Tendsto (fun B : ℝ => nativeKineticTestTwo (packet7InitialRadius w.D) B (ordinary w g (j+1) B))
                atTop (𝓝 (∑' p, finiteWindowGroupedKineticPlaneRead w.D (zAt w g j) j
                  (finiteWindowOrdinaryAsPlaneWords (v j)) p)) := by
  obtain ⟨Γ,κ₀,hΓ,hκ₀,HK⟩ := selectedAuxiliaryState_kineticStep_and_cutLimits_of_smallMass P
  obtain ⟨κ',hκ',HP⟩ := selectedStagedStoppedProducer_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨κ,ρ,ρplus,A,K,E,dP,hκ,hκcap,hκlt,hρ,hFloor,hReserve,hA,hK,hAE,hdP,HP⟩ :=
    HP κ₀ (max ρfloor (16*Real.sqrt Γ)) hκ₀
  obtain ⟨ε,hε,HK⟩ := HK κ hκ hκcap
  have hDen := add_pos_of_pos_of_nonneg one_pos (hA.le.trans hAE)
  let d := min dP (ε/(1+E))
  refine ⟨κ',ρ,A,K,d,hκ',hρ,(le_max_left ..).trans hFloor,hA,hK,
    lt_min hdP (div_pos hε hDen),?_⟩
  have hρpos := zero_lt_one.trans_le hρ
  letI : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
  have hn : 1 ≤ (Fintype.card SelectedPlaneLeg : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
  have hρplus : ρ ≤ ρplus :=
    (by nlinarith [mul_le_mul_of_nonneg_right hn hρpos.le] :
      ρ ≤ 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ).trans hReserve
  intro i g hg hg'
  have ht : ENNReal.ofReal (E*|g|) ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal (by
    have h := (lt_div_iff₀ hDen).mp
      (hg'.trans_le (show d ≤ ε/(1+E) from min_le_right ..))
    nlinarith only [h,hg.le])
  filter_upwards [HP i g hg (hg'.trans_le (min_le_left ..))] with L hL
  intro hpos
  filter_upwards [hL hpos] with N hN
  intro w
  obtain ⟨v,u,hSeed,hBudget,hAux⟩ := hN
  have hMass := hBudget.to_planeBudget hκlt.le
  refine ⟨v,hSeed,hBudget,?_⟩
  obtain ⟨_,_,_,_,_,_,_,hG,_,_⟩ := hBudget
  intro j hj hStop
  have hz := (hG j hStop).2.1.trans_lt (by norm_num : (1/201 : ℝ) < 1/4)
  obtain ⟨hA,hZ⟩ := hAux j hj hStop
  obtain ⟨_,hLimit,hGuard,_,_,hP267,_⟩ := HK i g ρ ρplus L hpos N j _ (u j) (v j)
    ((le_max_right ..).trans hFloor) hρplus ht hz hA hZ
    ((hMass j hStop).2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hAE hg.le)))
  exact ⟨hP267,hGuard,hLimit⟩

/-- The seed and positive-depth kinetic limits give the stopped level
orders on a single real coupling disc, including the free run. -/
theorem selectedStagedStoppedLevelOrders_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ j < jointStop w, P267Step w g j := by
  obtain ⟨d₀,hd₀,H₀⟩ := selected_p267SeedStep_on_disc P
  obtain ⟨κ,ρ,A,K,d₁,hκ,hρ,hFloor,hA,hK,hd₁,H₁⟩ :=
    selectedStagedPreparedKineticLimits_of_flatBeta P D₀ 0 Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨Γ,κ₀,hΓ,hκ₀,HK⟩ := selectedAuxiliaryState_kineticStep_and_cutLimits_of_smallMass P
  obtain ⟨ε,hε,HK⟩ := HK κ₀ hκ₀ le_rfl
  refine ⟨min d₀ d₁,lt_min hd₀ hd₁,?_⟩
  intro i g hg
  have hSeed := H₀ i g (hg.trans_le (min_le_left ..))
  rcases eq_or_ne g 0 with rfl | hg₀
  · filter_upwards [hSeed] with L hL
    intro hpos
    filter_upwards [hL hpos] with N hN
    intro w j hStop
    by_cases hj : j = 0
    · simpa only [hj] using hN
    have hj := Nat.pos_of_ne_zero hj
    let a := 16*Real.sqrt Γ
    let a' := max a (2*(Fintype.card SelectedPlaneLeg : ℝ)*a)
    have hState := StagedOrdinaryAuxiliaryState.zero_coupling w κ₀ a a' j hj (le_max_right ..)
    have hScalar : ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w 0 j B) = 0 :=
      Eventually.of_forall fun B => by simp [finiteWindow_ordinary_zero_coupling]
    have hz : ‖zAt w 0 j‖ < 1/4 := by
      simp only [zAt,localAt,finiteWindow_ordinary_zero_coupling,scalarRatio_zero_potential,norm_zero]
      norm_num
    obtain ⟨_,_,_,_,_,hStep,_⟩ := HK i 0 a a' L hpos N j 0 _ _ le_rfl (le_max_left ..)
      zero_le hz hState hScalar (by simp [nativeJetPlaneFamilyMass])
    exact hStep
  · have hPositive := H₁ i g (abs_pos.mpr hg₀) (hg.trans_le (min_le_right ..))
    filter_upwards [hSeed,hPositive] with L hL hLp
    intro hpos
    filter_upwards [hL hpos,hLp hpos] with N hN hNp
    intro w j hStop
    by_cases hj : j = 0
    · simpa only [hj] using hN
    obtain ⟨_,_,_,hSteps⟩ := hNp
    exact (hSteps j (Nat.pos_of_ne_zero hj) hStop).1

/-- Every fixed prefix lies below the joint stop eventually, so the
staged level orders supply the selected slope input. -/
theorem selectedFiniteWindowLevelOrderInput_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    FiniteWindowLevelOrderInput P := by
  obtain ⟨d,hd,HS⟩ := selectedStagedStoppedLevelOrders_of_flatBeta P D₀ Cflat rFlat hCflat hrFlat hFlat
  refine ⟨d,hd,?_⟩
  intro i g hg D H
  filter_upwards [HS i g hg,packet8_fixedShell_eventually_lt_jointStop D H] with L hL hStop
  intro hpos
  filter_upwards [hL hpos] with N hN
  intro j hj _ _
  obtain ⟨_,hVac,v,E,hSize,hPrice,hLim⟩ := hN j (hj.trans (hStop hpos N))
  exact ⟨v,E,hSize,hVac,hPrice,hLim⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
