-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedInitialPrefix
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedStoppedPrices
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedSeedWinding
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedQuarticAtomPrice
import TiltedIsing.Impl.RG.SelectedFiniteWindowFirstRatioLinear
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # The stopped grouped ordinary budget on the selected compensated seed -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- The grouped ordinary recursion and its actual auxiliary rows through
the joint stop, for nonzero couplings on a common disc. The constant
trial bound is the one read from the selected flat-beta scale ceiling. -/
theorem selectedStagedStoppedProducer_of_flatBeta
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (Cflat rFlat : ℝ) (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j) :
    ∃ κ' > (0 : ℝ), ∀ κmax ρfloor : ℝ, 0 < κmax →
    ∃ κ ρ ρplus A K E d : ℝ,
      0 < κ ∧ κ ≤ κmax ∧ κ < κ' ∧ 1 ≤ ρ ∧ ρfloor ≤ ρ ∧
      2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ ≤ ρplus ∧ 0 < A ∧ 0 ≤ K ∧ A ≤ E ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), 0 < |g| → |g| < d →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,M⟩
        ∃ (v : ℕ → ∀ p : SectorWord 0, VM p.1 0) (u : ℕ → ℝ → ∀ p : SectorWord 0, VM p.1 0),
          FiniteWindowCompensatedPlaneSeedFibres w g (v 0) ∧
          StagedOrdinaryGroupedPlaneBudget w g κ' ρ A K v ∧
          ∀ j, 0 < j → j < jointStop w →
            StagedOrdinaryAuxiliaryState w g κ ρ ρplus j (ENNReal.ofReal (E*|g|)) (u j) (v j) ∧
            ∀ᶠ B : ℝ in atTop, scalarPart (ordinary w g j B) = 0 := by
  obtain ⟨κSeed,hκSeed,HSeed⟩ := selectedFiniteWindow_stagedOrdinaryFullSeedPair_withSpatialReserve P
  obtain ⟨κI,hκI,HI⟩ := selectedStagedInitialPrefix_of_compensatedSeed P D₀
  obtain ⟨κS,hκS,HS⟩ := selectedStagedStoppedConstruction_of_first_and_flatBeta P
  let κ' := min κSeed (min κI κS)
  have hκ' : 0 < κ' := lt_min hκSeed (lt_min hκI hκS)
  refine ⟨κ',hκ',?_⟩
  intro κmax ρfloor hκmax
  let ηmax := κ'/2
  have hηmax := half_pos hκ'
  obtain ⟨κIW,ηI,ε₀,ρI,ρmin,TI,hκIW,hηI,hηIcap,hε₀,hρI,hρmin,hTI,HI⟩ := HI ηmax hηmax
  obtain ⟨κSW,ηS,TS,hκSW,hηS,hηScap,hTS,HS⟩ := HS ρmin ηmax hηmax
  let κ := min κmax (min ηmax (min κIW κSW))
  have hκ : 0 < κ := lt_min hκmax (lt_min hηmax (lt_min hκIW hκSW))
  have hκη : κ ≤ ηmax := (min_le_right ..).trans (min_le_left ..)
  have hκIW' : κ ≤ κIW := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have hκSW' : κ ≤ κSW := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  have hκlt : κ < κ' := hκη.trans_lt (half_lt_self hκ')
  obtain ⟨ρS,a,hρS,ha,HS⟩ := HS κ κ' hκ hκSW'
    (by linarith [show ηS ≤ κ'/2 from hηScap, show κ ≤ κ'/2 from hκη])
    ((min_le_right ..).trans (min_le_right ..))
  let ρ := max (max 1 (planeRhoFloor support)) (max ρfloor (max ρI ρS))
  have hρ₁ : 1 ≤ ρ := (le_max_left ..).trans (le_max_left ..)
  have hρI' : ρI ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have hρS' : ρS ≤ ρ := (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
  obtain ⟨ρplus,e,eK,CK,CF,hReserve,hFloor,he,heK,hCK,hCF,HS⟩ := HS ρ hρS'
  have hρplus : ρ ≤ ρplus := by
    let : Nonempty SelectedPlaneLeg := ⟨((false,false),JetMultiIndex.zero)⟩
    have hn : 1 ≤ (Fintype.card SelectedPlaneLeg : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos : 0 < Fintype.card SelectedPlaneLeg)
    exact (by nlinarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans hρ₁)] :
      ρ ≤ 2*(Fintype.card SelectedPlaneLeg : ℝ)*ρ).trans hReserve
  obtain ⟨κSeedWork,Aseed,_,_,dSeed,_,_,_,hAseed,_,_,hdSeed,HSeed⟩ := HSeed ρ κ hρ₁ hκ
  obtain ⟨C,Caux,F₀,dI,hC,hCaux,hF₀,hdI,HI⟩ := HI κ κ' ρ ρplus Aseed (1/201)
    hκ hκIW'
    (by linarith [show ηI ≤ κ'/2 from hηIcap, show κ ≤ κ'/2 from hκη])
    ((min_le_right ..).trans (min_le_left ..)) hρI' hFloor hReserve hρplus hAseed.le (by norm_num)
  obtain ⟨Z₀,d₀,hZ₀,hd₀,HZ₀⟩ := selectedStagedSeedRatio_le_linear P
  obtain ⟨Z₁,d₁,hZ₁,hd₁,HZ₁⟩ := selectedFiniteWindow_zAt_one_eventually_le_linear P
  let σ := (2 : ℝ)^(-(3/4 : ℝ))
  have hσ : 0 < σ := Real.rpow_pos_of_pos (by norm_num) _
  let F := max (max F₀ Z₀) (CF*C/σ)
  have hF : 0 ≤ F := hF₀.trans ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨ε,η,dS,K,hε,hεFlat,hη,hdS,hK,hCK',HS⟩ := HS C F Cflat rFlat hC hF hCflat hrFlat
  let Tmin := max TI TS
  let ηUse := min η (1/201)
  have hηUse : 0 < ηUse := lt_min hη (by norm_num)
  let aUse := min a 1
  obtain ⟨A,hA,Mscale,hMscale,dPrice,hdPrice,HPrice⟩ :=
    stagedStopped_linearPrices_of_quarticCap s.val ρ ρplus (max (24*Aseed) C) Caux K e aUse eK ηUse
      Tmin CK s.property ((mul_nonneg (by norm_num) hAseed.le).trans (le_max_left ..)) hCaux.le hK
      he (lt_min ha one_pos) heK hηUse (max_lt_iff.mpr ⟨hTI,hTS⟩) hCK
  let εUse := min ε ε₀
  let D := 1+C+Z₀+Z₁
  have hD : 0 < D := by dsimp [D]; positivity
  let dSmall := min εUse ηUse / D
  have hdSmall : 0 < dSmall := div_pos (lt_min (lt_min hε hε₀) hηUse) hD
  let d := min (min dSeed (min dI dS)) (min dPrice (min dSmall (min d₀ d₁)))
  have hd : 0 < d := lt_min (lt_min hdSeed (lt_min hdI hdS))
    (lt_min hdPrice (lt_min hdSmall (lt_min hd₀ hd₁)))
  have hA₀ : 0 < A := (mul_pos (by norm_num : 0 < (24 : ℝ)) hAseed).trans_le
    ((le_max_left ..).trans hA)
  let E := 2*Mscale+A
  refine ⟨κ,ρ,ρplus,A,K,E,d,hκ,min_le_left ..,hκlt,hρ₁,(le_max_left ..).trans (le_max_right ..),
    hReserve,hA₀,hK,
    le_add_of_nonneg_left (by positivity : 0 ≤ 2*Mscale),hd,?_⟩
  intro i g hg hg'
  have hgSeed := hg'.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgI := hg'.trans_le ((min_le_left ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgS := hg'.trans_le ((min_le_left ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have hgPrice := hg'.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgSmall := hg'.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hg₀ := hg'.trans_le ((min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_left ..))))
  have hg₁ := hg'.trans_le ((min_le_right ..).trans ((min_le_right ..).trans
    ((min_le_right ..).trans (min_le_right ..))))
  let m := Mscale*|g|
  let cap := ENNReal.ofReal (m/2)
  let x := ENNReal.ofReal (A*|g|)
  let t := 2*(cap+cap)+x
  let δ := ENNReal.ofReal (C*|g|)
  obtain ⟨hm,hme,hCap,hxa,ht,hSmall,hRatio,hAtom,hAux⟩ := HPrice g hg hgPrice
  have small (c : ℝ) (hc : c ≤ D) : c*|g| ≤ min εUse ηUse :=
    (mul_le_mul_of_nonneg_right hc hg.le).trans (by simpa only [mul_comm D] using ((lt_div_iff₀ hD).mp hgSmall).le)
  have hCsmall := (small C (by dsimp [D]; linarith)).trans (min_le_left ..)
  have hZsmall₀ := (small Z₀ (by dsimp [D]; linarith)).trans (min_le_right ..)
  have hZsmall₁ := (small Z₁ (by dsimp [D]; linarith)).trans (min_le_right ..)
  have hX₀ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_max_left (24*Aseed) C).trans hA) hg.le)
  have hX₁ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    ((le_max_right (24*Aseed) C).trans hA) hg.le)
  have hForce : CF*δ.toReal ≤ F*|g| *σ := by
    rw [show δ.toReal = C*|g| from ENNReal.toReal_ofReal (mul_nonneg hC hg.le),← mul_assoc]
    have h := (div_le_iff₀ hσ).mp (show CF*C/σ ≤ F from le_max_right ..)
    exact (mul_le_mul_of_nonneg_right h hg.le).trans_eq (by ring)
  have hT : t = ENNReal.ofReal (E*|g|) := by
    have hm' := (half_pos hm).le
    dsimp only [t,cap,x]
    rw [← ENNReal.ofReal_add hm' hm',← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_add (by positivity) (mul_nonneg hA₀.le hg.le)]
    congr 1
    dsimp [E,m]
    ring
  filter_upwards [HSeed i g hgSeed,HI i g hg hgI,HZ₀ i g hg₀,HZ₁ i g hg₁,
    eventually_ge_atTop (1 : ℝ),packet8_fixedShell_eventually_lt_jointStop (packet7C3SelectedChart P i) 1]
    with L hs hI hz₀ hz₁ hLlarge hStop
  intro hL
  filter_upwards [hs hL,hI hL,hz₀ hL,hz₁ hL] with N hSeed HI hz₀ hz₁
  intro w
  obtain ⟨_,v₀,_,hSeed,hZero,hMass,_,_,_⟩ := hSeed
  have hSeedMass : nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ' ρ 1 1
      (fun p => selectedPlaneDirections ∘ p.2.1) v₀ ≤ ENNReal.ofReal (Aseed*|g|) := by
    refine (ENNReal.tsum_le_tsum fun p => ?_).trans hMass
    by_cases hp : p.1 = 0
    · simp [hZero p hp]
    · have : Nonempty (Fin p.1 ⊕ Fin 0) := ⟨.inl ⟨0,Nat.pos_of_ne_zero hp⟩⟩
      exact mul_le_mul' le_rfl (lintegral_mono fun y =>
        referencePlanar_steinerWeight_mono_parameter κSeed κ' (min_le_left ..) (1 • y))
  obtain ⟨hMassP,hqSeed,q,v,p,u,hBase,hq,hv,hp,hQ⟩ :=
    HI v₀ cap x δ εUse F K hCap ENNReal.ofReal_lt_top hX₀ hX₁
      (hxa.trans ((ENNReal.ofReal_le_ofReal (show aUse ≤ 1 from min_le_right ..)).trans_eq ENNReal.ofReal_one))
      le_rfl ((mul_le_mul' (le_max_left ..) le_rfl).trans hSmall)
      hCsmall (min_le_right ..) ((le_max_left ..).trans (le_max_left ..)) hCK' hSeed hZero hSeedMass
  have hBase' : StagedOrdinaryJointPrefixAt w g κ κ' ρ ρplus ε η F cap x δ 1 q v p u := by
    refine ⟨hBase.rows,?_,hBase.edges,hBase.difference,hBase.forcing⟩
    intro j hj
    refine ⟨(hBase.guards j hj).1.trans (min_le_left ..),?_⟩
    have h : j = 0 ∨ j = 1 := by omega
    rcases h with rfl | rfl
    · exact hz₀.trans hZsmall₀
    · exact hz₁.1.trans hZsmall₁
  have hFloor' : planeRhoFloor support ≤ ρ := (le_max_right ..).trans (le_max_left ..)
  obtain ⟨v',u',hBudget,hv',_,hStates⟩ := HS i g L hL N m A δ v₀ (u 0)
    (hStop hL N) hLlarge hm hme hgS
    (hxa.trans (ENNReal.ofReal_le_ofReal (min_le_left ..))) ht
    ((mul_le_mul' (le_max_right ..) le_rfl).trans hSmall) ENNReal.ofReal_lt_top (hRatio.trans (ENNReal.ofReal_le_ofReal (min_le_left ..))) hForce
    hAtom hAux hqSeed
    (hz₀.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_left ..)) hg.le))
    (hFlat i) hSeed hZero (hSeedMass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith [hAseed.le,le_max_left (24*Aseed) C]) hg.le)))
    hMassP hFloor' ⟨q,v,p,u,hBase',hq,hv,hp,rfl,hQ⟩
  exact ⟨v',u',hv'.symm ▸ hSeed,hBudget,fun j hj hj' => ⟨hT ▸ (hStates j hj hj').1,(hStates j hj hj').2⟩⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
