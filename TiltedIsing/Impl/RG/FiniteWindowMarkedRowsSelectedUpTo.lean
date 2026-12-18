-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsAllDepthsUpTo
public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsSeedUpTo
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWindow

/-! # Compatible weights for the seed and the marked successor -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- A smaller pair of spatial exponents preserves the prepared word
tables, their common price and their signed read on the same tail. -/
theorem P267MarkedRowsUpTo.mono_spatial
    {D : AdaptedInfraredCutoffData} {g κ κ' η η' ρ B : ℝ} {j cap : ℕ}
    {a : Fin 3 → Bool → ℂ} (h : P267MarkedRowsUpTo D g κ κ' ρ B j cap a)
    (hη : 0 < η) (hη' : η < η') (hsmall : η ≤ κ) (hstrong : η' ≤ κ') :
    P267MarkedRowsUpTo D g η η' ρ B j cap a := by
  obtain ⟨_,_,hρ,hB,δ,M,U,V,Y,hδ,hM,hFinite,hPrice,hY,hWin,hPeriod⟩ := h
  let R := ((2 : ℝ)^j)⁻¹
  let T (L : ℝ) := packet7InitialRadius D/2*L
  have hMass (L : ℝ) [Fact (0 < R*T L)] (A : SelectedPlaneWords) (p : PlaneInputIndex)
      (hp : 0 < p.1)
      {a b : ℝ} (hab : a ≤ b) :
      torusReceivingWordMass (T L) a j A p ≤ torusReceivingWordMass (T L) b j A p := by
    obtain ⟨f,m,β,col⟩ := p
    letI : Nonempty (Slots f m) := ⟨.inl ⟨0,hp⟩⟩
    exact lintegral_mono fun x => referenceTorus_torusSteinerWeight_mono (R*T L) hab (R • x)
  refine ⟨hη,hη',hρ,hB,δ,M,U,V,Y,hδ,hM,hFinite,hPrice,?_,?_,?_⟩
  · intro p hp
    letI : Nonempty (Slots p.1 p.2.1) := ⟨.inl ⟨0,hp.2.1⟩⟩
    exact (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ' η' hstrong (R • x)).trans
      (hY p hp)
  · filter_upwards [hWin] with L hL hpos
    letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hpos)⟩
    obtain ⟨hV,hU,hCut⟩ := hL hpos
    exact ⟨fun p hp => (hMass L (V L) p hp.2.1 hstrong).trans (hV p hp),
      hU.mono fun N hN => ⟨fun p hp => (hMass L (U ⟨D,L,hpos,N⟩) p hp.2.1 hstrong).trans (hN.1 p hp),hN.2⟩,
      hCut⟩
  · intro p hp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hPeriod p hp)
      (.of_forall fun _ => bot_le) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
    letI : Fact (0 < R*T L) := ⟨mul_pos (inv_pos.mpr (pow_pos zero_lt_two _))
      (mul_pos (packet7InitialRadius_half_pos D) hL)⟩
    simp only [dite_eq_left hL]
    exact hMass L _ p hp.2.1 hsmall

/-- The signed seed and the marked successor admit one degree weight
and one pair of spatial weights for all depths. -/
theorem selectedP267MarkedRowsUpTo_allDepths_of_flatBeta_and_uvGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (κmax Bmin Cflat rFlat dZ : ℝ) (hκmax : 0 < κmax)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201) :
    ∃ B ρmin : ℝ, 0 < B ∧ Bmin ≤ B ∧ 0 < ρmin ∧ ∀ ρ : ℝ, ρmin ≤ ρ →
      ∃ κ κ' d : ℝ, 0 < κ ∧ κ < κ' ∧ κ' ≤ κmax ∧ 0 < d ∧
      ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
        let D := packet7C3SelectedChart P i
        let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
        ∀ (a : Fin 3 → Bool → ℂ),
        (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
          packet7InitialRadius D ≤ gmt20NativeUVRadius N ∧
          (∃ R : ℝ≥0, 0 < R ∧ ‖(g : ℂ)‖ < R ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) R,
            scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
              (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0) ∧
          (∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
            ScalarHistoryRegularity (w L hL N) g (packet9BareProfileFourier F
              (packet9InitialDensity D g)) (jointStop (w L hL N))) ∧
          ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
            logNormalized (packet9PilotAmplitudeHistory (w L hL N) g J 0 0) = ordinary (w L hL N) g 0 L) →
        ∀ cap, 2 ≤ cap → ∀ j, P267MarkedRowsUpTo D g κ κ' ρ B j cap a := by
  obtain ⟨B₀,hB₀,HAll⟩ := selectedP267MarkedRowsUpTo_allDepths_of_seed_and_regularity P D₀
    Cflat rFlat dZ hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let B := max Bmin B₀
  have hB : 0 < B := hB₀.trans_le (le_max_right ..)
  obtain ⟨ρA,hρA,HAll⟩ := HAll B (le_max_right ..)
  obtain ⟨ρS,hρS,HSeed⟩ := selectedP267MarkedRowsUpTo_zero_of_flatBeta_and_uvGuards P D₀
    κmax B Cflat rFlat dZ hκmax hB hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  refine ⟨B,max ρA ρS,hB,le_max_left ..,hρA.trans_le (le_max_left ..),?_⟩
  intro ρ hρ
  obtain ⟨η,dA,hη,hdA,HAll⟩ := HAll ρ ((le_max_left ..).trans hρ)
  obtain ⟨κS,κS',dS,hκS,hκS',hMax,hdS,HSeed⟩ := HSeed ρ ((le_max_right ..).trans hρ)
  let κ' := min η κS
  let κ := κ'/2
  have hκ' : 0 < κ' := lt_min hη hκS
  have hκ : 0 < κ := half_pos hκ'
  have hlt : κ < κ' := half_lt_self hκ'
  have hκ'S : κ' ≤ κS := min_le_right ..
  refine ⟨κ,κ',min dA dS,hκ,hlt,hκ'S.trans (hκS'.le.trans hMax),lt_min hdA hdS,?_⟩
  intro i g hg D w a hGuard cap hCap
  have hSeed := HSeed i g (hg.trans_le (min_le_right ..)) cap a
    (hGuard.mono fun _ hL hpos => (hL hpos).mono fun _ hN => ⟨hN.1,hN.2.1,hN.2.2.2⟩)
  refine HAll i g (hg.trans_le (min_le_left ..)) κ κ' hκ hlt (min_le_left ..) a ?_ cap hCap ?_
  · exact hGuard.mono fun _ hL hpos => (hL hpos).mono fun _ hN => @hN.2.2.1
  · exact hSeed.mono_spatial hκ hlt (hlt.le.trans hκ'S) (hκ'S.trans hκS'.le)

/-- A lower source cap reuses the same word tables and prices. -/
theorem P267MarkedRowsUpTo.mono_sourceCap
    {D : AdaptedInfraredCutoffData} {g κ κ' ρ B : ℝ} {j cap m : ℕ} {a : Fin 3 → Bool → ℂ}
    (h : P267MarkedRowsUpTo D g κ κ' ρ B j cap a) (hm : m ≤ cap) :
    P267MarkedRowsUpTo D g κ κ' ρ B j m a := by
  obtain ⟨hκ,hκ',hρ,hB,δ,M,U,V,Y,hδ,hM,hX,hSmall,hY,hWin,hPer⟩ := h
  have hAct : (∑' p, packet9MarkedEnvelopeActivity m ρ δ j M p) ≤
      ∑' p, packet9MarkedEnvelopeActivity cap ρ δ j M p := by
    apply ENNReal.tsum_le_tsum
    rintro ⟨f,n,β,col⟩
    by_cases hn : Even f ∧ 0 < f ∧ n ≤ m
    · simp [packet9MarkedEnvelopeActivity,hn,hn.2.2.trans hm]
    · simp [packet9MarkedEnvelopeActivity,hn]
  refine ⟨hκ,hκ',hρ,hB,δ,M,U,V,Y,hδ,hM,hAct.trans_lt hX,
    (mul_le_mul' le_rfl hAct).trans_lt hSmall,?_,?_,?_⟩
  · exact fun p hp => hY p ⟨hp.1,hp.2.1,hp.2.2.trans hm⟩
  · filter_upwards [hWin] with L hL hPos
    obtain ⟨hV,hU,hLim⟩ := hL hPos
    refine ⟨fun p hp => hV p ⟨hp.1,hp.2.1,hp.2.2.trans hm⟩,?_,?_⟩
    · filter_upwards [hU] with N hN
      refine ⟨fun p hp => hN.1 p ⟨hp.1,hp.2.1,hp.2.2.trans hm⟩,?_⟩
      unfold P267FlatPreparedJetsUpTo
      intro c T Q b prep K n hn
      exact hN.2 n (hn.trans hm)
    · exact fun p hp => hLim p ⟨hp.1,hp.2.1,hp.2.2.trans hm⟩
  · exact fun p hp => hPer p ⟨hp.1,hp.2.1,hp.2.2.trans hm⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
