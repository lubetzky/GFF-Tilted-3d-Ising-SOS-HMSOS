-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsOnSelected
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsSeed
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
theorem P267MarkedRowsAt.mono_spatial
    {D : AdaptedInfraredCutoffData} {g κ κ' η η' ρ B : ℝ} {j : ℕ}
    {a : Fin 3 → Bool → ℂ} (h : P267MarkedRowsAt D g κ κ' ρ B j a)
    (hη : 0 < η) (hη' : η < η') (hsmall : η ≤ κ) (hstrong : η' ≤ κ') :
    P267MarkedRowsAt D g η η' ρ B j a := by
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

/-- The physical UV ball and the identified ordinary seed give the
guarded cutoff tail consumed by the signed seed and successor. -/
theorem selectedP267MarkedUVGuards_of_physicalBall_and_regularity
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b)
    (ε : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      ∀ (a : Fin 3 → Bool → ℂ),
      (∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        ∀ (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
          ScalarHistoryRegularity (w L hL N) g (packet9BareProfileFourier
            (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop (w L hL N))) →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        packet7InitialRadius D ≤ gmt20NativeUVRadius N ∧
        (∃ R : ℝ≥0, 0 < R ∧ ‖(g : ℂ)‖ < R ∧ ∀ u ∈ Metric.closedBall (0 : ℂ) R,
          scalarPart (gmt20NativeUVWeight (packet7C3Parameters D) packet7C3UVProfile
            (packet7InitialRadius D) packet7Gaussian u L N) ≠ 0) ∧
        (∀ (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
          ScalarHistoryRegularity (w L hL N) g (packet9BareProfileFourier
            (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop (w L hL N))) ∧
        ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          logNormalized (packet9PilotAmplitudeHistory (w L hL N) g J 0 0) = ordinary (w L hL N) g 0 L := by
  obtain ⟨dP,hdP,HP⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε hε hsmall
  let R : ℝ≥0 := R₀/2
  have hR : 0 < R := div_pos hR₀ (by norm_num)
  have hR₀' : R < R₀ := div_lt_self hR₀ (by norm_num)
  have hRreal : 0 < (R : ℝ) := by exact_mod_cast hR
  refine ⟨min dP R,lt_min hdP hRreal,?_⟩
  intro i g hg D w a hReg
  have hP := HP i g (hg.trans_le (min_le_left ..))
  have hgR : ‖(g : ℂ)‖ < (R : ℝ) := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hg.trans_le (min_le_right ..)
  obtain ⟨_,_,_,hWin⟩ := packet9StageZero_eventually_nativeTop D
  have hUV := packet9StageZero_vacuum_of_physicalRescaledBall D hR₀' (hBall i)
  filter_upwards [hWin,hUV,hP,hReg] with L hW hV hP hG hL
  filter_upwards [(hW hL).2,hV hL,hP hL,hG hL] with N hW hV hP hG
  exact ⟨hW.2.1,⟨R,hR,hgR,hV⟩,hG,fun J => (hP J).2 0⟩

/-- The signed seed and the marked successor admit one degree weight
and one pair of spatial weights for all depths. -/
theorem selectedP267MarkedRowsAt_allDepths_of_flatBeta_and_uvGuards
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
          (∀ (F : 𝓢(ReferenceSamplingPlane, ℂ)) (col : Fin 2 → Fin 3),
            ScalarHistoryRegularity (w L hL N) g (packet9BareProfileFourier
              (fun i χ => a (col i) χ • ((L : ℂ) • F)) (packet9InitialDensity D g)) (jointStop (w L hL N))) ∧
          ∀ (J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
            logNormalized (packet9PilotAmplitudeHistory (w L hL N) g J 0 0) = ordinary (w L hL N) g 0 L) →
        ∀ j, P267MarkedRowsAt D g κ κ' ρ B j a := by
  obtain ⟨B₀,hB₀,HAll⟩ := selectedP267MarkedRowsAt_allDepths_of_seed_and_regularity P D₀
    Cflat rFlat dZ hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let B := max Bmin B₀
  have hB : 0 < B := hB₀.trans_le (le_max_right ..)
  obtain ⟨ρA,hρA,HAll⟩ := HAll B (le_max_right ..)
  obtain ⟨ρS,hρS,HSeed⟩ := selectedP267MarkedRowsAt_zero_of_flatBeta_and_uvGuards P D₀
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
  intro i g hg D w a hGuard
  have hSeed := HSeed i g (hg.trans_le (min_le_right ..)) a hGuard
  refine HAll i g (hg.trans_le (min_le_left ..)) κ κ' hκ hlt (min_le_left ..) a ?_ ?_
  · exact hGuard.mono fun _ hL hpos => (hL hpos).mono fun _ hN => hN.2.2.1
  · exact hSeed.mono_spatial hκ hlt (hlt.le.trans hκ'S) (hκ'S.trans hκS'.le)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
