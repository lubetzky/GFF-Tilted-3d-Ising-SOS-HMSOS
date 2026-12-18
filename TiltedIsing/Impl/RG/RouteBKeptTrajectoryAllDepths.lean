-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBKeptTrajectorySeed
public import TiltedIsing.Impl.RG.RouteBKeptTrajectoryStep
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsAllDepthsUpTo
public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsSeedUpTo
public import TiltedIsing.Impl.RG.FiniteWindowStagedInitialVacuum
import TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinaryPilotHistory
import TiltedIsing.Impl.RG.FiniteWindowStagedInitialWindow
import all TiltedIsing.Impl.RG.SelectedFiniteWindowOrdinarySuccessorOnSelected

/-! # Compatible weights for the seed and the marked successor -/

public section

open Filter MeasureTheory
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

private theorem existsTrajectory_of_levels
    {D : AdaptedInfraredCutoffData} {g κ κ' ρ B : ℝ} {cap : ℕ} {a : Fin 3 → Bool → ℂ}
    (S : RouteBKeptLevel D g κ κ' ρ B 0 cap a)
    (ordinary : ℕ → ∀ q : SectorWord 0, VM q.1 0)
    (hSeedOrd : ∀ q : SectorWord 0, S.plane q.1 0 q.2.1 q.2.2 = ordinary 0 q)
    (hOrdSteps : ∀ j, RouteBKeptOrdinaryStep D g j (finiteWindowOrdinaryAsPlaneWords (ordinary j))
      (finiteWindowOrdinaryAsPlaneWords (ordinary (j+1)))) :
    let Level (j : ℕ) :=
      {A : RouteBKeptLevel D g κ κ' ρ B j cap a //
        ∀ q : SectorWord 0, A.plane q.1 0 q.2.1 q.2.2 = ordinary j q}
    (∀ j (A : Level j), ∃ A' : Level (j+1),
      Nonempty (RouteBKeptMarkedStep D g j cap A.val.plane A'.val.plane)) →
    ∃ T : RouteBKeptTrajectory D g κ κ' ρ B cap a, T.plane 0 = S.plane := by
  intro Level hAdvance
  let A : ∀ j, Level j := Nat.rec ⟨S,hSeedOrd⟩ (fun j A => (hAdvance j A).choose)
  let step (j : ℕ) : RouteBKeptMarkedStep D g j cap (A j).val.plane (A (j+1)).val.plane :=
    Classical.choice (hAdvance j (A j)).choose_spec
  refine ⟨⟨fun j => (A j).val.cutoff,fun j => (A j).val.period,fun j => (A j).val.plane,
    fun j => (A j).val.rows,?_,fun j => (step j).unary,fun j => (step j).unary_signed,
    fun h j => (step j).unary_diagonal h,fun j => (step j).marked,fun j => (step j).marked_signed,
    fun j => (step j).marked_diagonal⟩,rfl⟩
  intro j
  have h₀ : (fun q : SectorWord 0 => (A j).val.plane q.1 0 q.2.1 q.2.2) = ordinary j :=
    funext (A j).property
  have h₁ : (fun q : SectorWord 0 => (A (j+1)).val.plane q.1 0 q.2.1 q.2.2) = ordinary (j+1) :=
    funext (A (j+1)).property
  change RouteBKeptOrdinaryStep D g j (A j).val.plane (A (j+1)).val.plane
  unfold RouteBKeptOrdinaryStep
  rw [h₀,h₁]
  exact hOrdSteps j

/-- On the physical flat-beta disc, iterate one capped prepared table from the
UV seed. The ordinary seed and successor tables use one signed ordinary run. -/
theorem routeB_keptTrajectory_of_flatBeta_and_uvGuards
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
        ∀ cap, 2 ≤ cap → ∃ T : RouteBKeptTrajectory D g κ κ' ρ B cap a,
          RouteBKeptSeedRead D g cap a (T.plane 0) := by
  obtain ⟨B₀, Γ, η, hB₀, hΓ, hη, HStep⟩ :=
    routeB_keptLevel_succ_of_ordinaryTable_and_readGuards P
  obtain ⟨Γv, θ, _, hθ, HLog⟩ :=
    selectedFiniteWindowPreparedVacuumLog_summable_of_ordinarySuccessorTable P
  let ε₀ : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have hε₀ : 0 < ε₀ := by dsimp [ε₀]; positivity
  have hsmall₀ : Real.sqrt 1000 * ε₀ ≤ 1/64 := by
    dsimp [ε₀]
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  obtain ⟨d₀, hd₀, HZero⟩ := selectedFiniteWindow_pilotZero_eq_ordinary_on_disc P ε₀ hε₀ hsmall₀
  let B := max Bmin B₀
  have hB : 0 < B := hB₀.trans_le (le_max_right ..)
  let ε := min (1/(4*B)) (1/(2*θ))
  have hε : 0 < ε := lt_min (by positivity) (by positivity)
  obtain ⟨ρS, hρS, HSeed⟩ := routeB_keptSeedAndOrdinary_of_flatBeta_and_uvGuards P D₀
    (min κmax η) B Cflat rFlat dZ ε (lt_min hκmax hη) hB hε (min_le_left ..)
    hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let ρmin := max ρS (max (16*Real.sqrt Γ) (16*Real.sqrt Γv))
  refine ⟨B,ρmin,hB,le_max_left ..,hρS.trans_le (le_max_left ..),?_⟩
  intro ρ hρmin
  have hρS' : ρS ≤ ρ := (le_max_left ..).trans hρmin
  obtain ⟨κ,κ',dS,hκ,hκ',hκη,hdS,HSeed⟩ := HSeed ρ hρS'
  refine ⟨κ,κ',min dS (min d₀ dZ),hκ,hκ',hκη.trans (min_le_left ..),
    lt_min hdS (lt_min hd₀ hdZ),?_⟩
  intro i g hg D w a hGuard cap hCap
  have hρ := hρS.trans_le hρS'
  have hρΓ : 16*Real.sqrt Γ ≤ ρ := (le_max_left ..).trans ((le_max_right ..).trans hρmin)
  have hρΓv : 16*Real.sqrt Γv ≤ ρ := (le_max_right ..).trans ((le_max_right ..).trans hρmin)
  have hgZ := hg.trans_le ((min_le_right ..).trans (min_le_right ..))
  have hBounds := hNative i g hgZ
  have hLimit := hPeriod i g hgZ
  have hCutoff := hCut i g hgZ
  have hPilot := HZero i g (hg.trans_le ((min_le_right ..).trans (min_le_left ..)))
  obtain ⟨S,O,hOrd,hSeedOrd,hPinned,hOrdSteps⟩ := HSeed i g (hg.trans_le (min_le_left ..)) cap a
    (hGuard.mono fun _ hL hpos => (hL hpos).mono fun _ hN => ⟨hN.1,hN.2.1,hN.2.2.2⟩)
  let Level (j : ℕ) :=
    {A : RouteBKeptLevel D g κ κ' ρ B j cap a //
      ∀ q : SectorWord 0, A.plane q.1 0 q.2.1 q.2.2 = (O j).plane q}
  have hAdvance (j : ℕ) (A : Level j) : ∃ A' : Level (j+1),
      Nonempty (RouteBKeptMarkedStep D g j cap A.val.plane A'.val.plane) := by
    have hθcap : ENNReal.ofReal θ * (∑' p, envelopeActivity ρ 1 j (O j).price p) ≤
        (2 : ℝ≥0∞)⁻¹ := by
      refine (mul_le_mul' le_rfl ((hOrd j).le.trans
        (ENNReal.ofReal_le_ofReal (min_le_right ..)))).trans ?_
      rw [← ENNReal.ofReal_mul hθ.le]
      have hEq : θ*(1/(2*θ)) = (2 : ℝ)⁻¹ := by field_simp
      rw [hEq,ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),ENNReal.ofReal_ofNat]
    have hG := MarkedSuccessor.cutoff_guards_of_ratioPassages D g j (Z i g) hBounds hLimit hCutoff
    have hV := HLog i g j κ κ' ρ (hκ.trans hκ').le hρ hρΓv (O j) hθcap (by
      filter_upwards [hG,hPilot] with L hG hP hL
      filter_upwards [(hG hL).2.2.2.2,hP hL] with N hN hP
      exact ⟨hN.1,(hP Fin.elim0).2 j⟩)
    have hFourth : ε ≤ 1/(2*B) :=
      (min_le_left ..).trans (div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith))
    have hOsmall : (∑' p, envelopeActivity ρ 0 (j+1) (O (j+1)).price p) <
        ENNReal.ofReal (1/(2*B)) :=
      ((ENNReal.tsum_le_tsum (envelopeActivity_zero_le_one ρ (j+1) (O (j+1)).price)).trans_lt
        (hOrd (j+1))).trans_le (ENNReal.ofReal_le_ofReal hFourth)
    have hRead : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨D,L,hL,N⟩
        let c := packet7InitialRadius D
        let Q := packet7C3Parameters D
        let z := zAt w g j
        (∀ J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ),
          logNormalized (packet9PilotAmplitudeHistory w g J 0 (j+1)) = ordinary w g (j+1) L) ∧
        (∀ {m : ℕ} (F : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)),
          ScalarHistoryRegularity w g (packet9BareProfileFourier F
            (packet9InitialDensity D g)) (jointStop w)) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput Q c L z (logNormalized (packet9PilotAmplitudeHistory w g
            (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖) := by
      filter_upwards [hPilot,hGuard,hV] with L hP hR hV hL
      filter_upwards [hP hL,hR hL,hV hL] with N hP hR hV
      exact ⟨fun J => (hP J).2 (j+1),
        fun {_} F => hR.2.2.1 F,hV⟩
    obtain ⟨A',hA',hStep⟩ := HStep B (le_max_right ..) i g j cap hCap κ κ' ρ
      hκ hκ' (hκη.trans (min_le_right ..)) hρ hρΓ a (Z i g) hBounds hLimit hCutoff A.val
      (O (j+1)) hOsmall hRead
    exact ⟨⟨A',hA'⟩,hStep⟩
  obtain ⟨T,hSeed⟩ := existsTrajectory_of_levels S (fun j => (O j).plane) hSeedOrd hOrdSteps hAdvance
  refine ⟨T,?_⟩
  rw [hSeed]
  exact hPinned

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
