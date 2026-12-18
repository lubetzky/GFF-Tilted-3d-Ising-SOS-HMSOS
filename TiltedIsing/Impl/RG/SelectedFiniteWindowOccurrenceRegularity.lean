-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTelescopeStep
public import TiltedIsing.Impl.RG.FiniteWindowStagedVacuaOnSelected
import TiltedIsing.Impl.RG.FiniteWindowJointStopPhysicalVacua
import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedRatioGuards
import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedProducedCap

/-! # Physical-window regularity for the selected occurrence reads -/

public section

open Filter TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open Packet7R1 TwoRun.PlaneContract

/-- Physical regularity on the source-free history supplies the
telescope guards for every Fourier profile on that window. -/
theorem packet9_telescopeRegularity_of_sourceFree
    (w : Window) (g : ℝ) (H : ℕ)
    (h : Packet9TelescopeRegularity w g (0 : Fourier 0) H)
    {m : ℕ} (F : Fourier m) : Packet9TelescopeRegularity w g F H := by
  refine ⟨?_,h.rescale,h.guard,?_⟩
  · intro j hj
    rw [packet9_W_zero_eq_of_zero w g F (0 : Fourier 0) j]
    exact h.vacuum j hj
  · rw [packet9_W_zero_eq_of_zero w g F (0 : Fourier 0) H]
    exact h.terminal

/-- The full scalar history regularity follows from the physical
telescope guards and the auxiliary ordinary convergence data. -/
theorem packet9_scalarHistoryRegularity_of_telescope
    (w : Window) (g : ℝ) {m : ℕ} (F : Fourier m) (H : ℕ)
    (h : Packet9TelescopeRegularity w g F H)
    (hDensity : ∀ ω : ℤˣ, packet9InitialDensity w.D g ω ≠ 0)
    (hSeed : ∀ᶠ B : ℝ in atTop, ∀ S : Finset (Fin (4 * irDim (packet7InitialRadius w.D) B)),
      Summable (fun r : ℕ => (g : ℂ) ^ r * seedCoeff w B r S))
    (hLocal : ∀ j ≤ H, LocalValuesConverge (packet7InitialRadius w.D) (ordinary w g j))
    (hVac : ∀ j < H, ∀ᶠ B : ℝ in atTop,
      scalarPart (step w B j (zAt w g j) (ordinary w g j B)) ≠ 0)
    (hRatio : ∀ j < H, ‖zAt w g j‖ < 1) :
    ScalarHistoryRegularity w g F H := by
  refine ⟨hDensity,hSeed,hLocal,packet9_finitePartition_ne_zero_of_telescopeRegularity w g F H h,
    h.vacuum,hVac,h.rescale,h.guard,?_,h.terminal,
    packet9_fullLogRatio_analytic_of_telescopeRegularity w g F H h,
    packet9_logRatio_analytic_of_vacuum w g F 0 (fun j hj => h.vacuum j (hj.trans (Nat.zero_le H))),
    ?_,packet9_terminal_analytic_of_vacuum w g F H h.vacuum h.terminal⟩
  · exact fun j hj => Eventually.of_forall fun B n =>
      packet7C3_ratioGuard _ _ j _ (hRatio j hj)
        (adaptedMode B ((irEquiv (packet7InitialRadius w.D) B).symm n).1.1)
  · intro j hj
    have hv : ∀ i ≤ j + 1, scalarPart (W w g F i 0) ≠ 0 :=
      fun i hi => h.vacuum i (hi.trans (Nat.succ_le_of_lt hj))
    exact ⟨packet9_logRatio_analytic_of_vacuum w g F (j+1) hv,
      packet9_shell_analytic_of_vacuum w g F j hv⟩

/-- The selected flat-beta bound and UV vacuum ball give the physical
telescope regularity on one large-period, large-cutoff tail for all
Fourier profiles. -/
theorem packet9_selectedJointStopTelescope_of_flatBeta_and_physicalBall
    {Ws : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {v : ℝ // 0 < v}} (P : VacuumPacketOneMember Ws support s b)
    (D₀ : AdaptedInfraredCutoffData)
    (ε Cflat rFlat : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat)
    (hFlat : ∀ (i : Ws.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ),
      ‖a‖ < rFlat → ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j
        (fun _ => a)‖ ≤ Cflat * ‖a‖^2 * ((2 : ℝ)^(-(1/2 : ℝ)))^j)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : Ws.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        Packet9UVPhysicalRescaledBallAt D L (Fin.elim0 : Fin 0 → ℤˣ)
          (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀) :
    ∃ d > (0 : ℝ), ∀ (i : Ws.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
        let w : Window := ⟨D,L,hL,M⟩
        (∀ j < jointStop w, ‖zAt w g j‖ ≤ 1/201) ∧
          ∀ {m : ℕ} (F : Fourier m), Packet9TelescopeRegularity w g F (jointStop w) := by
  let H := 20 * Real.sqrt stagedWordConst
  have hH : 0 ≤ H := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  obtain ⟨κ,dC,C,hκ,hdC,hC,HC⟩ := selectedStagedOrdinaryCap_of_flatBeta P D₀
    ε hε hsmall H hH Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨dG,hdG,HG⟩ := selectedStagedStoppedIncomingRatioGuards_of_flatBeta P D₀
    Cflat rFlat hCflat hrFlat hFlat
  obtain ⟨t,ht,dV,hdV,HV⟩ := packet9JointStopVacua_on_selected_of_physicalBall_and_ordinaryCap P hR₀ hBall
  obtain ⟨dT,hdT,HT⟩ := packet9JointStopTerminalVacuum_on_selected_of_guards_and_vacua P
  let dCap := t / (C + 1)
  have hdCap : 0 < dCap := div_pos ht (by linarith)
  refine ⟨min (min dC dCap) (min dG (min dV dT)),
    lt_min (lt_min hdC hdCap) (lt_min hdG (lt_min hdV hdT)), ?_⟩
  intro i g hg D
  have hgC := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgCap := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgG := hg.trans_le ((min_le_right ..).trans (min_le_left ..))
  have hgV := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgT := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..)))
  have htCap : C * |g| ≤ t := by
    have h := (lt_div_iff₀ (show 0 < C+1 by linarith)).mp hgCap
    nlinarith only [h,abs_nonneg g]
  let J : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ) := Fin.elim0
  have hG := HG i g hgG
  have hStep : ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ M : ℕ in atTop,
      StagedStepGuards ⟨D,L,hL,M⟩ g := by
    filter_upwards [hG] with L hL hpos
    filter_upwards [hL hpos] with M hM j hj
    exact ⟨(hM j hj).trans (by norm_num),hM (j+1)⟩
  have hCap : Packet9StagedOrdinaryCap D g J H κ t := by
    filter_upwards [HC i g hgC] with L hL hpos
    filter_upwards [hL hpos] with M hM w j hj
    exact (hM _ j hj).trans (ENNReal.ofReal_le_ofReal htCap)
  have hgPhys := packet9JointStopGuards_of_stagedStepGuards D g J hStep
  have hVac := HV i g J H κ t hgV le_rfl hκ.le le_rfl hStep hCap
  have hTerm := HT i g hgT J hgPhys hVac
  filter_upwards [hG,hgPhys,hVac,hTerm] with L hG hP hV hT hpos
  filter_upwards [hG hpos,hP hpos,hV hpos,hT hpos] with M hG hP hV hT
  intro w
  refine ⟨hG,fun F => packet9_telescopeRegularity_of_sourceFree w g (jointStop w) ?_ F⟩
  have hJ : packet9BareProfileFourier J (packet9InitialDensity D g) = (0 : Fourier 0) :=
    funext fun i => Fin.elim0 i
  rw [hJ] at hV hT
  exact ⟨hV,hP.1,hP.2,hT⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
