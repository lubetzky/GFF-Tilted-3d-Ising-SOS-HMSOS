-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrenceFromMarkedRows
public import TiltedIsing.Impl.RG.FiniteWindowSignedShellRatioLimit
public import TiltedIsing.Impl.RG.UVPhysicalPeriodBall
public import TiltedIsing.Impl.RG.SelectedFiniteWindowSharedRecurrenceChecklist
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights
import TiltedIsing.Impl.RG.SelectedFiniteWindowScalarHistoryOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowPhysicalVacuumLogOnSelected
import TiltedIsing.Impl.RG.SelectedFiniteWindowAnalyticCutoffFromFlatBeta
import TiltedIsing.Impl.RG.SelectedFiniteWindowUVValueFromPhysicalBall

/-! # The joint selected occurrence passage on the signed ratio ball -/

public section

open Filter
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- A smaller prefactor preserves the incoming smallness condition on
the very same marked tables and cutoff tail. -/
theorem P267MarkedRowsAt.mono_price
    {D : AdaptedInfraredCutoffData} {g κ κ' ρ B B' : ℝ} {j : ℕ}
    {a : Fin 3 → Bool → ℂ} (h : P267MarkedRowsAt D g κ κ' ρ B' j a)
    (hB : 0 < B) (hLe : B ≤ B') : P267MarkedRowsAt D g κ κ' ρ B j a := by
  obtain ⟨hκ,hκ',hρ,_,δ,M,U,V,Y,hδ,hM,hSum,hPrice,hY,hWindow,hPeriod⟩ := h
  exact ⟨hκ,hκ',hρ,hB,δ,M,U,V,Y,hδ,hM,hSum,
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hLe) le_rfl).trans_lt hPrice,hY,hWindow,hPeriod⟩

/-- The prepared ordinary and marked tables give the occurrence passage
on the selected chart with the same ratios as the analytic signed
cutoff read and the tested ratio ball. -/
theorem selectedP267OccurrencePassage_of_flatBeta_and_ratioBall
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε Cflat rFlat dZ : ℝ) (hε : 0 < ε) (hsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat*‖a‖^2*((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201)
    {R₀ : ℝ≥0} (hR₀ : 0 < R₀)
    (hBall : ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D/2)*L →
        ∀ {n : ℕ} (ω : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L ω p R₀)
    (hRatioBall : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ (J : Fin 2 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) (r : ℝ), Packet9FourierSupportedIn r J →
      ∀ j, ∃ δ C, Packet9SignedShellUniformRatioBall (packet7C3SelectedChart P i) g J j δ C)
    (cap : ℝ) :
    ∃ d > (0 : ℝ), d ≤ dZ ∧ P267SelectedOccurrencePassage P d cap Z := by
  obtain ⟨B₀,κ₀,hB₀,hκ₀,HOcc⟩ := selectedP267OccurrenceRows_of_markedRows_and_ratioDifference P
  obtain ⟨B,ρ₀,_,hB,_,HMark⟩ := selectedP267MarkedRowsAt_allDepths_of_flatBeta_and_uvGuards P D₀
    κ₀ B₀ Cflat rFlat dZ hκ₀ hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρ₀ (32*Real.sqrt (384/Real.pi^2))
  obtain ⟨κ,κ',dM,_,hκ',hκCap,hdM,HMark⟩ := HMark ρ (le_max_left ..)
  have hBall₀ (i : W.weights × DressedSourceParameter s.val b) {L : ℝ} (hL : 0 < L)
      (hSide : 1 ≤ (packet7InitialRadius (packet7C3SelectedChart P i)/2)*L) :
      Packet9UVPhysicalRescaledBallAt (packet7C3SelectedChart P i) L
        (Fin.elim0 : Fin 0 → ℤˣ) (Fin.elim0 : Fin 0 → ℤ × ℤ) R₀ :=
    hBall i hL hSide Fin.elim0 Fin.elim0
  obtain ⟨dG,hdG,HG⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε hε hsmall hR₀ hBall₀
  obtain ⟨dR,hdR,HR⟩ := selectedFiniteWindow_scalarHistoryRegularity_of_flatBeta_and_physicalBall P D₀
    ε Cflat rFlat hε hsmall hCflat hrFlat hFlat hR₀ hBall₀
  obtain ⟨dV,hdV,HV⟩ := selectedFiniteWindowPreparedVacuumLog_summable_of_flatBeta_and_ratioPassages
    P D₀ Cflat rFlat dZ hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  obtain ⟨dA,hdA,HA⟩ := selectedFiniteWindow_analyticCutoff_of_flatBeta_and_physicalBall
    P D₀ ε Cflat rFlat dZ hε hsmall hCflat hrFlat hdZ hFlat Z hCut hR₀ hBall
  let d := min dZ (min (min dM dG) (min dR (min dV dA)))
  refine ⟨d,lt_min hdZ (lt_min (lt_min hdM hdG) (lt_min hdR (lt_min hdV hdA))),min_le_left ..,?_⟩
  intro i g hg
  let D := packet7C3SelectedChart P i
  have hgZ := hg.trans_le (min_le_left ..)
  have hgM := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgG := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
  have hgR := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hgV := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hgA := hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  let weights (a b : Bool) (c : Fin 3) : Bool → ℂ :=
    if c = 0 then Pi.single a 1 else if c = 1 then Pi.single b 1 else 0
  have hReg := HR i g hgR
  have hGuard (a b : Bool) := HG i g hgG (weights a b) (by
    filter_upwards [hReg] with L hL hpos
    filter_upwards [hL hpos] with N hN F col
    exact hN _)
  have hMark (j : ℕ) (a b : Bool) : P267MarkedRowsAt D g κ κ' ρ B₀ j (weights a b) :=
    (HMark i g hgM (weights a b) (hGuard a b) j).mono_price hB₀ hB
  refine HOcc i g cap κ κ' ρ (Z i g) (le_max_right ..) (hκ'.le.trans hκCap)
    (fun j => ⟨(hNative i g hgZ j).trans_lt (by norm_num),hPeriod i g hgZ j⟩)
    (hCut i g hgZ) hMark ?_ ?_
  · intro j a b
    filter_upwards [hGuard a b, HV i g hgV j] with L hG hV hpos
    filter_upwards [hG hpos,hV hpos] with N hG hV
    have hModes : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
      intro n hn
      by_contra hm
      exact (not_lt_of_ge (hG.1.trans
        (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hG.1) hpos hm)))
        (Finset.mem_filter.mp hn).2
    exact ⟨hModes,fun F => hG.2.2.1 F ![0,1],hV⟩
  · intro j a b ψ J₁ J₂ hJ
    let J := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1) J₁ J₂
    have hSupport := packet8CoupledProfiles_fourierSupported_of_wardTest hJ a b
    obtain ⟨δ,C,hUniform⟩ := hRatioBall i g hgZ J cap hSupport j
    exact ⟨HA i g hgA J j cap hSupport,
      packet9SignedShell_ratioDifference_tendsto_of_uniformBall D g J j (Z i g)
        (fun k _ => hPeriod i g hgZ k) hUniform⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
