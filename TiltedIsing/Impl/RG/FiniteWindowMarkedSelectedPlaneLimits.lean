-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowMarkedRowsSelectedUpTo
public import TiltedIsing.Impl.RG.FiniteWindowMarkedOccurrenceFromRows
public import TiltedIsing.Impl.RG.FiniteWindowMarkedPeriodTestLimit
public import TiltedIsing.Impl.RG.SelectedFiniteWindowNativeRatioPassages
import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsWeights

/-! # The all-order plane shell limits on the selected ratio trace -/

public section

open Filter MeasureTheory TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann
open Packet7R1 GMT20Parameters TwoBlock
open scoped ENNReal NNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- On the same selected trace, the physical UV ball and finite-window
regularity let the ordinary and all marked sectors share a coupling window.
The vacuum logarithm and the scalar-history guards are on the ordinary
physical trajectory. Every positive source order uses that window. -/
theorem selectedP267OccurrenceRowsM_and_planeLimits_of_flatBeta_and_readGuards
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (D₀ : AdaptedInfraredCutoffData)
    (ε Cflat rFlat dZ : ℝ) (hε : 0 < ε) (hεsmall : Real.sqrt 1000 * ε ≤ 1/64)
    (hCflat : 0 ≤ Cflat) (hrFlat : 0 < rFlat) (hdZ : 0 < dZ)
    (hFlat : ∀ (i : W.weights × DressedSourceParameter s.val b) (j : ℕ) (a : ℂ), ‖a‖ < rFlat →
      ‖coefficientRgComplexReferencePrefixBeta (packet7C3SelectedChart P i) j (fun _ => a)‖ ≤
        Cflat * ‖a‖^2 * ((2 : ℝ)^(-(1/2 : ℝ)))^j)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (hCut : P267RatioCutoffPassage P dZ Z) (hPeriod : P267RatioPeriodPassage P dZ Z)
    (hNative : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ j, ‖nativeStepRatio (packet7C3SelectedChart P i) (g : ℂ) j‖ ≤ 1/201)
    {σ : ℝ≥0} (hσ : 0 < σ)
    (hPhysical : ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ {L : ℝ}, 0 < L → 1 ≤ (packet7InitialRadius D / 2) * L →
        ∀ {n : ℕ} (w : Fin n → ℤˣ) (p : Fin n → ℤ × ℤ), Packet9UVPhysicalRescaledBallAt D L w p σ)
    (hBall : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dZ →
      ∀ {m : ℕ}, 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ},
        Packet9FourierSupportedIn r J → ∀ j, ∃ δ K : ℝ,
          Packet9SignedShellUniformRatioBall (packet7C3SelectedChart P i) g J j δ K)
    {dReg dVac : ℝ} (hdReg : 0 < dReg) (hdVac : 0 < dVac)
    (hReg : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dReg →
      ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let w : Window := ⟨packet7C3SelectedChart P i,L,hL,N⟩
        ∀ {m : ℕ} (F : Fourier m), ScalarHistoryRegularity w g F (jointStop w))
    (hVac : ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < dVac →
      ∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        let D := packet7C3SelectedChart P i
        let c := packet7InitialRadius D
        let P := packet7C3Parameters D
        let w : Window := ⟨D,L,hL,N⟩
        let z := zAt w g j
        Summable (fun n => ‖scalarPart (stepLogCoefficient (P.shellCovariance c L j z)
          (substitute (gmt20NativeShellInput P c L z
            (logNormalized (packet9PilotAmplitudeHistory w g
              (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) :
    ∃ d > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b) (g : ℝ), |g| < d →
      let D := packet7C3SelectedChart P i
      P267OccurrenceRowsM D g (Z i g) ∧
      ∀ {m : ℕ}, 0 < m → ∀ (J : Fin m → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) {r : ℝ},
        Packet9FourierSupportedIn r J → Packet9PlaneShellLimits D g J := by
  obtain ⟨C,hC,hOcc⟩ := p267OccurrenceRowsM_of_markedRowsUpTo P
  obtain ⟨B,ρmin,hB,hCB,hρmin,hRows⟩ :=
    selectedP267MarkedRowsUpTo_allDepths_of_flatBeta_and_uvGuards P D₀ 1 C Cflat rFlat dZ
      one_pos hCflat hrFlat hdZ hFlat Z hCut hPeriod hNative
  let ρ := max ρmin (32 * Real.sqrt (384 / Real.pi^2))
  obtain ⟨κ,κ',dA,_,_,_,hdA,hRows⟩ := hRows ρ (le_max_left ..)
  obtain ⟨dG,hdG,hGuard⟩ := selectedP267MarkedUVGuards_of_physicalBall_and_regularity P ε
    hε hεsmall hσ (fun i L hL hSide => hPhysical i hL hSide Fin.elim0 Fin.elim0)
  let d := min (min dA dG) (min (min dZ σ.val) (min dReg dVac))
  refine ⟨d,lt_min (lt_min hdA hdG) (lt_min (lt_min hdZ (by exact_mod_cast hσ)) (lt_min hdReg hdVac)),?_⟩
  intro i g hg D
  have hgA := hg.trans_le ((min_le_left ..).trans (min_le_left ..))
  have hgG := hg.trans_le ((min_le_left ..).trans (min_le_right ..))
  have hgZ := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_left ..)))
  have hgσ : ‖(g : ℂ)‖₊ < σ := by
    have h := hg.trans_le ((min_le_right ..).trans ((min_le_left ..).trans (min_le_right ..)))
    exact_mod_cast (show ‖(g : ℂ)‖ < (σ : ℝ) by simpa [Complex.norm_real, Real.norm_eq_abs] using h)
  have hRegular := hReg i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))))
  have hVacuum := hVac i g (hg.trans_le ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  let a (col : Fin 3) (χ : Bool) : ℂ := if col = packet9MarkedChiralityColour χ then 1 else 0
  have hG := hGuard i g hgG a
    (hRegular.mono fun L hL hpos => (hL hpos).mono fun N hN B col => hN _)
  have hSeed := hG.and hRegular
  have hAll := hRows i g hgA a (hSeed.mono fun L hL hPos =>
    ((hL.1 hPos).and (hL.2 hPos)).mono fun _ hN =>
      ⟨hN.1.1,hN.1.2.1,fun {_} F => hN.2 (packet9BareProfileFourier F (packet9InitialDensity D g)),hN.1.2.2.2⟩)
  have hBounds := hNative i g hgZ
  have hLimits := hPeriod i g hgZ
  have hRowsM : P267OccurrenceRowsM D g (Z i g) := by
    refine hOcc i g (Z i g) κ κ' ρ B hCB (le_max_right ..) hgσ
      (fun j => (hBounds j).trans_lt (by norm_num)) hLimits (hCut i g hgZ) (hPhysical i)
      (fun {_} hm J {r} hJ => hBall i g hgZ hm J (r := r) hJ) ?_ ?_
    · intro j
      have hStop := packet8_fixedShell_eventually_lt_jointStop D j
      filter_upwards [hG,hRegular,hVacuum j,hStop] with L hG hReg hVac hStop hL
      filter_upwards [hG hL,hReg hL,hVac hL] with N hG hReg hVac
      have hMode := hG.1
      have hIR : irModes (packet7InitialRadius D) L ⊆ irModes (gmt20NativeUVRadius N) L := by
        intro k hk
        by_contra hn
        exact (not_lt_of_ge (hMode.trans
          (le_planeNorm_of_not_mem_irModes ((packet7InitialRadius_pos D).trans_le hMode) hL hn)))
          (Finset.mem_filter.mp hk).2
      exact ⟨hStop hL N,hIR,fun {_} F => hReg (packet9BareProfileFourier F (packet9InitialDensity D g)),hVac⟩
    · intro m hm j
      exact (hAll (max 2 m) (le_max_left ..) j).mono_sourceCap (le_max_right ..)
  exact ⟨hRowsM,fun {_} hm J {r} hJ => packet9PlaneShellLimits_of_occurrenceRowsM D g (Z i g) hm J (r := r) hJ hLimits
    (hBall i g hgZ hm J (r := r) hJ) hRowsM⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
