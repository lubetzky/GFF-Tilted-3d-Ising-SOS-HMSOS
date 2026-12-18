-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedRowsOccurrences
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedOccurrenceAssembly
public import TiltedIsing.Impl.RG.SelectedFiniteWindowOccurrenceRatioAssembly
import TiltedIsing.Impl.RG.FiniteWindowTwoSourceSignedDictionary

/-! # Physical occurrence rows from the prepared marked recurrence -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology SchwartzMap

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Prepared words at every depth supply the priced physical and plane
occurrence tables. The signed physical read uses the restricted ordered
pair on the same cutoff rows and the moving ratio limit. -/
theorem selectedP267OccurrenceRows_of_markedRows_and_ratioDifference
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ B κ₀ : ℝ, 0 < B ∧ 0 < κ₀ ∧
    ∀ (i : W.weights × DressedSourceParameter s.val b) (g cap κ κ' ρ : ℝ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet7InitialRadius D
      let Q := packet7C3Parameters D
      let w (L : ℝ) (hL : 0 < L) (N : ℕ) : Window := ⟨D,L,hL,N⟩
      let weights (a b : Bool) (c : Fin 3) : Bool → ℂ :=
        if c = 0 then Pi.single a 1 else if c = 1 then Pi.single b 1 else 0
      let profiles a b := packet8CoupledProfiles (Pi.single a 1) (Pi.single b 1)
      let bare a b J₁ J₂ := packet9BareProfileFourier (profiles a b J₁ J₂) (packet9InitialDensity D g)
      let value j L a b J₁ J₂ := gmt20SignedShellScalar Q packet7C3UVProfile c packet7Gaussian (g : ℂ)
        (fun k => Z k L) (bare a b J₁ J₂) j L
      32 * Real.sqrt (384 / Real.pi^2) ≤ ρ → κ ≤ κ₀ →
      (∀ j, ‖nativeStepRatio D g j‖ < 1/4 ∧ Tendsto (Z j) atTop (𝓝 (nativeStepRatio D g j))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, Tendsto (fun N => zAt (w L hL N) g j) atTop (𝓝 (Z j L))) →
      (∀ j a b, P267MarkedRowsAt D g κ κ' ρ B j (weights a b)) →
      (∀ j a b, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        irModes c L ⊆ irModes (gmt20NativeUVRadius N) L ∧
        (∀ F : 𝓢(ReferenceSamplingPlane, ℂ), ScalarHistoryRegularity (w L hL N) g
          (packet9BareProfileFourier
            (fun (k : Fin 2) χ => weights a b (![0,1] k) χ • ((L : ℂ) • F))
            (packet9InitialDensity D g)) (jointStop (w L hL N))) ∧
        Summable (fun n => ‖scalarPart (stepLogCoefficient (Q.shellCovariance c L j (zAt (w L hL N) g j))
          (substitute (gmt20NativeShellInput Q c L (zAt (w L hL N) g j)
            (logNormalized (packet9PilotAmplitudeHistory (w L hL N) g
              (Fin.elim0 : Fin 0 → Bool → 𝓢(ReferenceSamplingPlane, ℂ)) 0 j)))) n)‖)) →
      (∀ j a b ψ J₁ J₂, Packet8WardTestProfiles (packet8NativeBall cap) ψ J₁ J₂ →
        (∀ᶠ L : ℝ in atTop, AnalyticAt ℂ (value j L a b J₁ J₂) 0 ∧ ∀ hL : 0 < L,
          (∀ᶠ N : ℕ in atTop, AnalyticAt ℂ (shell (w L hL N) g (bare a b J₁ J₂) j) 0) ∧
          Tendsto (fun N => gmt20MixedDerivative (shell (w L hL N) g (bare a b J₁ J₂) j))
            atTop (𝓝 (gmt20MixedDerivative (value j L a b J₁ J₂)))) ∧
        Tendsto (fun L => packet9ShellScalarAt D g (profiles a b J₁ J₂) j L -
          gmt20MixedDerivative (value j L a b J₁ J₂)) atTop (𝓝 0)) →
      P267OccurrenceRows D g cap Z := by
  classical
  obtain ⟨B,κ₀,hB,hκ₀,H⟩ := selectedP267PhysicalOccurrences_of_markedRows P
  refine ⟨B,κ₀,hB,hκ₀,?_⟩
  intro i g cap κ κ' ρ Z D c Q w weights profiles bare value hρ hκ hNative hRatios hMarked hRegular hAnalytic
  choose U V Y e he hY hPeriod hCut using fun j a b => H i g j κ κ' ρ (weights a b) (Z j)
    hρ hκ (hMarked j a b) (hNative j).1 (hNative j).2 (hRatios j)
  let col : Fin 2 → Fin 3 := ![0,1]
  let restrict (A : SelectedP180ScalarOccurrence → VM 0 2) (o : SelectedP180ScalarOccurrence) :=
    if o.1 = col then A o else 0
  let terms (j : ℕ) (a b : Bool) (L : ℝ) (N : ℕ) :=
    if hL : 0 < L then restrict
      (selectedP180FiniteWindowOccurrenceTerm (w L hL N) g j (U j a b (w L hL N))) else 0
  refine p267OccurrenceRows_of_cutoffRead_and_ratioDifference D g cap Z terms
    (fun j a b L => restrict (V j a b L)) (fun j a b => restrict (Y j a b)) e he ?_ ?_ ?_ ?_
    (fun j a b ψ J₁ J₂ h => (hAnalytic j a b ψ J₁ J₂ h).1) ?_
    (fun j a b ψ J₁ J₂ h => (hAnalytic j a b ψ J₁ J₂ h).2)
  · intro j a b o
    by_cases ho : o.1 = col
    · simpa only [restrict,if_pos ho] using hY j a b o
    · simp [restrict,ho]
  · intro j a b
    filter_upwards [hCut j a b,eventually_gt_atTop (0 : ℝ)] with L hL hpos o
    by_cases ho : o.1 = col
    · simpa only [restrict,if_pos ho] using (hL hpos).1 o
    · simp [restrict,ho]
  · intro j a b o
    by_cases ho : o.1 = col
    · simpa only [restrict,if_pos ho] using hPeriod j a b o
    · simpa only [restrict,if_neg ho,VectorMeasure.etvDist_self] using tendsto_const_nhds
  · intro j a b
    filter_upwards [hCut j a b,eventually_gt_atTop (0 : ℝ)] with L hL hpos
    refine ⟨?_,?_⟩
    · filter_upwards [(hL hpos).2.1] with N hN o
      by_cases ho : o.1 = col
      · simpa only [terms,dite_eq_left hpos,restrict,if_pos ho] using hN.1 o
      · simp [terms,hpos,restrict,ho]
    · intro o
      by_cases ho : o.1 = col
      · simpa only [terms,dite_eq_left hpos,restrict,if_pos ho] using (hL hpos).2.2 o
      · simp [terms,hpos,restrict,ho]
  · intro j a b ψ J₁ J₂ hJ
    filter_upwards [hCut j a b,hRegular j a b,packet8_fixedShell_eventually_lt_jointStop D j]
      with L hL hR hStop
    intro hpos
    filter_upwards [(hL hpos).2.1,hR hpos] with N hN hR
    have hJstop := hStop hpos N
    letI : Fact (0 < c/2*L) := ⟨mul_pos (packet7InitialRadius_half_pos D) hpos⟩
    have hMass : (∑' o, (selectedP180FiniteWindowOccurrenceTerm (w L hpos N) g j
        (U j a b (w L hpos N)) o).variation univ) ≠ ⊤ :=
      ne_top_of_le_ne_top (he j a b) (ENNReal.tsum_le_tsum hN.1)
    have hRead := packet8_periodicOccurrence_hasSum_restrictColour_of_wardTests
      (w L hpos N) g j hJstop (U j a b (w L hpos N)) (weights a b) col hJ
      hN.2.1 hR.1 hN.2.2 hR.2.1 hR.2.2 hMass
    have h₀ : weights a b (col 0) = Pi.single a 1 := by simp [weights,col]
    have h₁ : weights a b (col 1) = Pi.single b 1 := by simp [weights,col]
    simpa only [terms,dite_eq_left hpos,restrict,profiles,bare,h₀,h₁] using hRead

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
