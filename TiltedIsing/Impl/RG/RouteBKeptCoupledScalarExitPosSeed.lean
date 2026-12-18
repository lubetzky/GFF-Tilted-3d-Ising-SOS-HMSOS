-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagSelectedH3
public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryTransfer
public import TiltedIsing.Impl.RG.RouteBKeptTrajectory
public import TiltedIsing.Impl.RG.RouteBSelectedScalarProfileMatching
public import TiltedIsing.Impl.RG.RouteBReferencePlaneSeed
import all TiltedIsing.Impl.RG.RouteBKeptCoupledScalarExit
import TiltedIsing.Impl.RG.RouteBSelectedExitOfColourOrderSums
import TiltedIsing.Impl.RG.RouteBReferencePhysicalPeriodicExit

/-! # The physical scalar exit with positive-field seed agreement -/

public section

open Filter MeasureTheory Set TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann
open scoped BigOperators ENNReal SchwartzMap Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Height

/-- The physical shell exit on the coupled kept words with seed agreement
restricted to strictly positive field degrees. -/
theorem routeB_keptCoupledScalarExit_of_windowGuards_posSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) :
    ∃ C₀ > (0 : ℝ), ∀ (i : W.weights × DressedSourceParameter s.val b)
      (g κ κ' ρword B ρ : ℝ) (cap : ℕ) (hCap : 2 ≤ cap)
      (cL : Fin 3 → Fin 2 → ℂ) (Z : ℕ → ℝ → ℂ),
      let D := packet7C3SelectedChart P i
      let c := packet9ChiralityTransport D cL
      C₀ ≤ B → 32 * Real.sqrt (384 / Real.pi^2) ≤ ρword →
      (∀ j, ‖nativeStepRatio D g j‖ < 1/4 ∧ Tendsto (Z j) atTop (𝓝 (nativeStepRatio D g j))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z j L))) →
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) →
      ∀ (Tk : RouteBKeptTrajectory D g κ κ' ρword B cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0)),
      (∀ j, RouteBPhysicalWitnessAt D g Z j 2 (by decide) (Tk.period j) (Tk.plane j)) →
      let Y j := routeBScalarCoupledWords (Tk.plane j) c
      (∀ j col, (∑' o : SelectedP180ShapeHistory,
        (selectedP180PlaneOccurrenceTerm D g j (Y j) col (.inr 1) o).variation univ) ≠ ⊤) ∧
      ∀ (V : RouteBReferenceOrders)
        (hfin : ∀ f m hf χ α, (∑' n, (((g : ℂ) /
          (packet7C3Parameters D).discriminant)^n • V f m hf χ α n).variation univ) ≠ ⊤),
        V.PinnedViaUV D →
        ∀ (T Uord : State) (k w C : ℝ),
          (∀ f, 0 < f → T 0 f = packet9RouteBReferencePlaneSeed D g cL V hfin f) →
          (∀ j, RouteBReceiverLocalizedAt D g k w C 2 T Uord j) →
          ∀ κV : ℝ, 0 ≤ κV →
          let R j := receiverWords D g c j (T j)
          absoluteRowsTaylorLocalized D g κV R →
          (∀ j col, IsFiniteMeasure (T j 0 2 Fin.elim0 col).variation ∧
            ∀ E, MeasurableSet E → HasSum (fun o : SelectedP180ShapeHistory =>
              selectedP180PlaneOccurrenceTerm D g j (R j) col (.inr 1) o E)
              (T j 0 2 Fin.elim0 col E)) →
          RouteBColourOrderAgreement D g ρ Y R →
          ∀ a : Profiles 2, (∀ h, Packet9SourceBandTest ρ (a h)) →
            let J := coupled c a
            Packet9PlaneShellLimits D g J ∧
            ∀ j, let μ := T j 0 2 Fin.elim0
              (∀ col, IsFiniteMeasure (μ col).variation) ∧
              packet9PlaneShell D g J j = ((packet7InitialRadius D / 2 : ℝ) : ℂ)^2 *
                ∑ col : Colour, ∫ᵛ x,
                  (∫ z : ReferenceSamplingPlane,
                    a 0 (col 0) (z + displacement D x) * a 1 (col 1) z)
                    ∂[ContinuousLinearMap.mul ℝ ℂ; μ col] := by
  classical
  obtain ⟨C₀,hC₀,H⟩ := routeB_keptTwoMarkOccurrenceData_of_rows P
  refine ⟨C₀,hC₀,?_⟩
  intro i g κ κ' ρword B ρ cap hCap cL Z D c hB hρ hRatio hCut hGuard Tk hWitness Y
  let U (j : ℕ) (w : Window) := routeBScalarCoupledWords (Tk.cutoff j w) c
  let Vper (j : ℕ) (L : ℝ) := routeBScalarCoupledWords (Tk.period j L) c
  choose A p hp hY hVar hWindows using fun j =>
    H i g j κ κ' ρword B c (Z j) hB hρ (hRatio j).1 (hRatio j).2 (hCut j) (hGuard j)
      (U j) (Vper j) (Y j) ((Tk.rows j).coupledWords_two hCap c (hGuard j))
  refine ⟨fun j col => ?_,?_⟩
  · exact ne_top_of_le_ne_top (hp j)
      ((ENNReal.tsum_le_tsum (fun o => hY j ⟨col,o⟩)).trans
        (ENNReal.tsum_comp_le_tsum_of_injective
          (@sigma_mk_injective Colour (fun _ => SelectedP180ShapeHistory) col) (p j)))
  · intro V hfin _hPinned T Uord k w C _hSeed _hLocal κV hκV R hLocalized hSums hAgreement
    refine routeB_receiverScalarExit_of_markedWindows_and_colourOrderSums D g ρ κV c Y T
      Z U A p hκV hp hY hVar hLocalized hSums hAgreement (fun j => (hRatio j).2)
      hWindows hGuard ?_
    intro a ha j J F
    obtain ⟨δ,C',hBall,_,_,hL,_⟩ := hWitness j J ρ
      (routeB_coupled_fourierSupported_of_sourceBand c a ha)
    exact ⟨hL.mono (fun L hL hPos => (hL hPos).2.2),δ,C',hBall⟩

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
