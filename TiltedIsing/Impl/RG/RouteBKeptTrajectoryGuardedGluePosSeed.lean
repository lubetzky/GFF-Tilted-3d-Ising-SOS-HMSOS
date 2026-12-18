-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryGlueTarget
public import TiltedIsing.Impl.RG.RouteBKeptCoupledScalarExitPosSeed
public import TiltedIsing.Impl.RG.RouteBSelectedExitFromMarkedWindows

public section

open Filter Set TiltedIsing.Impl.Dimers TiltedIsing.Impl.Height TiltedIsing.Impl.Reference
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet7R1 GMT20Parameters TiltedIsing.Impl.RG.Packet3

/-- The kept physical glue with the occurrence price and window guards for the
coupled scalar exit on its own ratio history and trajectory. -/
@[expose] noncomputable def RouteBKeptPhysicalGlueWithGuardsOnPosSeed
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support s b) (d : ℝ)
    (Z : (W.weights × DressedSourceParameter s.val b) → ℝ → ℕ → ℝ → ℂ)
    (κ κ' ρ B : ℝ) : Prop :=
  ∀ i (g : ℝ), |g| < d → ∀ cap, 2 ≤ cap →
    let D := packet7C3SelectedChart P i
    ∃ T : RouteBKeptTrajectory D g κ κ' ρ B cap
      (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0),
      RouteBKeptSeedRead D g cap
        (fun col χ => if col = packet9MarkedChiralityColour χ then 1 else 0) (T.plane 0) ∧
      (∀ j m (hm : 0 < m), m ≤ cap →
        (∑' o : Packet9MarkedOccurrence m,
          (packet9MarkedPlaneOccurrence D g ⟨m-1,Nat.sub_lt hm Nat.zero_lt_one⟩ j (T.plane j) o).variation Set.univ) < ⊤ ∧
        (∀ f n, Even f → 2 ≤ f → n ≤ m → ∀ β col,
          (∫⁻ x, referencePlanar_steinerWeight κ' (((2 : ℝ)^j)⁻¹ • x)
            ∂(T.plane j f n β col).variation) < ⊤) ∧
        RouteBPhysicalWitnessAt D g (Z i g) j m hm (T.period j) (T.plane j)) ∧
      (routeB_keptCoupledScalarExit_of_windowGuards_posSeed P).choose ≤ B ∧
      32 * Real.sqrt (384 / Real.pi^2) ≤ ρ ∧
      (∀ j, ‖nativeStepRatio D g j‖ < 1/4) ∧
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L,
        Tendsto (fun N => zAt ⟨D,L,hL,N⟩ g j) atTop (𝓝 (Z i g j L))) ∧
      (∀ j, ∀ᶠ L : ℝ in atTop, ∀ hL : 0 < L, ∀ᶠ N : ℕ in atTop,
        RouteBScalarWindowRegularity ⟨D,L,hL,N⟩ g j) ∧
      ∀ M, M ≤ cap → (∀ j, ‖nativeStepRatio D g j‖ ≤ 1 / 2) →
        ∀ j, RouteBColourGlueAt D g j M (T.plane j) (T.plane (j+1))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
