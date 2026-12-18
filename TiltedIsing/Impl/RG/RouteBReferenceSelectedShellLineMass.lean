-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactScaleCap
public import TiltedIsing.Impl.RG.RouteBReferenceLatticeLineMass
import TiltedIsing.Impl.Reference.ContinuumSelectedParameters

/-! # Selected reference shell-line summability at lattice endpoints -/

public section

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open TiltedIsing.Impl.Reference.GMT17Printed

/-- The compact reference run gives line summability on one coupling disc
for every selected chart and every shell. -/
theorem routeB_referenceShellLine_summable_on_selectedCompact
    (support : P188.Pos) (hPrinted : GMT17Proposition10Input)
    {W : CoefficientRgCompactLiquidWeightSet} {b : ℝ} {s : {v : ℝ // 0 < v}}
    (P : VacuumPacketOneMember W support.val s b)
    (hs : s.val ≤ (packet8RouteBReferenceCompactScaleCap support hPrinted).val)
    (band : ℝ) (hb : 0 < band) (hbπ : 2 * band < Real.pi) :
    ∃ d > (0 : ℝ), ∀ i (g : ℝ), ‖g‖ < d →
      let D := packet7C3SelectedChart P i
      ∀ (j : ℕ) (x y : JetLeg), Summable (fun z : Pt =>
        ‖(sourceRGShellPairing D (criticalComplexShells D (nativeStepRatio D g) true j)).value
          (x,z) (y,0)‖) := by
  let H := routeBRestoredInitialOrdinaryQuartic_diagonal_withAllUV_on_compact_of_proposition10
    support.val support.property hPrinted
  obtain ⟨d, hd, _, _, _, _, _, hCharts⟩ := H.choose_spec.2 P hs 1 band one_pos hb hbπ
  refine ⟨d, hd, ?_⟩
  intro i g hg D j x y
  have hw := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2
  obtain ⟨_, _, _, _, hShell, _⟩ := (hCharts i hw).2 g hg (0 : Fin 3 → Fin 2 → ℂ)
  exact packet9RouteB_referenceShellLine_summable_of_bounds D j _ (hShell j) x y

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
