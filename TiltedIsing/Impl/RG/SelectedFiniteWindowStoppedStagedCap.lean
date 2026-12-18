-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCapFromDefect
public import TiltedIsing.Impl.RG.SelectedFiniteWindowStoppedExponentialDefect

/-! # The staged cap from stopped signed ordinary defects -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Grassmann Packet7R1 GMT20Parameters TwoBlock

/-- Once the aligned tables obey the signed winding recurrence, their
cumulative defect and the staged cap follow with constants before the
window and the depth. The full transfer reads specify the physical
prepared coordinates on which the cap is evaluated. -/
theorem finiteWindow_stagedCap_and_sum_defect_of_windingRecurrence
    (Q c : ℝ) (hQ : 0 ≤ Q) (hc : 0 < c) :
    ∃ C > 0, ∀ (w : Window) (H κ ρ : ℝ) (hH : 0 ≤ H) (hHρ : H ≤ ρ) (hκ : 0 ≤ κ)
      (g A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (n : ℕ) (hn : n ≤ jointStop w)
      (u v : ℕ → ∀ y : SectorWord 0, VM y.1 0),
      let T := packet7InitialRadius w.D/2*w.L
      let a (j : ℕ) : PreparedCoords w := fun k => (basis _).coord k
        (gmt20NativeShellInput (packet7C3Parameters w.D) (packet7InitialRadius w.D) w.L
          (zAt w g j) (ordinary w g j w.L))
      let dirs (p : SectorWord 0) := selectedPlaneDirections ∘ p.2.1
      let defect (j : ℕ) :=
        let R := stagedScale j
        letI : Fact (0 < R*T) :=
          ⟨mul_pos (stagedScale_pos j) (mul_pos (packet7InitialRadius_half_pos w.D) w.pos)⟩
        nativeJetFamilyMass (fun y : SectorWord 0 => y.1) T κ ρ R R dirs (u j-v j)
      defect 0 ≤ ENNReal.ofReal (B * |g| * Real.exp (-c*Real.sqrt T)) →
      (∀ j, j+1 < n → defect (j+1) ≤ ENNReal.ofReal Q*defect j +
        ENNReal.ofReal (B * |g| * Real.exp (-c*Real.sqrt (stagedScale j*T)))) →
      (∀ j < n, (∀ p, p.1 = 0 → v j p = 0) ∧
        nativeJetPlaneFamilyMass (fun p : SectorWord 0 => p.1) κ ρ
          (stagedScale j) (stagedScale j) dirs (v j) ≤ ENNReal.ofReal (A * |g|)) →
      (∀ j < n, ∀ p : SelectedScalarInputWord,
        IsFiniteMeasure (u j ⟨p.1.val,p.2,Fin.elim0⟩).variation) →
      (∀ j < n, ∀ k, HasSum (fun p : SelectedScalarInputWord => (basis _).coord k
        (finiteWindowTransferWord w (Prod.fst ∘ p.2) (selectedPlaneDirections ∘ p.2)
          Fin.elim0 (u j ⟨p.1.val,p.2,Fin.elim0⟩))) (a j k)) →
      (∑ j ∈ Finset.range n, defect j) ≤ ENNReal.ofReal (C*B * |g|) ∧
        ∀ j < n, stagedOrdinaryNuExt w H κ j (a j) ≤ ENNReal.ofReal ((A+C*B) * |g|) := by
  obtain ⟨C,hC,hBound⟩ := finiteWindow_sum_defect_le_of_windingRecurrence Q c hQ hc
  refine ⟨C,hC,?_⟩
  intro w H κ ρ hH hHρ hκ g A B hA hB n hn u v T a dirs defect hSeed hStep hPlane hFin hRead
  have hSum := hBound w n hn B hB g defect hSeed hStep
  refine ⟨hSum, fun j hj => ?_⟩
  have hOne : defect j ≤ ENNReal.ofReal (C*B * |g|) :=
    (Finset.single_le_sum (f := defect) (fun _ _ => bot_le) (Finset.mem_range.mpr hj)).trans hSum
  exact stagedOrdinaryNuExt_le_of_planeRows_and_inputDefect w H κ ρ hH hHρ hκ j g A (C*B)
    hA (mul_nonneg hC.le hB) (u j) (v j) (a j) (hFin j hj) (hRead j hj) (hPlane j hj).1
    hOne (hPlane j hj).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
