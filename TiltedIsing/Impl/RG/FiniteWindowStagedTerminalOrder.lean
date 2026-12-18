-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowStagedTerminalTest
import TiltedIsing.Impl.RG.FiniteWindowStagedMaskWords
import TiltedIsing.Impl.RG.FiniteWindowStagedBaseTuple
import TiltedIsing.Impl.RG.FiniteWindowStagedFactoring
import all TiltedIsing.Impl.RG.FiniteWindowStagedRootOrderInfimum

/-! # Absolute prices for the scalar orders at the joint stop -/

public section

open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference GMT20Parameters TwoBlock

/-- Every positive connected order is controlled by a power of the plain
staged seminorm of the incoming action. -/
theorem stagedTerminalScalarOrder_le (w : Window) (hSize : 8 ≤ packet9TorusSize w.D w.L 0)
    (H : ℝ) (hH : 16 * Real.sqrt (max 1 (169 / (4 * Real.pi))) ≤ H)
    (X : PreparedCoords w) (hX : X ∈ PreparedTame w) (n : ℕ) :
    ‖scalarPart (stepLogCoefficient (low w (jointStop w))
      (substitute (packet9ShellOfCoordinates X)) (n+1))‖ ≤
      (stagedSeminormOf w H (jointStop w) X)^(n+1) := by
  classical
  let j := jointStop w
  let M := stagedTerminalCumulantTest w (n+1)
  have hList (l : List (StagedTerm w)) :
      ‖M (fun _ => stagedListValue l)‖ₑ ≤ (stagedListMass H j l)^(n+1) := by
    have hL : stagedListValue l = ∑ k : Fin l.length, l[k].value := list_map_sum_eq_fin _ _
    rw [hL, MultilinearMap.map_sum]
    calc
      _ ≤ ∑ z : Fin (n+1) → Fin l.length, ‖M (fun i => l[z i].value)‖ₑ := enorm_sum_le _ _
      _ ≤ ∑ z : Fin (n+1) → Fin l.length, ∏ i, l[z i].mass H j :=
        Finset.sum_le_sum fun z _ => stagedTerminalCumulantTest_terms_le w hSize _ H hH
      _ = _ := by
        calc
          _ = ∏ _ : Fin (n+1), ∑ a : Fin l.length, l[a].mass H j :=
            (Fintype.prod_sum
              (fun _ : Fin (n+1) => fun a : Fin l.length => l[a].mass H j)).symm
          _ = _ := by
            rw [Fin.prod_const]
            exact congrArg (fun v : ℝ≥0∞ => v^(n+1))
              (list_map_sum_eq_fin l (StagedTerm.mass H j)).symm
  let S := {l : List (StagedTerm w) // stagedListValue l = stagedLowModeProjection w X}
  let cost (l : S) := stagedListMass H j l.val
  have hInf : stagedNuExt w H j (stagedLowModeProjection w X) = ⨅ a : S, cost a := by
    unfold stagedNuExt
    rw [iInf_subtype']
  have hFin := packet9StagedPresentationSpans H w j X
  letI : Nonempty S := by
    by_contra hn
    letI : IsEmpty S := not_nonempty_iff.mp hn
    exact hFin (hInf.trans (iInf_of_empty cost))
  have hM : M (fun _ => X) = M (fun _ => stagedLowModeProjection w X) := by
    simp only [M, stagedTerminalCumulantTest_apply, staged_substitute_shell_proj w X hX]
  have hPrice : ‖M (fun _ => X)‖ₑ ≤ stagedNuExt w H j (stagedLowModeProjection w X)^(n+1) := by
    rw [hM, hInf, stagedRoot_iInf_pow]
    exact le_iInf fun l => by rw [← l.property]; exact hList l.val
  have h := ENNReal.toReal_mono (ENNReal.pow_ne_top hFin) hPrice
  simpa only [M, toReal_enorm, ENNReal.toReal_pow, stagedTerminalCumulantTest_diag,
    stagedSeminormOf_apply] using h

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
