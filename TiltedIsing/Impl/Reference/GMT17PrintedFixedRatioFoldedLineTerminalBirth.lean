-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineReadoutAlign
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSeedFibre
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineSeedFibre
import Mathlib.Tactic

/-! # A folded line changed at the observation shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- The line mark at observation is the pointwise fast difference
before the outgoing divisor. Both ordinary readouts are computed on
the very same input roots at this cut. -/
theorem printedFixedRatioFoldedLineCut_terminalBirthFibre (D : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (η : ℝ), 0 ≤ η → η ≤ ε →
      ∀ (a : ℝ) (w z : ℕ → ℝ), |a| ≤ η →
        (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
      ∀ (fresh j : ℕ),
        let S := printedFixedRatioFoldedLineCut D a w z fresh (j + 1)
        let T := printedFixedRatioFoldedLineCut D a w z fresh (j + 2)
        let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
        let U := S.input ζ j
        let t := infraredScale D (j + 2)
        let C := printedFixedRatioLineRaw U (S.pair (j + 1)) 1
        let P := printedFixedRatioLineRaw U (T.pair (j + 1)) 1
        let N := printedFixedRatioFoldedLineCut_mark D a w z fresh j 1
        (JetKernel.tsum C).localReadout t = S.fastReadout D ζ j ∧
        (JetKernel.tsum P).localReadout t = T.fastReadout D ζ j ∧
        Nonempty (PrintedFixedRatioSignedFibre C P N) ∧
          ∃ κ b : ℝ, 0 < κ ∧ 1 ≤ b ∧
            (∑' i, (C i).normAt κ b t) < ⊤ ∧
            (∑' i, (P i).normAt κ b t) < ⊤ ∧
            ∀ i, (N i).FiniteAt κ b t := by
  obtain ⟨cap, _, _, hc, _, _, H⟩ := printedFixedRatioFoldedLineCut_finiteData D
  obtain ⟨b, hb, H⟩ := H cap hc le_rfl
  obtain ⟨_, ε, _, hε, _, H⟩ := H b le_rfl
  refine ⟨ε, hε, ?_⟩
  intro η hη hηε a w z ha hw hz fresh j S T ζ U t C P N
  have hOne : ‖(1 : ℂ) - 1‖ ≤ 1 / 96 := by norm_num
  have hU : U = T.input ζ j := (printedFixedRatioFoldedLineCut_birth D a w z fresh j).1
  have hP₀ := (H η hη hηε a w z ha hw hz).2 fresh (j + 2) j
  have hC₀ := (H η hη hηε a w z ha hw hz).2 fresh (j + 1) j
  have hC := hC₀.2.2.2 1 hOne
  let W (V : KernelRoots chartCellFermi) := printedFixedRatioLineRaw V (T.pair (j + 1)) 1
  have hP : (∑' i, (P i).normAt cap b t) < ⊤ := by
    change (∑' i, (W U i).normAt cap b t) < ⊤
    rw [hU]
    exact hP₀.2.2.2 1 hOne
  have hCr : (JetKernel.tsum C).localReadout t = S.fastReadout D ζ j := by
    have h : C = printedFixedRatioTerminalFast (S.pair (j + 1)) U.term := by
      funext i
      cases i <;> rfl
    rw [h]
    rfl
  have hPr : (JetKernel.tsum P).localReadout t = T.fastReadout D ζ j := by
    change (JetKernel.tsum (W U)).localReadout t = _
    rw [hU]
    have h : W (T.input ζ j) =
        printedFixedRatioTerminalFast (T.pair (j + 1)) (T.input ζ j).term := by
      funext i
      cases i <;> rfl
    rw [h]
    rfl
  refine ⟨hCr, hPr, lineBirthFibre_of_pointwise_sub C P N (fun _ => rfl), cap, b, hc, hb, hC, hP, ?_⟩
  intro i
  have hCi : (C i).FiniteAt cap b t := (ENNReal.le_tsum i).trans_lt hC
  have hPi : (P i).FiniteAt cap b t := (ENNReal.le_tsum i).trans_lt hP
  change (P i - C i).FiniteAt cap b t
  exact hPi.add (hCi.smul (-1)) (div_pos D.dStar.property (by positivity)).le

end TiltedIsing.Impl.Reference.GMT17Printed
