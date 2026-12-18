-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFullReadout
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioPrintedEndpoint
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport

/-! # The printed endpoint of the fixed-ratio schedule -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The exact same signed output entering the folded readout estimate
represents the printed successor on the common slow probes. A single
smallness radius from the auxiliary datum works for every receiving
datum and every positive shell. -/
theorem printedFixedRatioSchedule_output_hasSum_of_step_uniform (E : InfraredShellData) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (η : ℝ) (j : ℕ),
      0 ≤ η → η ≤ ε → |a| ≤ η → w 0 = bareCoordinate a → z 0 = 0 →
      (∀ i ≤ j + 1, |w i| ≤ η) → (∀ i ≤ j + 1, |z i| ≤ 1 / 96) →
      let s : ShellHistory (j + 1) := fun i => (w i, z i)
      let S := printedFixedRatioSchedule D a w z
      let O := (S.input (fun k => 1 + (z k : ℂ)) j).contract (S.pair (j + 1))
      ∀ (V : Action (j + 2)), Functional.Step a (j + 1) s V →
        ∀ (d : ℕ) (q : Probe (j + 2) (2 * (d + 1))),
          let B := printedPreparedFibreFactor (2 * (d + 1)) *
            ∑ γ : Fin (2 * (d + 1)) → Fin 4, V d (preparedParentChargeProbe q γ)
          Summable (fun i => ‖(O.term i).lowForm (2 * d) (preparedParentCellProbe D q)‖) ∧
          HasSum (fun i => (O.term i).lowForm (2 * d) (preparedParentCellProbe D q)) B ∧
          (JetKernel.tsum O.term).lowForm (2 * d) (preparedParentCellProbe D q) = B := by
  obtain ⟨ε, hε, H⟩ := printedPreparedOutput_hasSum_of_step E
  refine ⟨ε, hε, ?_⟩
  intro D a w z η j hη hηε ha hw₀ hz₀ hw hz s S O V hV d q B
  let R (X : InfraredShellData) :=
    (printedPreparedReceivingRoots X a w z j).insert (preparedParentPrintedQuarticKernel X (j + 1) (w (j + 1)))
  let g (X : InfraredShellData) := (chartTwoStartUnitCandidate X).pair (preparedParentCellFiniteHistory s)
  have hI : (printedFixedRatioSchedule D a w z).input (fun k => 1 + (z k : ℂ)) j = R D :=
    printedFixedRatioSchedule_input_eq D a w z j
  have hR : R D = R E := by
    unfold R
    rw [show printedPreparedReceivingRoots D a w z j = printedPreparedReceivingRoots E a w z j
      from printedPreparedInheritedRoots_eq D E a w z j,
      preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j)]
  have hO : O = (R E).contract (g E) :=
    (congrArg (fun U => U.contract (g D)) (hI.trans hR)).trans
      (congrArg ((R E).contract) (show g D = g E from rfl))
  change Summable (fun i => ‖(O.term i).lowForm (2 * d) (preparedParentCellProbe D q)‖) ∧
    HasSum (fun i => (O.term i).lowForm (2 * d) (preparedParentCellProbe D q)) B ∧
    (JetKernel.tsum O.term).lowForm (2 * d) (preparedParentCellProbe D q) = B
  rw [hO]
  obtain ⟨hAbs, hSum, hValue⟩ := H a w z η j hη hηε ha hw₀ hz₀ hw hz V hV d q
  let compare (K : JetKernel chartCellFermi) :=
    preparedParentCellProbe_lowForm_eq_of_positive D E K (Nat.succ_pos (j + 1)) d q
  exact ⟨hAbs.congr (fun i => congrArg norm (compare (((R E).contract (g E)).term i)).symm),
    hSum.congr_fun (fun i => compare (((R E).contract (g E)).term i)),
    (compare (JetKernel.tsum ((R E).contract (g E)).term)).trans hValue⟩

end TiltedIsing.Impl.Reference.GMT17Printed
