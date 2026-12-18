-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutReadout
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutScale
import Mathlib.Tactic

/-! # Fast readouts on the original addresses of each carry cut -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The fast terminal readout of a single cut at observed shell d+1. -/
@[expose] noncomputable def printedFixedRatioCarryCutFastReadout
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) (cut d : ℕ) : JetLocalCoefficients :=
  let S := (printedFixedRatioCenteredCarrySchedule D a w z).mixed (printedFixedRatioSchedule D a w z) cut
  let R := S.input (fun k => 1 + (z k : ℂ)) d
  (JetKernel.tsum (printedFixedRatioTerminalFast (S.pair (d + 1)) R.term)).localReadout
    (infraredScale D (d + 2))

/-- Changing the auxiliary datum preserves both physical components of
the fast readout, including at every eligible resize. -/
theorem printedFixedRatioCarryCutFastReadout_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut d : ℕ) :
    let A := printedFixedRatioCarryCutFastReadout D a w z cut d
    let B := printedFixedRatioCarryCutFastReadout E a w z cut d
    A.slope = B.slope ∧ A.quartic = B.quartic := by
  intro A B
  let S (X : InfraredShellData) :=
    (printedFixedRatioCenteredCarrySchedule X a w z).mixed (printedFixedRatioSchedule X a w z) cut
  let R (X : InfraredShellData) := (S X).input (fun k => 1 + (z k : ℂ)) d
  have H := printedFixedRatioCarryCut_input_pair_eq D E a w z cut d
  have hR : R D = R E := H.1
  have hg : (S D).pair (d + 1) = (S E).pair (d + 1) := H.2
  change
    ((JetKernel.tsum (printedFixedRatioTerminalFast ((S D).pair (d + 1)) (R D).term)).localReadout
      (infraredScale D (d + 2))).slope = B.slope ∧
    ((JetKernel.tsum (printedFixedRatioTerminalFast ((S D).pair (d + 1)) (R D).term)).localReadout
      (infraredScale D (d + 2))).quartic = B.quartic
  rw [hg, hR]
  exact ⟨rfl, rfl⟩

private theorem terminalFast_tsum_equiv (X Y : KernelRoots chartCellFermi) (h : X.Ix = Y.Ix)
    (g : JetKernelOneStepPairingData chartCellFermi) :
    JetKernel.tsum (printedFixedRatioTerminalFast g (Y.term ∘ Equiv.cast h)) =
      JetKernel.tsum (printedFixedRatioTerminalFast g Y.term) := by
  cases X with
  | mk I X a =>
    cases Y with
    | mk J Y b =>
      change I = J at h
      cases h
      rfl

/-- Reindexing the terminal fast occurrences by the two common sibling
families preserves the original signed cut readouts. -/
theorem printedFixedRatioCarryCutFastReadout_sides (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j n : ℕ) :
    let l := j + 2 + n
    let d := j + 1 + n
    let t := infraredScale D l / 2
    let R := printedFixedRatioCarryCutSides D a w z j l
    let g := printedFixedRatioReceivingPair D w z l
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout t =
      printedFixedRatioCarryCutFastReadout D a w z (j + 3) d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout t =
      printedFixedRatioCarryCutFastReadout D a w z (j + 2) d := by
  let d := j + 1 + n
  have hL : j + 2 + n = d + 1 := by dsimp only [d]; omega
  let Read (l : ℕ) :=
    let R := printedFixedRatioCarryCutSides D a w z j l
    let g := printedFixedRatioReceivingPair D w z l
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.1)).localReadout (infraredScale D l / 2) =
      printedFixedRatioCarryCutFastReadout D a w z (j + 3) d ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g R.2.2)).localReadout (infraredScale D l / 2) =
      printedFixedRatioCarryCutFastReadout D a w z (j + 2) d
  change Read (j + 2 + n)
  suffices H : Read (d + 1) from hL.symm ▸ H
  dsimp only [Read]
  rw [← infraredScale_succ]
  let P := printedFixedRatioSchedule D a w z
  let C := printedFixedRatioCenteredCarrySchedule D a w z
  let S := C.mixed P (j + 2)
  let T := C.mixed P (j + 3)
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  let h := (C.mixed_seed_index_eq P rfl (j + 3)).trans (C.mixed_seed_index_eq P rfl (j + 2)).symm
  let g := printedFixedRatioReceivingPair D w z (d + 1)
  let t := infraredScale D (d + 2)
  have hgT : T.pair (d + 1) = g := by
    simp only [T, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self, g]
  have hgS : S.pair (d + 1) = g := by
    simp only [S, C, P, PrintedFixedRatioSchedule.mixed, printedFixedRatioCenteredCarrySchedule,
      printedFixedRatioCarryMaskSchedule, printedFixedRatioSchedule, ite_self, g]
  change (JetKernel.tsum (printedFixedRatioTerminalFast g (T.sides S h ζ (d + 1)).2.1)).localReadout t =
      (JetKernel.tsum (printedFixedRatioTerminalFast (T.pair (d + 1)) (T.input ζ d).term)).localReadout t ∧
    (JetKernel.tsum (printedFixedRatioTerminalFast g (T.sides S h ζ (d + 1)).2.2)).localReadout t =
      (JetKernel.tsum (printedFixedRatioTerminalFast (S.pair (d + 1)) (S.input ζ d).term)).localReadout t
  rw [hgT, hgS]
  simp only [PrintedFixedRatioSchedule.sides, Nat.succ_sub_one, true_and]
  exact congrArg (fun K : JetKernel chartCellFermi => K.localReadout t)
    (terminalFast_tsum_equiv (T.input ζ d) (S.input ζ d) _ g)

end TiltedIsing.Impl.Reference.GMT17Printed
