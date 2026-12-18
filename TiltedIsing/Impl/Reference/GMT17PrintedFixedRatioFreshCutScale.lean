-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCut
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCutFullReadout
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport
import Mathlib.Tactic

/-! # Auxiliary scale independence of the fresh-carry cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem freshCut_fresh_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut l : ℕ) (hl : 1 ≤ l) :
    (printedFixedRatioFreshCut D a w z cut).fresh l = (printedFixedRatioFreshCut E a w z cut).fresh l := by
  by_cases h : l < cut
  · simp only [printedFixedRatioFreshCut, ite_eq_left h]
  · simp only [printedFixedRatioFreshCut, ite_eq_right h,
      preparedParentPrintedQuarticKernel_eq_of_positive D E hl (w l)]

/-- All fresh cuts contract the same occurrence kernels after changing
the auxiliary shell datum. -/
theorem printedFixedRatioFreshCut_input_pair_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (X : InfraredShellData) := printedFixedRatioFreshCut X a w z cut
    (S D).input ζ j = (S E).input ζ j ∧ (S D).pair (j + 1) = (S E).pair (j + 1) := by
  intro ζ S
  have hR : (S D).inherit ζ j = (S E).inherit ζ j := by
    induction j with
    | zero => exact printedPreparedShellOneSeed_eq D E a (z 1)
    | succ j ih =>
      let next (R : KernelRoots chartCellFermi) (B : JetKernel chartCellFermi)
          (g : JetKernelOneStepPairingData chartCellFermi)
          (prep : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
        let U := R.insert B
        let O := U.contract g
        ⟨R.Ix ⊕ PrintedFastIx U.Ix,
          Sum.elim (fun i => (R.term i).normalize (ζ (j + 2)))
            (fun i => prep ((O.term (.inr i)).normalize (ζ (j + 2)))),
          Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
      change next ((S D).inherit ζ j) ((S D).fresh (j + 1)) ((S D).pair (j + 1)) ((S D).prepare (j + 2)) =
        next ((S E).inherit ζ j) ((S E).fresh (j + 1)) ((S E).pair (j + 1)) ((S E).prepare (j + 2))
      have hPair : (S D).pair (j + 1) = (S E).pair (j + 1) := rfl
      have hPrep : (S D).prepare (j + 2) = (S E).prepare (j + 2) :=
        funext (printedPreparedReceivingRepresentative_eq_of_positive D E (Nat.succ_pos (j + 1)))
      rw [ih, freshCut_fresh_eq D E a w z cut (j + 1) (Nat.succ_pos j), hPair, hPrep]
  constructor
  · rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR,
      freshCut_fresh_eq D E a w z cut (j + 1) (Nat.succ_pos j)]
  · rfl

/-- The raw slopes and quartic of each fresh cut agree across
auxiliary receiver data, including at eligible resizes. -/
theorem printedFixedRatioFreshCut_rawReadout_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let V (X : InfraredShellData) := (printedFixedRatioFreshCut X a w z cut).rawReadout X ζ j
    ((V D).slope, (V D).quartic) = ((V E).slope, (V E).quartic) := by
  intro ζ V
  obtain ⟨hR, hg⟩ := printedFixedRatioFreshCut_input_pair_eq D E a w z cut j
  dsimp only [V, PrintedFixedRatioSchedule.rawReadout]
  dsimp only at hR hg
  rw [hR, hg]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
