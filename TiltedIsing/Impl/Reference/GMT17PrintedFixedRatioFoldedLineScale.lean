-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedLineBirth
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutScale
import all TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFreshCutScale
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport

/-! # Scale transport for all folded line cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Changing the auxiliary receiver datum preserves the common folded
input and the line of every cut. This applies in particular to all
eligible resizes. -/
theorem printedFixedRatioFoldedLineCut_input_pair_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (X : InfraredShellData) := printedFixedRatioFoldedLineCut X a w z fresh cut
    (S D).input ζ j = (S E).input ζ j ∧ (S D).pair (j + 1) = (S E).pair (j + 1) := by
  intro ζ S
  have hB (l : ℕ) (hl : 1 ≤ l) : (S D).fresh l = (S E).fresh l :=
    freshCut_fresh_eq D E a w z fresh l hl
  have hg (l : ℕ) : (S D).pair (l + 1) = (S E).pair (l + 1) := rfl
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
      have hPrep : (S D).prepare (j + 2) = (S E).prepare (j + 2) :=
        funext (printedPreparedReceivingRepresentative_eq_of_positive D E (Nat.succ_pos (j + 1)))
      rw [ih, hB (j + 1) (Nat.succ_pos j), hg j, hPrep]
  refine ⟨?_, hg j⟩
  rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR, hB (j + 1) (Nat.succ_pos j)]

/-- The scalar slopes and the raw quartic of every folded line cut are
independent of the auxiliary receiver datum. -/
theorem printedFixedRatioFoldedLineCut_rawReadout_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (fresh cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let V (X : InfraredShellData) := (printedFixedRatioFoldedLineCut X a w z fresh cut).rawReadout X ζ j
    ((V D).slope, (V D).quartic) = ((V E).slope, (V E).quartic) := by
  intro ζ V
  obtain ⟨hR, hg⟩ := printedFixedRatioFoldedLineCut_input_pair_eq D E a w z fresh cut j
  dsimp only [V, PrintedFixedRatioSchedule.rawReadout]
  dsimp only at hR hg
  rw [hR, hg]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
