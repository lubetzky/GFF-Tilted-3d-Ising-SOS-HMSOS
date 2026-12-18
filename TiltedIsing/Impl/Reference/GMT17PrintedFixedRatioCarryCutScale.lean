-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryCut
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingScaleTransport

/-! # Auxiliary scale independence of the ordered carry cuts -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem carryMaskPrepare_eq_of_positive (D E : InfraredShellData)
    (keep : ℕ → Bool) {l : ℕ} (hl : 1 ≤ l) :
    printedFixedRatioCarryMaskPrepare D keep l = printedFixedRatioCarryMaskPrepare E keep l := by
  funext K
  cases hk : keep l
  · simp [printedFixedRatioCarryMaskPrepare, hk, chartTwoStartUnit_rem_eq D E hl,
      printedPreparedQuadraticCorrection_eq_of_positive D E hl] <;> rfl
  · simpa [printedFixedRatioCarryMaskPrepare, hk] using printedPreparedReceivingRepresentative_eq_of_positive D E hl K

/-- The ordered physical input and pairing of each carry cut are
independent of the auxiliary shell datum. -/
theorem printedFixedRatioCarryCut_input_pair_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (X : InfraredShellData) :=
      (printedFixedRatioCenteredCarrySchedule X a w z).mixed (printedFixedRatioSchedule X a w z) cut
    (S D).input ζ j = (S E).input ζ j ∧ (S D).pair (j + 1) = (S E).pair (j + 1) := by
  intro ζ S
  have hD := printedFixedRatioCarryCut_eq_mask D a w z cut
  have hE := printedFixedRatioCarryCut_eq_mask E a w z cut
  change S D = _ at hD
  change S E = _ at hE
  rw [hD, hE]
  let keep (l : ℕ) := decide (cut ≤ l)
  let SD := printedFixedRatioCarryMaskSchedule D a w z keep
  let SE := printedFixedRatioCarryMaskSchedule E a w z keep
  change SD.input ζ j = SE.input ζ j ∧ SD.pair (j + 1) = SE.pair (j + 1)
  have hR : SD.inherit ζ j = SE.inherit ζ j := by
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
      change next (SD.inherit ζ j) (SD.fresh (j + 1)) (SD.pair (j + 1)) (SD.prepare (j + 2)) =
        next (SE.inherit ζ j) (SE.fresh (j + 1)) (SE.pair (j + 1)) (SE.prepare (j + 2))
      have hFresh : SD.fresh (j + 1) = SE.fresh (j + 1) :=
        preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j) _
      have hPair : SD.pair (j + 1) = SE.pair (j + 1) := rfl
      have hPrepare : SD.prepare (j + 2) = SE.prepare (j + 2) :=
        carryMaskPrepare_eq_of_positive D E keep (Nat.succ_pos (j + 1))
      rw [ih, hFresh, hPair, hPrepare]
  have hFresh : SD.fresh (j + 1) = SE.fresh (j + 1) :=
    preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j) _
  have hPair : SD.pair (j + 1) = SE.pair (j + 1) := rfl
  refine ⟨?_, hPair⟩
  rw [PrintedFixedRatioSchedule.input, PrintedFixedRatioSchedule.input, hR, hFresh]

/-- The actual cut contracts the same ordered physical kernels on any
auxiliary shell datum. Thus the auxiliary datum used in the carry
estimate can be chosen before the physical member and its resize. -/
theorem printedFixedRatioCarryCut_output_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (X : InfraredShellData) :=
      (printedFixedRatioCenteredCarrySchedule X a w z).mixed (printedFixedRatioSchedule X a w z) cut
    ((S D).input ζ j).contract ((S D).pair (j + 1)) =
      ((S E).input ζ j).contract ((S E).pair (j + 1)) := by
  intro ζ S
  obtain ⟨hR, hg⟩ := printedFixedRatioCarryCut_input_pair_eq D E a w z cut j
  change (S D).input ζ j = (S E).input ζ j at hR
  change (S D).pair (j + 1) = (S E).pair (j + 1) at hg
  rw [hR, hg]

/-- The slopes and raw quartic of the assembled cut are independent of
the auxiliary receiver datum. -/
theorem printedFixedRatioCarryCut_readout_eq (D E : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut j : ℕ) :
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let S (X : InfraredShellData) :=
      (printedFixedRatioCenteredCarrySchedule X a w z).mixed (printedFixedRatioSchedule X a w z) cut
    let O (X : InfraredShellData) := ((S X).input ζ j).contract ((S X).pair (j + 1))
    let V (X : InfraredShellData) := (JetKernel.tsum (O X).term).localReadout (infraredScale X (j + 2))
    ((V D).slope, (V D).quartic) = ((V E).slope, (V E).quartic) := by
  intro ζ S O V
  have h : O D = O E := printedFixedRatioCarryCut_output_eq D E a w z cut j
  change (((JetKernel.tsum (O D).term).localReadout (infraredScale D (j + 2))).slope,
      ((JetKernel.tsum (O D).term).localReadout (infraredScale D (j + 2))).quartic) = _
  rw [h]
  rfl

end TiltedIsing.Impl.Reference.GMT17Printed
