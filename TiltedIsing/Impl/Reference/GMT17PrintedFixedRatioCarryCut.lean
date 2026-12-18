-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioCarryMask
import Mathlib.Tactic

/-! # The negative carry at an adjacent receiving cut -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- The schedule that keeps the printed shell-one seed, lines and fresh
quartics and uses the centered quartic subtraction after shell one. -/
@[expose] noncomputable def printedFixedRatioCenteredCarrySchedule
    (D : InfraredShellData) (a : ℝ) (w z : ℕ → ℝ) : PrintedFixedRatioSchedule :=
  printedFixedRatioCarryMaskSchedule D a w z (fun _ => false)

/-- Each cut in the negative-carry telescope is an instance of the
single bounded recursion with an inherited-carry mask. -/
theorem printedFixedRatioCarryCut_eq_mask (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (cut : ℕ) :
    (printedFixedRatioCenteredCarrySchedule D a w z).mixed (printedFixedRatioSchedule D a w z) cut =
      printedFixedRatioCarryMaskSchedule D a w z (fun l => decide (cut ≤ l)) := by
  unfold PrintedFixedRatioSchedule.mixed printedFixedRatioCarryMaskSchedule
  rw [PrintedFixedRatioSchedule.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (if cut = 0 then _ else _) = _
    split <;> rfl
  · funext l
    change (if l < cut then _ else _) = _
    split <;> rfl
  · funext l
    change (if l < cut then _ else _) = _
    split <;> rfl
  · funext l K
    by_cases h : l < cut
    · have h' : ¬ cut ≤ l := not_le_of_gt h
      simp [printedFixedRatioCenteredCarrySchedule, printedFixedRatioCarryMaskSchedule,
        printedFixedRatioCarryMaskPrepare, h, h'] <;> rfl
    · have h' : cut ≤ l := Nat.le_of_not_gt h
      simp [printedFixedRatioSchedule, printedFixedRatioCarryMaskPrepare, h, h']

/-- On the ordered fast addresses of this adjacent cut, the printed
preparation equals the centered preparation plus the negative carry.
The normalization of the preceding raw contraction appears once, and
all-slow addresses have identical terms. -/
theorem printedFixedRatioCarryCut_signed_birth (D : InfraredShellData)
    (a : ℝ) (w z : ℕ → ℝ) (j : ℕ) :
    let P := printedFixedRatioSchedule D a w z
    let C := printedFixedRatioCenteredCarrySchedule D a w z
    let S := C.mixed P (j + 2)
    let T := C.mixed P (j + 3)
    let ζ (l : ℕ) : ℂ := 1 + (z l : ℂ)
    let R := S.inherit ζ j
    let U := R.insert (P.fresh (j + 1))
    let O := U.contract (P.pair (j + 1))
    let raw (i : PrintedFastIx U.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
    let base : KernelRoots chartCellFermi :=
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize (ζ (j + 2))) (fun i => C.prepare (j + 2) (raw i)),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    let mark : R.Ix ⊕ PrintedFastIx U.Ix → JetKernel chartCellFermi :=
      Sum.elim (fun _ => JetKernel.zero chartCellFermi)
        (fun i => preparedParentInheritedQuarticMark D (j + 2) (raw i))
    T.inherit ζ (j + 1) = base ∧
      S.inherit ζ (j + 1) = { base with term := fun i => (base.term i).add (mark i) } := by
  intro P C S T ζ R U O raw base mark
  obtain ⟨hS, hT⟩ := C.mixed_receiving_birth P ζ j
  refine ⟨hT, hS.trans ?_⟩
  apply congrArg (fun f : R.Ix ⊕ PrintedFastIx U.Ix → JetKernel chartCellFermi =>
    (⟨R.Ix ⊕ PrintedFastIx U.Ix, f, base.initialR⟩ : KernelRoots chartCellFermi))
  funext i
  cases i with
  | inl i =>
    apply JetKernel.ext_value
    funext n α x
    let value := ((R.term i).normalize (ζ (j + 2))).value n α x
    change value = value + 0
    exact (add_zero _).symm
  | inr i =>
    change printedPreparedReceivingRepresentative D (j + 2) (raw i) =
      (C.prepare (j + 2) (raw i)).add (preparedParentInheritedQuarticMark D (j + 2) (raw i))
    have hC : C.prepare (j + 2) (raw i) =
        ((chartTwoStartUnitCandidate D).rem (j + 2) (raw i)).add
          (printedPreparedQuadraticCorrection D (j + 2) (raw i)) := rfl
    apply JetKernel.ext_value
    funext n α x
    let rim := (((chartTwoStartUnitCandidate D).rem (j + 2) (raw i))).value n α x
    let carry := (preparedParentInheritedQuarticMark D (j + 2) (raw i)).value n α x
    let quad := (printedPreparedQuadraticCorrection D (j + 2) (raw i)).value n α x
    rw [hC]
    change rim + carry + quad = rim + quad + carry
    exact add_right_comm rim carry quad

end TiltedIsing.Impl.Reference.GMT17Printed
