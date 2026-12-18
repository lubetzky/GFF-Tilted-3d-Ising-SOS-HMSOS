-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentDepthMass
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingShellOneInheritedUnaryFibre
public import TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import all TiltedIsing.Impl.Reference.GMT17NativeChartScaleIndependence
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCommonTest
import Mathlib.Tactic

/-! # Auxiliary shell datum for the native receiving construction -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

/-- Both positive-shell physical quartic embeddings use the same native
sampling radius when the auxiliary shell datum changes. -/
theorem preparedParentPrintedQuarticKernel_eq_of_positive (D E : InfraredShellData)
    {l : ℕ} (hl : 1 ≤ l) (w : ℂ) :
    preparedParentPrintedQuarticKernel D l w = preparedParentPrintedQuarticKernel E l w := by
  rw [preparedParentPrintedQuarticKernel, preparedParentPrintedQuarticKernel,
    chartCellSamplingRadius_eq_native D hl, chartCellSamplingRadius_eq_native E hl]

private theorem preparedParentInheritedQuarticMark_eq_of_positive (D E : InfraredShellData)
    {l : ℕ} (hl : 1 ≤ l) (K : JetKernel chartCellFermi) :
    preparedParentInheritedQuarticMark D l K = preparedParentInheritedQuarticMark E l K := by
  rw [preparedParentInheritedQuarticMark, preparedParentInheritedQuarticMark,
    chartCellTrim_eq_of_positive D E hl,
    chartCellSamplingRadius_eq_native D hl, chartCellSamplingRadius_eq_native E hl]
  rfl

private theorem printedPreparedQuadraticCorrection_eq_of_positive (D E : InfraredShellData)
    {l : ℕ} (hl : 1 ≤ l) (K : JetKernel chartCellFermi) :
    printedPreparedQuadraticCorrection D l K = printedPreparedQuadraticCorrection E l K := by
  classical
  unfold printedPreparedQuadraticCorrection
  by_cases hK : K.IsIrrelevant
  · rw [if_pos hK, if_pos hK]
  · rw [if_neg hK, if_neg hK]
    let t := infraredScale D l
    let s := infraredScale E l
    let v := K.localReadout t
    let u := K.localReadout s
    let A := chartTwoStartUnitCandidate D
    let B := chartTwoStartUnitCandidate E
    have ht : (t : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos D.dStar.property (by positivity)).ne'
    have hs : (s : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (div_pos E.dStar.property (by positivity)).ne'
    have hν (w : Fin 2) : (t : ℂ) * v.nu w = (s : ℂ) * u.nu w := by
      simp only [v, u, JetKernel.localReadout]
      field_simp
    let J := preparedParentPrintedQuadraticStencil D l (fun w => (t : ℂ) * v.nu w) v.slope
    let L := preparedParentPrintedQuadraticStencil E l (fun w => (s : ℂ) * u.nu w) u.slope
    have hJ : J = L := by
      unfold J L preparedParentPrintedQuadraticStencil
      rw [chartCellSamplingRadius_eq_native D hl, chartCellSamplingRadius_eq_native E hl]
      simp only [hν]
      rfl
    have hEmb : A.embed l ⟨v.nu, v.slope, 0⟩ = B.embed l ⟨u.nu, u.slope, 0⟩ :=
      chartTwoStartUnit_embed_eq_of_mass D E l _ _ hν rfl rfl
    let X : JetKernel chartCellFermi := (A.embed l ⟨v.nu, v.slope, 0⟩).add (J.smul (-1))
    let Y : JetKernel chartCellFermi := (B.embed l ⟨u.nu, u.slope, 0⟩).add (L.smul (-1))
    have hxy : X = Y :=
      congrArg₂ (fun a b : JetKernel chartCellFermi => a.add (b.smul (-1))) hEmb hJ
    change @JetKernel.trim chartCellSampler _ X D l = @JetKernel.trim chartCellSampler _ Y E l
    exact (chartCellTrim_eq_of_positive D E hl X).trans
      (congrArg (fun V : JetKernel chartCellFermi => @JetKernel.trim chartCellSampler _ V E l) hxy)

/-- The prepared kernel at a fixed positive receiver uses the same
physical quadratic stencil, quartic embedding and trim on both
auxiliary shell data. The scale in the dimensionless mass cancels in
the stencil coefficient. -/
theorem printedPreparedReceivingRepresentative_eq_of_positive (D E : InfraredShellData)
    {l : ℕ} (hl : 1 ≤ l) (K : JetKernel chartCellFermi) :
    printedPreparedReceivingRepresentative D l K = printedPreparedReceivingRepresentative E l K := by
  unfold printedPreparedReceivingRepresentative
  rw [chartTwoStartUnit_rem_eq D E hl, preparedParentInheritedQuarticMark_eq_of_positive D E hl,
    printedPreparedQuadraticCorrection_eq_of_positive D E hl] <;> rfl

/-- Changing the auxiliary shell datum gives the same shell-one
prepared occurrence family, including its index and coefficients. -/
theorem printedPreparedShellOneSeed_eq (D E : InfraredShellData) (a z : ℝ) :
    printedPreparedShellOneSeed D a z = printedPreparedShellOneSeed E a z := by
  have hTop : printedPreparedTopOutput D a = printedPreparedTopOutput E a := rfl
  unfold printedPreparedShellOneSeed
  rw [hTop]
  exact congrArg (fun f => (printedPreparedTopOutput E a).map f)
    (funext fun K => printedPreparedReceivingRepresentative_eq_of_positive D E le_rfl _)

/-- The actual prepared native occurrence families at all receiving
shells are independent of the auxiliary shell datum. The field
normalizations and the prescribed quartics enter at the same indices. -/
theorem printedPreparedInheritedRoots_eq (D E : InfraredShellData) (a : ℝ)
    (w z : ℕ → ℝ) (j : ℕ) :
    printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1))
      (printedPreparedReceivingRepresentative D) j =
    printedPreparedInheritedRoots E w z (printedPreparedShellOneSeed E a (z 1))
      (printedPreparedReceivingRepresentative E) j := by
  induction j with
  | zero => exact printedPreparedShellOneSeed_eq D E a (z 1)
  | succ j ih =>
    let h := preparedParentCellFiniteHistory (j := j + 1) (fun i => (w i, z i))
    let grow (R : KernelRoots chartCellFermi) (K : JetKernel chartCellFermi)
        (g : JetKernelOneStepPairingData chartCellFermi)
        (Q : JetKernel chartCellFermi → JetKernel chartCellFermi) : KernelRoots chartCellFermi :=
      let U := R.insert K
      let O := U.contract g
      let ζ : ℂ := 1 + (z (j + 2) : ℂ)
      ⟨R.Ix ⊕ PrintedFastIx U.Ix,
        Sum.elim (fun i => (R.term i).normalize ζ)
          (fun i => Q ((O.term (.inr i)).normalize ζ)),
        Sum.elim R.initialR (fun i => O.initialR (.inr i))⟩
    change grow (printedPreparedInheritedRoots D w z (printedPreparedShellOneSeed D a (z 1))
      (printedPreparedReceivingRepresentative D) j) (preparedParentPrintedQuarticKernel D (j + 1) (w (j + 1)))
      ((chartTwoStartUnitCandidate D).pair h) (printedPreparedReceivingRepresentative D (j + 2)) =
      grow (printedPreparedInheritedRoots E w z (printedPreparedShellOneSeed E a (z 1))
        (printedPreparedReceivingRepresentative E) j) (preparedParentPrintedQuarticKernel E (j + 1) (w (j + 1)))
        ((chartTwoStartUnitCandidate E).pair h) (printedPreparedReceivingRepresentative E (j + 2))
    have hQ : printedPreparedReceivingRepresentative D (j + 2) =
        printedPreparedReceivingRepresentative E (j + 2) :=
      funext (printedPreparedReceivingRepresentative_eq_of_positive D E (by omega))
    have hPair : (chartTwoStartUnitCandidate D).pair h = (chartTwoStartUnitCandidate E).pair h := rfl
    rw [ih, preparedParentPrintedQuarticKernel_eq_of_positive D E (Nat.succ_pos j), hPair, hQ] <;> rfl

/-- A common positive-shell packet evaluates a fixed chart kernel
identically on either auxiliary shell datum. -/
theorem preparedParentCellProbe_lowForm_eq_of_positive (D E : InfraredShellData)
    (K : JetKernel chartCellFermi) {j : ℕ} (hj : 1 ≤ j) (d : ℕ) (q : Probe j (2 * (d + 1))) :
    K.lowForm (2 * d) (preparedParentCellProbe D q) =
      K.lowForm (2 * d) (preparedParentCellProbe E q) := by
  let F (R : ℝ) : JetLowFamily R (2 * (d + 1)) := fun i α =>
    let b := if q.color i = α then q.packet i else ⟨0, contDiff_const, by simp⟩
    JetLowFunction.ofSmoothDensity R α (preparedParentCellDensity b)
      (preparedParentCellDensity_smooth b)
  change K.lowForm (2 * d) (F (chartCellSamplingRadius D j)) =
    K.lowForm (2 * d) (F (chartCellSamplingRadius E j))
  rw [chartCellSamplingRadius_eq_native D hj, chartCellSamplingRadius_eq_native E hj]

end TiltedIsing.Impl.Reference.GMT17Printed
