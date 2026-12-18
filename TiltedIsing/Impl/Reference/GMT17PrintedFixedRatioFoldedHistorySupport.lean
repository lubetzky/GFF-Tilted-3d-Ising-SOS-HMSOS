-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedCharge
public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedTransportMass
import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioUpperEndpoint
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingOutputFibre
import TiltedIsing.Impl.RG.CoefficientRgReferenceMomentumTrim
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalSupport
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # Ordinary momentum conservation on the actual folded addresses -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

/-- Every actual inherited child of the fully Taylor portion has the
ordinary momentum constraint on the closed receiver plateau. The
common smallness comes from the joined mass for the original addresses,
including the producing-shell norm of each fast raw kernel. -/
theorem printedFixedRatioFolded_inherit_exactMomentumSupport_uniform (E : InfraredShellData) :
    ∃ r : ℝ, 0 < r ∧ ∀ (D : AdaptedInfraredCutoffData) (η : ℝ), 0 ≤ η → η ≤ r →
      ∀ (w z : ℕ → ℝ), z 0 = 0 → (∀ k, |w k| ≤ η) → (∀ k, |z k| ≤ 1 / 96) →
        ∀ (line cut j : ℕ), j + 1 < line → j + 1 < cut →
          let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
          let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
          ∀ i, ((S.inherit ζ j).term i).ExactMomentumSupport (chartCellSamplingRadius E (j + 1)) := by
  obtain ⟨cap, hcap, HP⟩ := printedFixedRatioFolded_prepare_exactSupport_of_joinedPretrim E
  obtain ⟨κ, b, A, r, c₁, cΓ, hκ, hκcap, hb, _, hr, _, _, _, HM⟩ :=
    printedFixedRatioFoldedTransportMass_uniform E hcap
  refine ⟨r, hr, ?_⟩
  intro D η hη hηr w z hz hw hguard line cut j
  let S := printedFixedRatioFoldedProjectionCut E 0 w z false 1 line cut
  let ζ (k : ℕ) : ℂ := 1 + (z k : ℂ)
  change j + 1 < line → j + 1 < cut → ∀ i,
    ((S.inherit ζ j).term i).ExactMomentumSupport (chartCellSamplingRadius E (j + 1))
  induction j with
  | zero =>
    intro _ _ i
    let I := printedPreparedShellOneSeed E 0 (z 1)
    let i' : I.Ix := i
    change (I.term i').ExactMomentumSupport (chartCellSamplingRadius E 1)
    rw [printedPreparedShellOneSeed_term_zero E (z 1) (hguard 1) i']
    intro n α q _ hne
    exfalso
    apply hne
    change (JetKernel.zero chartCellFermi).symbol n α q = 0
    have hzero (m : Fin (n + 1) → JetMultiIndex) (x : RGAnchoredPositionTuple n) :
        (JetKernel.zero chartCellFermi).value (n + 1) (fun k => (α k, m k)) x.val = 0 := rfl
    simp only [JetKernel.symbol, hzero, zero_mul, tsum_zero, Finset.sum_const_zero]
  | succ j ih =>
    intro hline hcut
    let V := S.input ζ j
    let g := S.pair (j + 1)
    let O := V.contract g
    let K (i : PrintedFastIx V.Ix) := (O.term (.inr i)).normalize (ζ (j + 2))
    let s := infraredScale E (j + 1)
    let R := chartCellSamplingRadius E (j + 1)
    let R' := chartCellSamplingRadius E (j + 2)
    have hline' : j + 1 < line := by omega
    have hcut' : j + 1 < cut := by omega
    have hSmall : R' ≤ R := receivingSamplingRadius_succ_le E (j + 1) (by omega)
    have he : g = printedFixedRatioFoldedLine E w z (j + 1) 1 := by
      simp only [g, S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
        printedFixedRatioFoldedLineSchedule, ite_eq_left hline']
    obtain ⟨_, ⟨G⟩, _, hV, _, hFast⟩ := HM η hη hηr w z hw hguard line cut j
    have G' : JetKernelTreeShellControl (printedFixedRatioFoldedLine E w z (j + 1) 1) κ s c₁ cΓ := by
      rw [← he]
      exact (referencePlanar_shellControl_mono G hκ.le
        (le_mul_of_one_le_right hκ.le (by norm_num : 1 ≤ Real.sqrt (Real.sqrt 2)))).some
    have hF (i : V.Ix) : (V.term i).FiniteAt κ b s :=
      (ENNReal.le_tsum (f := fun i => (V.term i).normAt κ b s) i).trans_lt (hV.trans_lt ENNReal.ofReal_lt_top)
    have hS (i : V.Ix) : (V.term i).ExactMomentumSupport R := by
      rcases i with _ | i
      · change (S.fresh (j + 1)).ExactMomentumSupport R
        simp only [S, printedFixedRatioFoldedProjectionCut, printedFixedRatioFoldedLineCut,
          printedFixedRatioFoldedLineSchedule, printedFixedRatioFreshCut, ite_eq_right (show ¬ j + 1 < 1 by omega)]
        exact preparedParentPrintedQuarticKernel_exactMomentumSupport E (by omega) _
      · exact ih hline' hcut' i
    have hC {m : ℕ} (d : JetKernelOneStepColorDatum m) (i : Fin m → V.Ix) :
        (JetKernel.oneStepColorContraction g m d (fun v => V.term (i v))).ExactMomentumSupport R := by
      rw [he]
      exact foldedTaylorColorContraction_exactMomentumSupport D E w z hz (by omega) (fun k _ => hguard k)
        d _ G' hκ (zero_lt_one.trans_le hb) (fun v => hF (i v)) (fun v => hS (i v))
    have hK (i : PrintedFastIx V.Ix) : (K i).ExactMomentumSupport R := by
      rcases i with i | i
      · exact (hC i.1.datum (fun _ => i.2)).normalize _
      · exact ((hC i.2.1 i.2.2).smul _).normalize _
    rintro (i | i)
    · exact ((ih hline' hcut' i).normalize _).mono hSmall
    · exact HP κ b hκ hκcap hb (j + 1) (by omega) (K i)
        ((ENNReal.le_tsum (f := fun i => (wickJoinedReweight (K i) κ s).pretrimNorm κ b s) i).trans_lt hFast)
        ((hK i).mono hSmall) 0 w z 1 line cut hcut

end TiltedIsing.Impl.Reference.GMT17Printed
