-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosSampledTreeBudget
public import TiltedIsing.Impl.Transfer.HmsosSampledPhysicalChart
import all TiltedIsing.Impl.Transfer.HmsosSampledTuningPrefix
import TiltedIsing.Impl.RG.JetKernelTrimAdd
import Mathlib.Tactic

/-! # Ordinary shell and tree inputs on one sampled tuning chart -/

public section

namespace TiltedIsing.Impl.Transfer

open RG Dimers Lozenge
open scoped ENNReal

/-- The same scalar estimate and physical shell bound supply the
finite-readout controls and the signed trees at the compensated input.
The initial trim of the signed seed survives its exact local
compensation (the proof of Theorem 5.29 [`thm:matched-bulk-flow`]). -/
theorem HmsosI103SampledPhysicalChartAt.shellsAndTrees_of_referenceAndTrim
    {I : Type} {W : Set NormalizedLiquidWeight} {cap extExponent extBound : ℝ}
    {S : HmsosSampledNormalizationFirstStep W cap extExponent extBound}
    (A : HmsosI103SampledPhysicalChartAt I S)
    (C : JetFlowConstants) (hCalc : @JetFlowCalculusBounds lastMode_commonF54SamplingKernel C)
    {Lref rAct ηShell : ℝ}
    (hScalar : ∀ v (l : ℕ → ℝ) e, 0 ≤ e → e ≤ rAct → (∀ j, |l j| ≤ e) →
      ∀ j, |(criticalCausalNormalization (criticalCanonicalNormalizationJet (A.cutoff v) l)).z (j + 1)| ≤
        Lref * e ^ 2)
    (hOrd : ∀ v (H : SourceCriticalHistory), let D := A.cutoff v
      let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
      (∀ k, |R.z (k + 1)| ≤ ηShell) →
      ∀ k, SourceRGShellBounds D k C.κ C.c₁ C.cΓ
        (criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false k)) :
    let X := I × DressedSourceParameter S.s.val S.b.val
    ∃ ηTree > (0 : ℝ), ηTree ≤ C.ε₀ ∧
      ∀ (U : ∀ v : X, JetKernel (A.cutoff v).shell.p) {δ e ρ κ : ℝ},
      0 ≤ δ → δ ≤ e → e ≤ ηTree → e ≤ rAct → Lref * e ≤ 1 → Lref * e ^ 2 ≤ ηShell →
      0 ≤ ρ → κ ≤ C.κ → ρ ≤ C.ρ →
      (∀ v, (U v).FiniteAt C.κ C.ρ (infraredScale (A.cutoff v).shell 0)) →
      (∀ v, (@JetKernel.trim lastMode_commonF54SamplingKernel _ (U v) (A.cutoff v).shell 0).normAt
        C.κ C.ρ (infraredScale (A.cutoff v).shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ)) →
      ∀ v H, SourceCriticalHistorySmall H e ρ →
        let D := A.cutoff v
        let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D H.lambda)
        let g := criticalCausalShells (criticalHalfCutoff D)
          (criticalMatchingShell (criticalHalfCutoff D) (adaptedInfraredCutoff D 0) false) R.z R.Z false
        let ζ := fun j => 1 + (R.z (j + 1) : ℂ)
        let P := criticalOuterHistory (sourceCriticalPrescribedHistory H ζ)
        let V := coefficientRgCompensatedInitialInteraction (U v) S.s.val v.2.val
        (∀ j, ‖ζ j - 1‖ ≤ e) ∧
        (∀ j, SourceRGShellBounds D j C.κ C.c₁ C.cΓ (g j)) ∧
        ∀ j, ConditionalRenormalizedTreesSampledRepresentationStatement D g P V κ ρ j := by
  intro X
  obtain ⟨ηTree, hηTree, hηC, hTree⟩ := hmsosI103SampledTreeRepresentation_of_commonCalculus C hCalc
  refine ⟨ηTree, hηTree, hηC, ?_⟩
  intro U δ e ρ κ hδ hδε heTree heAct heL heShell hρ hκ hρC hFin hTrim v H hH D R g ζ P V
  have he := hδ.trans hδε
  have hs : infraredScale D.shell 0 = S.s.val := by
    have hD : D.shell.dStar = S.s := (A.physical_chart v).1.trans (S.s_eq (A.weight v))
    simp [infraredScale, hD]
  have hRatio (j : ℕ) : |R.z (j + 1)| ≤ Lref * e ^ 2 := hScalar v H.lambda e he heAct hH.1 j
  have hShell := hOrd v H (fun j => (hRatio j).trans heShell)
  have hζ (j : ℕ) : ‖ζ j - 1‖ ≤ e := by
    dsimp only [ζ]
    rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    exact (hRatio j).trans (by nlinarith only [mul_le_mul_of_nonneg_right heL he])
  letI : JetSamplingKernel := jetF54SamplingKernel D
  let J := JetKernel.localize D.shell.p (infraredScale D.shell 0) (coefficientRgCompensatingJet v.2.val)
  have hJ : J.FiniteAt C.κ C.ρ (infraredScale D.shell 0) := JetKernel.localize_finiteAt _ _ _ _ _
  have hU : (U v).FiniteAt C.κ C.ρ (infraredScale D.shell 0) := hFin v
  have hTrimEq : V.trim D.shell 0 = (U v).trim D.shell 0 := by
    have hV : V = (U v).add J := by dsimp [V, coefficientRgCompensatedInitialInteraction, J]; rw [hs]
    rw [hV, JetKernel.trim_add_of_finiteAt hU hJ C.κ_pos (zero_lt_one.trans_le C.rho_ge_one)
      (hs.symm ▸ S.s.property) D.shell 0 (jetF54SamplingKernel_valid D 0), JetKernel.trim_localize]
    apply JetKernel.ext_value
    funext n a x
    exact add_zero _
  have hTrimV : (@JetKernel.trim lastMode_commonF54SamplingKernel _ V D.shell 0).normAt
      C.κ C.ρ (infraredScale D.shell 0) ≤ ENNReal.ofReal (3 * C.cS * δ) := by
    rw [lastMode_commonF54Trim_eq_on_chart, hTrimEq, ← lastMode_commonF54Trim_eq_on_chart]
    exact hTrim v
  exact ⟨hζ, hShell, hTree D g P V e δ κ ρ hδ hδε heTree hκ hρ hρC hShell hζ
    (outerHistory_magnitude_le_of_small H ζ hρ he hH) hTrimV⟩

end TiltedIsing.Impl.Transfer
