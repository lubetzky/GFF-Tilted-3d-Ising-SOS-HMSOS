-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioTaylorResizeBudget
public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalyticMarks
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import Mathlib.Tactic

/-! # Uniform Taylor history marks for the flat limit -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 Weak51 Metric

private theorem referenceShellBounds_of_guardedTreeControl (D : AdaptedInfraredCutoffData)
    (C : JetFlowConstants)
    (hTree : ∀ (z : ℂ), ‖z‖ ≤ 1 / 96 → ∀ j,
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true j))
        C.κ (infraredScale D.shell j) C.c₁ C.cΓ)) :
    ∀ (z : ℕ → ℂ) k, ‖z k‖ ≤ 1 / 96 →
      SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D z true k) := by
  let M := max 1 ‖D.A.toContinuousLinearMap‖
  let I := max 1 ‖D.A.symm.toContinuousLinearMap‖
  obtain ⟨_, _, _, _, _, _, H⟩ := coefficientRgComplexReferenceShellBounds_uniform_of_chart
    (fun _ : Unit => D) D.shell.chi D.shell.chi_gevreyTwo (fun _ => rfl) M I D.shell.dStar.val
    (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
    D.shell.dStar.property (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_rfl)
  intro z k hz
  obtain ⟨⟨hSupport, _⟩, hSmooth⟩ := H () z k hz
  refine ⟨⟨hSupport, ?_⟩, hSmooth⟩
  have hEq : criticalComplexShells D z true k =
      criticalComplexShells D (fun _ => z k) true k := by
    funext w p
    rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
  rw [hEq]
  exact hTree (z k) hz k

/-- The Taylor-reference quartic history marks and real restriction on
every eligible resize, with one radius and one memory bound before
the physical member and the cutoff. These are the history marks for
passing from the measured history to its flat limit (Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem printedTaylor_betaMarksV2_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ S e A θ : ℝ, 0 < S ∧ 0 < e ∧ 0 < A ∧ 0 < θ ∧ θ < criticalTailRatio ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let B := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ B.shell.dStar.val),
            let D := criticalResizeCutoff B cut hcut
            (∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))) ∧
            (∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
              ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
                A * θ ^ (j - k.val) * e) ∧
            ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ e) → ∀ j,
              normalizedPureReferenceBeta D l j =
                (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re := by
  obtain ⟨S, m, C, hS, hm, hC, HB⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  obtain ⟨rA, A, θ, hrA, hA, hθ, hθb, hmarks⟩ :=
    coefficientRgCausalReference_analytic_mark_of_shellControl C hC hm
  obtain ⟨rZ, _, hrZ, _, hz⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl C hC hm
    (by norm_num : (0 : ℝ) < 1 / 96) le_rfl
  obtain ⟨rS, hrS, hSlope⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds C hC hm
  let e := min rA (min rZ rS)
  have he : 0 < e := lt_min hrA (lt_min hrZ hrS)
  refine ⟨S, e, A, θ, hS, he, hA, hθ, hθb, ?_⟩
  intro W s b P hs i y B cut hcut D
  obtain ⟨hlin, htree⟩ := HB W s b P hs i y cut hcut
  have hShell := referenceShellBounds_of_guardedTreeControl D C htree
  obtain ⟨hAna, hMark⟩ := hmarks D e he (min_le_left _ _) hlin htree
  refine ⟨hAna, hMark, ?_⟩
  intro l hl j
  let v : Fin (j + 1) → ℝ := fun k => l k.val
  let L : ℕ → ℂ := fun k => criticalExtendPrefix v k
  have hL (k : ℕ) : ‖L k‖ ≤ e := by
    by_cases hk : k < j + 1
    · simpa only [L, criticalExtendPrefix, v, dite_eq_left hk, Complex.norm_real, Real.norm_eq_abs]
        using hl k
    · simpa only [L, criticalExtendPrefix, dite_eq_right hk, Complex.ofReal_zero, norm_zero] using he.le
  have hratio (k : ℕ) : ‖criticalComplexScalarHistory D L k‖ < 1 / 96 :=
    (hz D L e he.le ((min_le_right _ _).trans (min_le_left _ _)) hlin hL htree k).2
  rw [normalizedPureReferenceBeta_congr_quarticPrefix D j
    (l' := criticalExtendPrefix v) (fun k hk => by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk), v])]
  apply normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope D j v
  · exact (hSlope D (criticalComplexPureHistory L) e he.le
      ((min_le_right _ _).trans (min_le_right _ _)) hlin hL hShell).reference_slope
  · intro k hk
    have hb := hratio (k + 1)
    change 1 + criticalComplexScalarHistory D L (k + 1) = 0 at hk
    rw [show criticalComplexScalarHistory D L (k + 1) = -1 by linear_combination hk,
      norm_neg, norm_one] at hb
    norm_num at hb

end TiltedIsing.Impl.Reference.GMT17Printed
