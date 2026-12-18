-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceFeedback
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedQuarticBounds
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
import TiltedIsing.Impl.RG.CriticalFlowTailContraction
import Mathlib.Tactic

/-! # Uniform analyticity and short memory of the actual causal reference beta -/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

/-- The analytic and marked fields of `CoefficientRgCausalReferenceInputsAt`
hold for the actual causal beta under common reference shell control and a
common lower bound on the linear jet. All constants precede the adapted
chart, the activity and the terminal prefix. The derivative decay is
strictly faster than `criticalTailRatio` (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). -/
theorem coefficientRgCausalReference_analytic_mark_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A θ : ℝ, 0 < e₀ ∧ 0 < A ∧ 0 < θ ∧ θ < criticalTailRatio ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        (∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))) ∧
        ∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
          ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
            A * θ ^ (j - k.val) * e := by
  have hR := C.epsilon_pos
  have hR' : C.ε₀ ≤ 1 / 96 :=
    (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds).trans (by norm_num)
  obtain ⟨r, hr, hanalytic⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm hR hR'
  obtain ⟨s, _, hs, _, hscalar⟩ :=
    coefficientRgReferenceScalarHistory_le_of_shellControl C bounds hm hR hR'
  obtain ⟨p, Bq, hp, hBq, hquartic⟩ :=
    coefficientRgPrescribedReferenceQuarticMarks_le_of_shellControl C bounds hm
  obtain ⟨q, E, hq, hE, hratio⟩ :=
    coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl C bounds hm
  have hdec : 0 < jetFlowDecay := Real.rpow_pos_of_pos (by norm_num) _
  have hrate : jetFlowDecay < criticalTailRatio := by
    unfold jetFlowDecay criticalTailRatio criticalHistoryExponent
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  let θ := (jetFlowDecay + criticalTailRatio) / 2
  have hθ₁ : jetFlowDecay < θ := by dsimp [θ]; linarith
  have hθ : 0 < θ := hdec.trans hθ₁
  have hθ₂ : θ < criticalTailRatio := by dsimp [θ]; linarith
  let g := (1 - jetFlowDecay / θ)⁻¹
  have hg : 0 < g := inv_pos.mpr (sub_pos.mpr ((div_lt_one hθ).mpr hθ₁))
  let B := max Bq E
  have hB : 0 < B := hBq.trans_le (le_max_left _ _)
  let A := B + 2 * B * Bq * g / θ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min (min r s / 4) (min (min p q) (min 1 (θ / (2 * E * g)))),
    A, θ, lt_min (div_pos (lt_min hr hs) (by norm_num)) (lt_min (lt_min hp hq)
      (lt_min zero_lt_one (div_pos hθ (by positivity)))), hA, hθ, hθ₂, ?_⟩
  intro D e he he₀ hlin hShell
  have h4 : 4 * e ≤ min r s := by linarith [he₀.trans (min_le_left _ _)]
  have hepq := (he₀.trans (min_le_right _ _)).trans (min_le_left _ _)
  have he₁ : e ≤ 1 := ((he₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hsmall : (E * e ^ 2) * g ≤ θ / 2 := by
    have hrate := ((he₀.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0 < 2 * E * g)).mp hrate
    have hsq : e ^ 2 ≤ e := by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)]
    calc
      _ ≤ (E * e) * g := by gcongr
      _ ≤ _ := by linarith only [hh, show e * (2 * E * g) = 2 * ((E * e) * g) by ring]
  have hS (u : ℂ) (hu : ‖u‖ ≤ C.ε₀) (k : ℕ) :=
    hShell u (hu.trans hR') k
  have han := hanalytic D (4 * e) (by positivity) (h4.trans (min_le_left _ _)) hlin hS
  have hQ := hquartic D e he (hepq.trans (min_le_left _ _)) hlin hShell
  have hZ := hratio D e he (hepq.trans (min_le_right _ _)) hlin hShell
  have hz (l : ℕ → ℂ) (hl : ∀ k, ‖l k‖ < 4 * e) (j : ℕ) :
      ‖criticalComplexScalarHistory D l j‖ < C.ε₀ :=
    (hscalar D l (4 * e) (by positivity) (h4.trans (min_le_right _ _)) hlin
      (fun k => (hl k).le) hS j).2
  have hmarks : CoefficientRgPrescribedReferenceMarkBounds D e C.ε₀ jetFlowDecay Bq E B := by
    refine ⟨fun j => (han j).1, fun j => (han j).2,
      fun j v hv k => (hQ j v hv k).1, fun j v hv k => (hZ j v hv k).1, ?_, ?_⟩
    · intro j v hv k
      exact (hQ j v hv k).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) he.le) (by positivity))
    · intro j v hv k
      refine (hZ j v hv k).2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      exact (mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg he.le (sub_nonneg.mpr he₁)])
        hE.le).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) he.le)
  obtain ⟨ha, hb⟩ := coefficientRgComplexReferencePrefixBeta_analytic_mark_of_prescribed D
    he hR hdec.le hθ₁ hBq.le hE.le hB.le hsmall hz hmarks
  refine ⟨ha, fun j v hv k => (hb j v (hv.trans_lt (by linarith)) k).trans ?_⟩
  have hA' : B + 2 * B * Bq * e * g / θ ≤ A := by
    dsimp [A]
    exact add_le_add (le_refl B) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) he₁) hg.le) hθ.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity)) he.le

end TiltedIsing.Impl.RG
