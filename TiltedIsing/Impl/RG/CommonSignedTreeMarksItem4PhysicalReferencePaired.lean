-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4PhysicalReferenceCausal
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceFeedback
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedQuarticBounds
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic

/-! # Paired scalar and beta marks on the pure reference prefix -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51 Metric Set

private theorem pureReferenceBeta_of_shellBudget
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ A : ℝ, 0 < e₀ ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        (∀ j, AnalyticOnNhd ℂ (fun q : Fin (j + 1) → ℂ =>
          criticalComplexScalarHistory D (physicalT2ExtendPrefix q) (j + 1)) (ball 0 (4 * e))) ∧
        (∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))) ∧
        ∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
          ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
            A * memory (3 / 4) j k.val * e := by
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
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
  let θ := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  have hθ₁ : jetFlowDecay < θ := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hθ := hdec.trans hθ₁
  let g := (1 - jetFlowDecay / θ)⁻¹
  have hg : 0 < g := inv_pos.mpr (sub_pos.mpr ((div_lt_one hθ).mpr hθ₁))
  let B := max Bq E
  have hB : 0 < B := hBq.trans_le (le_max_left _ _)
  let A := B + 2 * B * Bq * g / θ
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨min (min r s / 4) (min (min p q) (min 1 (θ / (2 * E * g)))),
    A, lt_min (div_pos (lt_min hr hs) (by norm_num)) (lt_min (lt_min hp hq)
      (lt_min zero_lt_one (div_pos hθ (by positivity)))), hA, ?_⟩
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
  refine ⟨?_, ha, fun j v hv k => (hb j v (hv.trans_lt (by linarith)) k).trans ?_⟩
  · intro J q hq
    let Z (u : Fin (J + 1) → ℂ) n := criticalComplexScalarHistory D (physicalT2ExtendPrefix u) n
    have hFour : 0 < 4 * e := by positivity
    have hBound (n : ℕ) : ‖physicalT2ExtendPrefix q n‖ < 4 * e := by
      by_cases hn : n ≤ J
      · rw [physicalT2ExtendPrefix, dite_eq_left hn]
        exact (norm_le_pi_norm q _).trans_lt (mem_ball_zero_iff.mp hq)
      · simpa only [physicalT2ExtendPrefix, dite_eq_right hn, norm_zero] using hFour
    have hInput (n : ℕ) : AnalyticAt ℂ (fun u => physicalT2ExtendPrefix u n) q := by
      by_cases hn : n ≤ J
      · let F := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (J + 1) => ℂ)
          ⟨n, Nat.lt_succ_of_le hn⟩
        have hF : (fun u : Fin (J + 1) → ℂ => physicalT2ExtendPrefix u n) = ⇑F := by
          funext u
          simp only [F, physicalT2ExtendPrefix, dite_eq_left hn, ContinuousLinearMap.proj_apply]
        rw [hF]
        exact F.analyticAt q
      · simpa only [physicalT2ExtendPrefix, dite_eq_right hn] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : Fin (J + 1) → ℂ => (0 : ℂ)) q)
    have hZ (n : ℕ) : AnalyticAt ℂ (fun u => Z u n) q := by
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero =>
          simpa only [Z, criticalComplexScalarHistory] using
            (analyticAt_const : AnalyticAt ℂ (fun _ : Fin (J + 1) → ℂ => (0 : ℂ)) q)
        | succ n =>
          let g (u : Fin (J + 1) → ℂ) :=
            (fun k : Fin (n + 1) => physicalT2ExtendPrefix u k, fun k : Fin (n + 1) => Z u k)
          have hg : AnalyticAt ℂ g q :=
            (analyticAt_pi_iff.mpr fun k : Fin (n + 1) => hInput k).prod
              (analyticAt_pi_iff.mpr fun k : Fin (n + 1) => ih k k.isLt)
          have hDom : g q ∈ ball 0 (4 * e) ×ˢ ball 0 C.ε₀ :=
            ⟨mem_ball_zero_iff.mpr ((pi_norm_lt_iff hFour).mpr fun k => hBound k),
              mem_ball_zero_iff.mpr ((pi_norm_lt_iff hR).mpr fun k =>
                hz (physicalT2ExtendPrefix q) hBound k)⟩
          have hEq : (fun u => Z u (n + 1)) = criticalComplexPrefixScalar D n ∘ g :=
            funext fun u => criticalComplexScalarHistory_succ_eq_prefix D (physicalT2ExtendPrefix u) n
          rw [hEq]
          exact (hmarks.scalarAnalytic n (g q) hDom).comp hg
    exact hZ (J + 1)

  · have hA' : B + 2 * B * Bq * e * g / θ ≤ A := by
      dsimp [A]
      exact add_le_add (le_refl B) (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) he₁) hg.le) hθ.le)
    have hMemory : θ ^ (j - k.val) = memory (3 / 4) j k.val := by
      unfold θ memory
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← hMemory]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA' (by positivity)) he.le

/-- The pure-reference scalar and normalized beta on the same independent
quartic prefix (Lemma 5.22 [`lem:reference-history-derivatives`]). Earlier ratios are recomputed from the
quartics; the reference carries zero residual quadratic and irrelevant input. -/
theorem physicalItem4_causalReferenceScalarBeta_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S e₀ Cq Cβ : ℝ, 0 < S ∧ 0 < e₀ ∧ 0 < Cq ∧ 0 < Cβ ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b) (e : ℝ), 0 < e → e ≤ e₀ →
        let A := movingNativeChart (P.O i y)
        ∀ J : ℕ,
          let Z (q : Fin (J + 1) → ℂ) := item4PhysicalCausalRatios A (physicalT2ExtendPrefix q) (J + 1)
          let β := coefficientRgComplexReferencePrefixBeta (physicalNativeShellChart A) J
          AnalyticOnNhd ℂ Z (ball 0 (4 * e)) ∧ AnalyticOnNhd ℂ β (ball 0 (4 * e)) ∧
          ∀ (q : Fin (J + 1) → ℂ), ‖q‖ ≤ 3 * e → ∀ k : Fin (J + 1),
            ‖fderiv ℂ Z q (Pi.single k 1)‖ ≤ Cq * e * memory (3 / 4) J k.val ∧
            ‖fderiv ℂ β q (Pi.single k 1)‖ ≤ Cβ * e * memory (3 / 4) J k.val := by
  obtain ⟨Sq, eq, Cq, hSq, heq, hCq, hQuartic⟩ :=
    physicalItem4_causalReferenceQuarticMark_on_member support hsupport
  obtain ⟨Sβ, m, C, hSβ, hm, hC, hBudget⟩ :=
    physicalItem4_referenceShellBudget_before_member support hsupport
  obtain ⟨eβ, Cβ, heβ, hCβ, hBeta⟩ := pureReferenceBeta_of_shellBudget C hC hm
  refine ⟨min Sq Sβ, min eq eβ, 2 * Cq, Cβ,
    lt_min hSq hSβ, lt_min heq heβ, by positivity, hCβ, ?_⟩
  intro W s b P hs i y e he he₀ A J Z β
  have hsq := hs.trans (min_le_left _ _)
  have hsβ := hs.trans (min_le_right _ _)
  have heq' := he₀.trans (min_le_left _ _)
  have heβ' := he₀.trans (min_le_right _ _)
  obtain ⟨hLinear, hShell⟩ := hBudget W s b P hsβ i y
  obtain ⟨hScalar, hAnalytic, hMark⟩ :=
    hBeta (physicalNativeShellChart A) e he heβ' hLinear hShell
  refine ⟨hScalar J, hAnalytic J, ?_⟩
  intro q hq k
  have hBall : q ∈ ball 0 (4 * e) :=
    mem_ball_zero_iff.mpr (hq.trans_lt (by linarith))
  exact ⟨hQuartic W s b P hsq i y e he heq' J q hBall k,
    (hMark J q hq k).trans_eq (by ring)⟩

end TiltedIsing.Impl.RG.Packet3
