-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceJointAnalytic
import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePathReadout
import Mathlib.Tactic

/-! # Joint analyticity of the two prescribed finite-history readouts

Lemma 5.22 [`lem:reference-history-derivatives`]. The quartic and scalar coordinates vary independently.
The activity radius and the scalar radius can both be used at every
terminal shell of the generic reference flow.
-/

public section

namespace TiltedIsing.Impl.RG

open Metric Set

private theorem reference_analyticOnNhd_prod_of_analytic_lines
    {n : ℕ} (f : (Fin n → ℂ) × (Fin n → ℂ) → ℂ) {e b M : ℝ}
    (hM : 0 ≤ M) (hf : ∀ x ∈ ball 0 e ×ˢ ball 0 b, ‖f x‖ ≤ M)
    (ha : ∀ x v : (Fin n → ℂ) × (Fin n → ℂ), ∀ t : ℂ,
      x + t • v ∈ ball 0 e ×ˢ ball 0 b →
      AnalyticAt ℂ (fun u : ℂ => f (x + u • v)) t) :
    AnalyticOnNhd ℂ f (ball 0 e ×ˢ ball 0 b) := by
  intro a ha₀
  let X := (Fin n → ℂ) × (Fin n → ℂ)
  let Y := Fin (n + n) → ℂ
  let P : Y →L[ℂ] X :=
    (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (Fin.castAdd n i)).prod
      (ContinuousLinearMap.pi fun i : Fin n => ContinuousLinearMap.proj (Fin.natAdd n i))
  let Q : X →L[ℂ] Y := ContinuousLinearMap.pi (Fin.addCases
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℂ _ _))
    (fun i => (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℂ _ _)))
  have hPQ (y : X) : P (Q y) = y := by
    apply Prod.ext <;> funext i
    · change (Fin.addCases _ _ (Fin.castAdd n i) : X →L[ℂ] ℂ) y = _
      rw [Fin.addCases_left]
      rfl
    · change (Fin.addCases _ _ (Fin.natAdd n i) : X →L[ℂ] ℂ) y = _
      rw [Fin.addCases_right]
      rfl
  have hP (y : Y) : ‖P y‖ ≤ ‖y‖ := by
    rw [Prod.norm_def, max_le_iff]
    exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
        (fun i => norm_le_pi_norm y (Fin.castAdd n i)),
      (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr
        (fun i => norm_le_pi_norm y (Fin.natAdd n i))⟩
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (isOpen_ball.prod isOpen_ball) a ha₀
  have hB (y : Y) (hy : y ∈ ball (0 : Y) r) : a + P y ∈ ball 0 e ×ˢ ball 0 b := by
    apply hsub
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (hP y).trans_lt (mem_ball_zero_iff.mp hy)
  let g (y : Y) := f (a + P y)
  have hg : AnalyticAt ℂ g 0 := by
    apply coefficientRg_analyticAt_zero_of_analytic_lines g hr hM (fun y hy => hf _ (hB y hy))
    intro x v t ht
    have h := ha (a + P x) (P v) t (by simpa only [map_add, map_smul, add_assoc] using hB _ ht)
    simpa only [g, map_add, map_smul, add_assoc] using h
  let q (y : X) := Q (y - a)
  have hqa : AnalyticAt ℂ q a := (Q.analyticAt _).comp (analyticAt_id.sub analyticAt_const)
  have hq : q a = 0 := by simp [q]
  have h := (show AnalyticAt ℂ g (q a) from hq ▸ hg).comp hqa
  have hcomp : g ∘ q = f := funext fun y => by
    dsimp only [g, q, Function.comp_apply]
    rw [hPQ, add_sub_cancel]
  rwa [hcomp] at h

set_option backward.isDefEq.respectTransparency false in
/-- The actual scalar and normalized beta are jointly analytic in the finite independent
quartic and scalar histories, with one activity threshold for all charts and shells. -/
theorem coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b ≤ 1 / 96) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ u : ℂ, ‖u‖ ≤ b → ∀ k, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
      ∀ j, AnalyticOnNhd ℂ (criticalComplexPrefixScalar D j) (ball 0 e ×ˢ ball 0 b) ∧
        AnalyticOnNhd ℂ (coefficientRgPrescribedReferencePrefixBeta D j) (ball 0 e ×ˢ ball 0 b) := by
  obtain ⟨r, A, hr, hA, hread⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  obtain ⟨s, hs, hpath⟩ := coefficientRgPrescribedReferencePath_analytic_of_shellControl C bounds hm
  refine ⟨min r s, lt_min hr hs, ?_⟩
  intro D e he he₀ hlin hS j
  let X := (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)
  let U : Set X := ball 0 e ×ˢ ball 0 b
  let l (x : X) := criticalExtendComplexPrefix x.1
  let z (x : X) := criticalExtendComplexPrefix x.2
  have hl (x : X) (hx : x ∈ U) (k : ℕ) (hk : k ≤ j) : ‖l x k‖ ≤ e := by
    simp only [l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    exact (norm_le_pi_norm x.1 _).trans (mem_ball_zero_iff.mp hx.1).le
  have hz (x : X) (hx : x ∈ U) (k : ℕ) : ‖z x k‖ < b := by
    by_cases hk : k < j + 1
    · simp only [z, criticalExtendComplexPrefix, dite_eq_left hk]
      exact (norm_le_pi_norm x.2 _).trans_lt (mem_ball_zero_iff.mp hx.2)
    · simp only [z, criticalExtendComplexPrefix, dite_eq_right hk, norm_zero]
      exact hb
  have hshell (x : X) (hx : x ∈ U) (k : ℕ) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (z x) true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
    have heq : criticalComplexShells D (z x) true k = criticalComplexShells D (fun _ => z x k) true k := by
      funext i q
      rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
    rw [heq]
    exact hS _ (hz x hx k).le k
  have hbd (x : X) (hx : x ∈ U) : ‖criticalComplexPrefixScalar D j x‖ ≤ A * e ^ 2 ∧
      ‖coefficientRgPrescribedReferencePrefixBeta D j x‖ ≤ A * e ^ 2 := by
    have h := hread D (l x) (z x) j e he.le (he₀.trans (min_le_left _ _)) hlin (hl x hx)
      (fun k _ => (hz x hx k).le.trans hb') (fun k _ => hshell x hx k)
    exact ⟨h.1.1, h.2⟩
  have ha (x v : X) (t : ℂ) (ht : x + t • v ∈ U) :
      AnalyticAt ℂ (fun u : ℂ => criticalComplexPrefixScalar D j (x + u • v)) t ∧
      AnalyticAt ℂ (fun u : ℂ => coefficientRgPrescribedReferencePrefixBeta D j (x + u • v)) t := by
    let g (u : ℂ) := x + u • v
    have hU : IsOpen (g ⁻¹' U) := (isOpen_ball.prod isOpen_ball).preimage (by fun_prop)
    obtain ⟨r', hr', hsub⟩ := Metric.isOpen_iff.mp hU t ht
    have hlA (u : ℂ) (k : ℕ) (hk : k ≤ j) : AnalyticAt ℂ (fun a => l (g a) k) u := by
      simp only [l, g, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
      exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have hzA (u : ℂ) (k : ℕ) : AnalyticAt ℂ (fun a => z (g a) k) u := by
      by_cases hk : k < j + 1
      · simp only [z, g, criticalExtendComplexPrefix, dite_eq_left hk]
        exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
      · simpa only [z, criticalExtendComplexPrefix, dite_eq_right hk] using
          (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) u)
    have H := hpath D (l ∘ g) (z ∘ g) t j e r' he.le (he₀.trans (min_le_right _ _)) hlin
      (fun u hu k hk => ⟨hlA u k hk, hl _ (hsub hu) k hk⟩)
      (fun u hu k _ => ⟨hzA u k, (hz _ (hsub hu) k).trans_le hb'⟩)
      (fun u hu k _ => hshell _ (hsub hu) k)
    exact ⟨H.1 t (mem_ball_self hr'), H.2 t (mem_ball_self hr')⟩
  exact ⟨reference_analyticOnNhd_prod_of_analytic_lines _ (by positivity)
      (fun x hx => (hbd x hx).1) (fun x v t ht => (ha x v t ht).1),
    reference_analyticOnNhd_prod_of_analytic_lines _ (by positivity)
      (fun x hx => (hbd x hx).2) (fun x v t ht => (ha x v t ht).2)⟩

/-- The analytic field used by both leaves, on the actual causal reference beta.
The scalar recursion stays in the common prescribed ball before the prefix length is chosen. -/
theorem coefficientRgComplexReferencePrefixes_analytic_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m b : ℝ} (hm : 0 < m) (hb : 0 < b) (hb' : b ≤ 1 / 96) :
    ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ e₀ →
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ u : ℂ, ‖u‖ ≤ b → ∀ k, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
      ∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e)) := by
  obtain ⟨r, hr, hread⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm hb hb'
  obtain ⟨s, _, hs, _, hscalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl C bounds hm hb hb'
  refine ⟨min r s / 4, div_pos (lt_min hr hs) (by norm_num), ?_⟩
  intro D e he he₀ hlin hS
  have h4 : 4 * e ≤ min r s := by linarith
  have ha := hread D (4 * e) (by positivity) (h4.trans (min_le_left _ _)) hlin hS
  apply coefficientRgComplexReferencePrefixBeta_analytic_of_prescribed D (by positivity) hb
  · exact fun l hl j => (hscalar D l (4 * e) (by positivity) (h4.trans (min_le_right _ _))
      hlin (fun k => (hl k).le) hS j).2
  · exact fun n => (ha n).1
  · exact fun n => (ha n).2

end TiltedIsing.Impl.RG
