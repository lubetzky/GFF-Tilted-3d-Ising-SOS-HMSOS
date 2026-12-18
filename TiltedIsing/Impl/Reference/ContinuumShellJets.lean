-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalShellGram
public import TiltedIsing.Impl.RG.InfraredCovarianceMulti
import TiltedIsing.Impl.Reference.GMT17PureLocalRadialGevrey
import TiltedIsing.Impl.Reference.GMT17PureLocalShellDecay
import TiltedIsing.Impl.Reference.GMT17NativeInnerDefectCalculus
import TiltedIsing.Impl.RG.CoefficientRgShellControlAbsorbed
import Mathlib.Tactic

/-! # Uniform momentum derivatives of the absorbed reference shell -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT17NativeShell GMT20Parameters Set Filter
open scoped ContDiff Topology

private theorem coordinateJets_of_gevrey {f : ℝ × ℝ → ℂ} (hf : IsGevreyTwo f) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ContDiff ℝ ∞ f ∧
      ∀ q, InnerDefectJetBound f q A B := by
  obtain ⟨hs, A, B, hA, hB, hb⟩ := hf
  exact ⟨A, B, hA, hB, hs, fun q a b =>
    (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ hs.contDiffOn q
      (mem_univ q) a b).trans (hb _ _)⟩

private noncomputable def chartDispersion (P : GMT20Parameters) (w : ℤˣ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (P.sqrtDisc : ℂ) •
    ((-Complex.I) • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) +
      ((w : ℤ) : ℂ) • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))

private theorem chartDispersion_apply (P : GMT20Parameters) (w : ℤˣ) (q : ℝ × ℝ) :
    chartDispersion P w q = P.dispersion w (P.chart q) := by
  rw [P.dispersion_chart]
  simp [chartDispersion, smul_eq_mul, mul_add]

private theorem plainShell_coordinateJets (P : GMT20Parameters) {c : ℝ} (hc : 0 < c)
    (w : ℤˣ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ q, InnerDefectJetBound (P.shellMultiplier c 0 0 w) q A B := by
  have hF : IsGevreyTwo (fun q => (P.irShell c 0 q : ℂ)) := by
    have heq : (fun q => (P.irShell c 0 q : ℂ)) =
        (fun q => (P.irCutoff c 0 q : ℂ)) - fun q => (P.irCutoff c 1 q : ℂ) := by
      funext q
      exact Complex.ofReal_sub _ _
    rw [heq]
    exact isGevreyTwo_sub (isGevreyTwo_ofReal (P.irCutoff_gevrey c hc 0))
      (isGevreyTwo_ofReal (P.irCutoff_gevrey c hc 1))
  obtain ⟨A, B, hA, hB, hf, hj⟩ := coordinateJets_of_gevrey hF
  let D := chartDispersion P w
  let U : Set (ℝ × ℝ) := {q | D q ≠ 0}
  let δ := P.sqrtDisc * (c / 4)
  let C := (c + 1) * ‖D‖ + 1
  let R := max B (4 * (1 + δ⁻¹ * C))
  have hδ : 0 < δ := mul_pos P.sqrtDisc_pos (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < R := hB.trans_le (le_max_left _ _)
  have hU : IsOpen U := isOpen_ne_fun D.continuous continuous_const
  have hD (q : ℝ × ℝ) : ‖D q‖ = P.sqrtDisc * planeNorm q := by
    rw [show D q = _ from chartDispersion_apply P w q, P.norm_dispersion_chart]
  refine ⟨A * δ⁻¹, 2 * R, by positivity, by positivity, fun q => ?_⟩
  by_cases hq : c / 4 ≤ planeNorm q ∧ planeNorm q ≤ c
  · have hlow : δ ≤ ‖D q‖ := by
      rw [hD]
      exact mul_le_mul_of_nonneg_left hq.1 P.sqrtDisc_pos.le
    have hqU : q ∈ U := norm_pos_iff.mp (hδ.trans_le hlow)
    have hqnorm : ‖q‖ ≤ c := by
      rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le ((abs_fst_le_planeNorm q).trans hq.2) ((abs_snd_le_planeNorm q).trans hq.2)
    have hDj : InnerDefectJetBound D q C 1 := by
      intro i j
      apply (shellMultiPartial_norm_le_iteratedFDeriv isOpen_univ D.contDiff.contDiffOn
        q (mem_univ q) i j).trans
      generalize i + j = n
      rcases n with _ | _ | n
      · simp only [norm_iteratedFDeriv_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, one_pow, mul_one]
        exact (D.le_opNorm q).trans (by dsimp [C]; nlinarith only [hqnorm, norm_nonneg D])
      · rw [show 0 + 1 = (1 : ℕ) from rfl, norm_iteratedFDeriv_one, D.fderiv]
        norm_num only [Nat.factorial_one, Nat.cast_one, one_pow, mul_one]
        dsimp [C]
        nlinarith [norm_nonneg D]
      · rw [← norm_iteratedFDeriv_fderiv (n := n + 1)]
        rw [show fderiv ℝ (⇑D) = (fun _ => D) by funext y; exact D.fderiv]
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
        positivity
    have hDi : InnerDefectJetBound (fun y => (D y)⁻¹) q δ⁻¹ R := (hDj.inv hU hqU D.contDiff.contDiffOn (fun _ hx => hx)
      hδ hC zero_lt_one hlow).mono (by positivity) (by positivity)
        le_rfl (by simpa only [mul_one, R] using le_max_right B (4 * (1 + δ⁻¹ * C)))
    have hF' : InnerDefectJetBound (fun y => (P.irShell c 0 y : ℂ)) q A R :=
      (hj q).mono hA.le hB.le le_rfl (le_max_left _ _)
    have heq : P.shellMultiplier c 0 0 w = fun x => (P.irShell c 0 x : ℂ) * (D x)⁻¹ := by
      funext x
      rw [show D x = _ from chartDispersion_apply P w x, GMT20Parameters.shellMultiplier,
        GMT20Parameters.absorbedShell]
      simp [div_eq_mul_inv]
    rw [heq]
    exact hF'.mul hU hqU hf.contDiffOn (D.contDiff.contDiffOn.inv (fun _ hx => hx))
      hA.le (by positivity) hR.le hDi
  · have hzero : P.shellMultiplier c 0 0 w =ᶠ[𝓝 q] fun _ => (0 : ℂ) := by
      rcases not_and_or.mp hq with h | h
      · filter_upwards [(isOpen_Iio.preimage GMT20Parameters.continuous_planeNorm).mem_nhds
          (lt_of_not_ge h)] with x hx
        exact P.shellMultiplier_zero_eq_zero c hc w (Or.inl (mem_Iio.mp hx).le)
      · filter_upwards [(isOpen_Ioi.preimage GMT20Parameters.continuous_planeNorm).mem_nhds
          (lt_of_not_ge h)] with x hx
        exact P.shellMultiplier_zero_eq_zero c hc w (Or.inr (mem_Ioi.mp hx).le)
    intro a b
    rw [innerDefect_jetBound_zero_of_eventuallyEq hzero, norm_zero]
    positivity

/-- The full complex dressing has uniform coordinate Gevrey bounds on
the first reference shell. The first-shell radius and the cutoff of
the native reference parameters are retained (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem absorbedShellMultiplier_unit_coordinateJets (P : GMT20Parameters)
    {c : ℝ} (hc : 0 < c) (w : ℤˣ) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ z : ℂ, ‖z‖ ≤ 1 / 2 →
      ContDiff ℝ ∞ (P.shellMultiplier c 0 z w) ∧
      ∀ a b q, ‖shellMultiPartial (P.shellMultiplier c 0 z w) (a, b) q‖ ≤
        A * B ^ (a + b) * (Nat.factorial (a + b) : ℝ) ^ 2 := by
  obtain ⟨A, B, hA, hB, hplain⟩ := plainShell_coordinateJets P hc w
  obtain ⟨C, S, hC, hS, hf, hj⟩ :=
    coordinateJets_of_gevrey (isGevreyTwo_ofReal (P.irCutoff_gevrey c hc 0))
  let T := max B (4 * S * (1 + (1 / 2 : ℝ)⁻¹ * (1 + C)))
  have hT : 0 < T := hB.trans_le (le_max_left _ _)
  refine ⟨(3 / 2 * A) * (1 / 2 : ℝ)⁻¹, 2 * T, by positivity, by positivity, fun z hz => ?_⟩
  let f := fun q => (P.irCutoff c 0 q : ℂ)
  let u := fun q : ℝ × ℝ => 1 + z * f q
  have hu : ContDiff ℝ ∞ u := contDiff_const.add (contDiff_const.mul hf)
  have hnorm (q : ℝ × ℝ) : 1 / 2 ≤ ‖u q‖ := by
    have ht : ‖z * f q‖ ≤ 1 / 2 := by
      unfold f GMT20Parameters.irCutoff GMT20Parameters.irProfile
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (P.chi.nonneg _)]
      exact (mul_le_of_le_one_right (norm_nonneg z) (P.chi.le_one _)).trans hz
    have h := norm_sub_norm_le (1 : ℂ) (-(z * f q))
    rw [norm_one, norm_neg, sub_neg_eq_add] at h
    change 1 / 2 ≤ ‖1 + z * f q‖
    linarith
  have hne (q) : u q ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hnorm q))
  have hui : ContDiff ℝ ∞ (fun q => (u q)⁻¹) := hu.inv hne
  have hplain' := P.contDiff_shellMultiplier_zero c hc w
  have hnum : ContDiff ℝ ∞ (fun q => (1 + z) * P.shellMultiplier c 0 0 w q) :=
    contDiff_const.mul hplain'
  have heq : P.shellMultiplier c 0 z w =
      fun q => ((1 + z) * P.shellMultiplier c 0 0 w q) * (u q)⁻¹ := by
    funext q
    simp only [GMT20Parameters.shellMultiplier, GMT20Parameters.absorbedShell, u, f, zero_mul,
      add_zero, mul_one, div_eq_mul_inv]
    ring
  rw [heq]
  refine ⟨hnum.mul hui, fun a b q => ?_⟩
  have h1 : InnerDefectJetBound (fun _ => 1) q 1 S := by
    intro i j
    by_cases h : i + j = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by omega
      simp [shellMultiPartial, shellPartialXIterate, shellPartialYIterate]
    · rw [congrFun (shellMultiPartial_const i j 1 (Nat.pos_of_ne_zero h)) q, norm_zero]
      positivity
  have hzj := ((hj q).const_mul hf z).mono (by positivity) hS.le
    (mul_le_of_le_one_left hC.le (hz.trans (by norm_num))) le_rfl
  have huj := ((h1.add hzj contDiff_const (contDiff_const.mul hf)).inv isOpen_univ (mem_univ q)
    hu.contDiffOn (fun x _ => hne x) (by norm_num) (by positivity) hS (hnorm q)).mono
      (by positivity) (by positivity) le_rfl (le_max_right B _)
  have h1z : ‖1 + z‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hnj : InnerDefectJetBound (fun x => (1 + z) * P.shellMultiplier c 0 0 w x)
      q (3 / 2 * A) T := ((hplain q).const_mul hplain' (1 + z)).mono (by positivity) hB.le
    (mul_le_mul_of_nonneg_right h1z hA.le) (le_max_left _ _)
  exact hnj.mul isOpen_univ (mem_univ q) hnum.contDiffOn hui.contDiffOn
    (by positivity) (by positivity) hT.le huj a b

end TiltedIsing.Impl.Reference.Packet7R1
