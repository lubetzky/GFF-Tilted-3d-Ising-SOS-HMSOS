-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalyticMarks
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceCauchy
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CoefficientRgCriticalHistoryDirections
import TiltedIsing.Impl.RG.CoefficientRgPhysicalS2PrefixScaling
import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
import Mathlib.Tactic

/-! # The reference beta after subtracting the terminal flat history -/

public section

open Set Metric
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem terminalVariation_linear_apply {j : ℕ}
    (L : (Fin (j + 1) → ℂ) →L[ℂ] ℂ) (a : Fin (j + 1) → ℂ) :
    L a = ∑ k, a k * L (Pi.single k 1) := by
  have ha : (∑ k : Fin (j + 1), a k • Pi.single k (1 : ℂ)) = a := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [← ha]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- The derivative and mixed derivative bounds give the off-diagonal
part of the telescope at the terminal quartic (§5.4.2 [`sec:critical-flow`]).
By choosing the first history flat, the same estimate gives the size. -/
private theorem terminalVariation_le_of_complexMarks {j : ℕ}
    (f : (Fin (j + 1) → ℂ) → ℂ) {e A θ b L M N : ℝ}
    (he : 0 < e) (hA : 0 ≤ A) (hθ : 0 ≤ θ) (hb : 0 < b) (hθb : θ < b)
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hana : AnalyticOnNhd ℂ f (ball 0 (4 * e)))
    (hmark : ∀ v, ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
      ‖fderiv ℂ f v (Pi.single k 1)‖ ≤ A * θ ^ (j - k.val) * e)
    (u u' : Fin (j + 1) → ℂ) (hu : ‖u‖ ≤ e) (hu' : ‖u'‖ ≤ e)
    (ha : ∀ k, ‖u k - u (Fin.last j)‖ ≤ L * b ^ k.val)
    (ha' : ∀ k, ‖(u' k - u' (Fin.last j)) - (u k - u (Fin.last j))‖ ≤ M * b ^ k.val)
    (hsup : ‖u' - u‖ ≤ N) :
    ‖(f u' - f (fun _ => u' (Fin.last j))) - (f u - f (fun _ => u (Fin.last j)))‖ ≤
      (A * (e * M + L * N)) * ((1 - θ / b)⁻¹ * b ^ j) := by
  let c (v : Fin (j + 1) → ℂ) : Fin (j + 1) → ℂ := fun _ => v (Fin.last j)
  let a (v : Fin (j + 1) → ℂ) := v - c v
  let w (v : Fin (j + 1) → ℂ) (t : ℝ) := c v + t • a v
  have hw (v : Fin (j + 1) → ℂ) (t : ℝ) : w v t = (1 - t) • c v + t • v := by
    simp only [w, a, sub_smul, one_smul, smul_sub]
    abel
  have hc (v : Fin (j + 1) → ℂ) : ‖c v‖ ≤ ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun _ => norm_le_pi_norm v (Fin.last j))
  have hline (v : Fin (j + 1) → ℂ) (hv : ‖v‖ ≤ e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖w v t‖ ≤ e := by
    rw [hw]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hc v).trans hv) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hv ht.1)).trans_eq (by ring)
  have hpath {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖w u' t - w u t‖ ≤ N := by
    have heq : w u' t - w u t = (1 - t) • c (u' - u) + t • (u' - u) := by
      rw [hw, hw]
      change (1 - t) • c u' + t • u' - ((1 - t) • c u + t • u) =
        (1 - t) • (c u' - c u) + t • (u' - u)
      rw [smul_sub, smul_sub]
      abel
    rw [heq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left ((hc _).trans hsup) (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hsup ht.1)).trans_eq (by ring)
  let m (k : Fin (j + 1)) (v : Fin (j + 1) → ℂ) := fderiv ℂ f v (Pi.single k 1)
  have hmix (k : Fin (j + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖m k (w u' t) - m k (w u t)‖ ≤ (A * θ ^ (j - k.val)) * N := by
    let ev : (((Fin (j + 1) → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ) :=
      ContinuousLinearMap.apply ℂ ℂ (Pi.single k 1)
    have hm : AnalyticOnNhd ℂ (m k) (ball 0 (4 * e)) := ev.comp_analyticOnNhd hana.fderiv
    exact (coefficientRgReferenceMark_sub_le_of_complexBound (m k) he hm
      (fun v hv => hmark v hv k)
      (mem_closedBall_zero_iff.mpr ((hline u hu ht).trans (by linarith)))
      (mem_closedBall_zero_iff.mpr ((hline u' hu' ht).trans (by linarith)))).trans
        (mul_le_mul_of_nonneg_left (hpath ht) (by positivity))
  have hder (v : Fin (j + 1) → ℂ) (hv : ‖v‖ ≤ e) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (w v s)) (fderiv ℂ f (w v t) (a v)) t := by
    have hl : HasDerivAt (w v) (a v) t := by
      simpa only [w, one_smul] using ((hasDerivAt_id' t).smul_const (a v)).const_add (c v)
    have hf := (hana (w v t) (mem_ball_zero_iff.mpr
      ((hline v hv ht).trans_lt (by linarith)))).differentiableAt.hasFDerivAt
    exact (hf.restrictScalars ℝ).comp_hasDerivAt t hl
  have hnorm {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℂ f (w u' t) (a u') - fderiv ℂ f (w u t) (a u)‖ ≤
        (A * (e * M + L * N)) * ((1 - θ / b)⁻¹ * b ^ j) := by
    rw [terminalVariation_linear_apply, terminalVariation_linear_apply, ← Finset.sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    have hterm (k : Fin (j + 1)) :
        ‖a u' k * m k (w u' t) - a u k * m k (w u t)‖ ≤
          (A * (e * M + L * N)) * (θ ^ (j - k.val) * b ^ k.val) := by
      let x := m k (w u t)
      let y := m k (w u' t)
      change ‖a u' k * y - a u k * x‖ ≤ _
      rw [show a u' k * y - a u k * x = (a u' k - a u k) * y + a u k * (y - x) by ring]
      calc
        _ ≤ ‖a u' k - a u k‖ * ‖y‖ + ‖a u k‖ * ‖y - x‖ := by
          simpa only [norm_mul] using norm_add_le ((a u' k - a u k) * y) (a u k * (y - x))
        _ ≤ (M * b ^ k.val) * (A * θ ^ (j - k.val) * e) +
            (L * b ^ k.val) * ((A * θ ^ (j - k.val)) * N) :=
          add_le_add
            (mul_le_mul (ha' k) (hmark _ ((hline u' hu' ht).trans (by linarith)) k)
              (norm_nonneg _) (by positivity))
            (mul_le_mul (ha k) (hmix k ht) (norm_nonneg _) (by positivity))
        _ = _ := by ring
    refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
    rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k => θ ^ (j - k) * b ^ k)]
    exact mul_le_mul_of_nonneg_left (criticalBeta_memory_sum_le hθ hb hθb j) (by positivity)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => ((hder u' hu' ht).sub (hder u hu ht)).hasDerivWithinAt)
    (fun t ht => hnorm ⟨ht.1, ht.2.le⟩)
  have h0 (v : Fin (j + 1) → ℂ) : w v 0 = c v := by simp [w]
  have h1 (v : Fin (j + 1) → ℂ) : w v 1 = v := by
    rw [hw]
    simp
  simp only [Pi.sub_apply, h0, h1] at h
  rw [show (f u' - f (fun _ => u' (Fin.last j))) - (f u - f (fun _ => u (Fin.last j))) =
    (f u' - f u) - (f (c u') - f (c u)) by dsimp only [c]; ring]
  exact h

private theorem terminalVariation_tail {u : ℕ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hinc : ∀ k, criticalFlowHistoryWeight k * |u (k + 1) - u k| ≤ L)
    {k j : ℕ} (hkj : k ≤ j) :
    |u j - u k| ≤ criticalFlowHistoryDecayConstant * L * criticalTailRatio ^ k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hkj
  have hsum (n : ℕ) : |u (k + n) - u k| ≤
      L * criticalTailRatio ^ k * ∑ i ∈ Finset.range n, criticalTailRatio ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have ht : u (k + (n + 1)) - u k =
          (u (k + n) - u k) + (u (k + n + 1) - u (k + n)) := by
        rw [← Nat.add_assoc]
        ring
      rw [ht]
      refine (abs_add_le _ _).trans ?_
      apply add_le_add ih
      rw [mul_assoc, ← pow_add]
      calc
        _ = (criticalFlowHistoryWeight (k + n) * |u (k + n + 1) - u (k + n)|) *
            criticalTailRatio ^ (k + n) := by
          rw [mul_right_comm, criticalFlowHistoryWeight_mul_ratio, one_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (hinc (k + n)) (by positivity [criticalTailRatio_pos])
  have hb : (∑ i ∈ Finset.range n, criticalTailRatio ^ i) ≤ criticalFlowHistoryDecayConstant := by
    change _ ≤ (1 - criticalTailRatio)⁻¹
    rw [← tsum_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one]
    exact (summable_geometric_of_lt_one criticalTailRatio_pos.le criticalTailRatio_lt_one).sum_le_tsum
      _ (fun i _ => pow_nonneg criticalTailRatio_pos.le _)
  exact (hsum n).trans ((mul_le_mul_of_nonneg_left hb
    (mul_nonneg hL (pow_nonneg criticalTailRatio_pos.le _))).trans_eq (by ring))

private theorem terminalVariation_increment
    {G : SourceCriticalHistory} {e ρ : ℝ} (hG : SourceCriticalHistorySmall G e ρ) (k : ℕ) :
    criticalFlowHistoryWeight k * |G.lambda (k + 1) - G.lambda k| ≤ ρ :=
  (le_csSup G.lambdaIncrementWeightedBounded ⟨k, rfl⟩).trans hG.2.2.1

/-- Uniform complex marks and real restriction for the actual sampled reference
beta in one adapted chart (§5.4.1 [`sec:infrared-scales`]; the proof of Lemma 5.22 [`lem:reference-history-derivatives`]). The radius is
fixed before the real quartic history and the terminal shell. -/
theorem normalizedPureReferenceBeta_complexRestrictionAndMarks
    (D : AdaptedInfraredCutoffData) :
    ∃ e₀ A θ : ℝ, 0 < e₀ ∧ 0 < A ∧ 0 < θ ∧ θ < criticalTailRatio ∧
      ∀ e : ℝ, 0 < e → e ≤ e₀ →
        (∀ j, AnalyticOnNhd ℂ (coefficientRgComplexReferencePrefixBeta D j) (ball 0 (4 * e))) ∧
        (∀ j (v : Fin (j + 1) → ℂ), ‖v‖ ≤ 3 * e → ∀ k : Fin (j + 1),
          ‖fderiv ℂ (coefficientRgComplexReferencePrefixBeta D j) v (Pi.single k 1)‖ ≤
            A * θ ^ (j - k.val) * e) ∧
        ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ e) → ∀ j,
          normalizedPureReferenceBeta D l j =
            (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re := by
  let M : ℝ := max 1 ‖D.A.toContinuousLinearMap‖
  let I : ℝ := max 1 ‖D.A.symm.toContinuousLinearMap‖
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferenceShellBounds_uniform_of_chart (fun _ : Unit => D) D.shell.chi
      D.shell.chi_gevreyTwo (fun _ => rfl) M I D.shell.dStar.val
      (zero_lt_one.trans_le (le_max_left _ _)) (zero_lt_one.trans_le (le_max_left _ _))
      D.shell.dStar.property (fun _ => le_max_right _ _) (fun _ => le_max_right _ _) (fun _ => le_rfl)
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨a, ha, hC⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, bounds⟩ := hC ⟨min a κ, lt_min ha hκ⟩ (min_le_left _ _)
    c₁ cΓ hc₁ hcΓ
  let m := ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖
  have hm : 0 < m := by
    apply norm_pos_iff.mpr
    intro hzero
    have he : D.shell.differential 0 (jetMomentumBasis 0) = D.shell.differential 0 0 := by
      rw [map_zero]
      exact hzero
    simpa [jetMomentumBasis] using (D.shell.differential_bijective 0).injective he
  have hS (z : ℕ → ℂ) (k : ℕ) (hz : ‖z k‖ ≤ 1 / 96) :
      SourceRGShellBounds D k C.κ C.c₁ C.cΓ (criticalComplexShells D z true k) := by
    obtain ⟨⟨hsupp, ⟨T⟩⟩, hsm⟩ := hShell () z k hz
    exact ⟨⟨hsupp, by
      rw [hCκ, hC₁, hCΓ]
      exact referencePlanar_shellControl_mono T (le_of_lt (lt_min ha hκ)) (min_le_right _ _)⟩, hsm⟩
  have htree (u : ℂ) (hu : ‖u‖ ≤ 1 / 96) (k : ℕ) :=
    (hS (fun _ => u) k hu).1.2
  obtain ⟨rA, A, θ, hrA, hA, hθ, hθb, hmarks⟩ :=
    coefficientRgCausalReference_analytic_mark_of_shellControl C bounds hm
  obtain ⟨rZ, _, hrZ, _, hz⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl C bounds hm
    (by norm_num : (0 : ℝ) < 1 / 96) le_rfl
  obtain ⟨rS, hrS, hSlope⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds C bounds hm
  refine ⟨min rA (min rZ rS), A, θ, lt_min hrA (lt_min hrZ hrS), hA, hθ, hθb, ?_⟩
  intro e he her
  obtain ⟨hAna, hMark⟩ := hmarks D e he (her.trans (min_le_left _ _)) le_rfl htree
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
    (hz D L e he.le (her.trans ((min_le_right _ _).trans (min_le_left _ _)))
      le_rfl hL htree k).2
  rw [normalizedPureReferenceBeta_congr_quarticPrefix D j
    (l' := criticalExtendPrefix v) (fun k hk => by
      simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk), v])]
  apply normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope D j v
  · exact (hSlope D (criticalComplexPureHistory L) e he.le
      (her.trans ((min_le_right _ _).trans (min_le_right _ _))) le_rfl hL hS).reference_slope
  · intro k hk
    have hb := hratio (k + 1)
    change 1 + criticalComplexScalarHistory D L (k + 1) = 0 at hk
    rw [show criticalComplexScalarHistory D L (k + 1) = -1 by linear_combination hk,
      norm_neg, norm_one] at hb
    norm_num at hb

/-- Terminal-flat subtraction on the actual sampled beta at fixed dispersion.
The uniform analytic mark gives both the weighted size and the two-history
difference. The estimate uses only history variation at this chart, so it
applies independently of constant-history cancellation (§5.4.2 [`sec:critical-flow`]). -/
theorem normalizedPureReferenceBeta_terminalVariation
    (D : AdaptedInfraredCutoffData) :
    ∃ e₀ B : ℝ, 0 < e₀ ∧ 0 < B ∧
      ∀ e ρ : ℝ, 0 < e → e ≤ e₀ → 0 ≤ ρ →
      let residual : SourceCriticalHistory → ℕ → ℝ := fun H j =>
        normalizedPureReferenceBeta D H.lambda j -
          normalizedPureReferenceBeta D (fun _ => H.lambda j) j
      (∀ H, SourceCriticalHistorySmall H e ρ → ∀ j,
        criticalFlowHistoryWeight j * |residual H j| ≤ B * e * ρ) ∧
      (∀ H H', SourceCriticalHistorySmall H e ρ → SourceCriticalHistorySmall H' e ρ →
        H.lambda 0 = H'.lambda 0 → ∀ j,
        criticalFlowHistoryWeight j * |residual H' j - residual H j| ≤
          B * e * (sourceCriticalHistoryDistance H H').toReal) := by
  obtain ⟨e₀, A, θ, he₀, hA, hθ, hθb, hmarks⟩ :=
    normalizedPureReferenceBeta_complexRestrictionAndMarks D
  let c := criticalFlowHistoryDecayConstant
  let K := (1 - θ / criticalTailRatio)⁻¹
  let B := A * (c + c ^ 2) * K
  have hc : 0 < c := inv_pos.mpr (sub_pos.mpr criticalTailRatio_lt_one)
  have hK : 0 < K := inv_pos.mpr (sub_pos.mpr ((div_lt_one criticalTailRatio_pos).mpr hθb))
  refine ⟨e₀, B, he₀, by dsimp only [B]; positivity, ?_⟩
  intro e ρ he her hρ residual
  obtain ⟨hAna, hMark, hreal⟩ := hmarks e he her
  let p (l : ℕ → ℝ) (j : ℕ) : Fin (j + 1) → ℂ := fun k => l k.val
  have hp (l : ℕ → ℝ) (hl : ∀ k, |l k| ≤ e) (j : ℕ) : ‖p l j‖ ≤ e :=
    (pi_norm_le_iff_of_nonneg he.le).mpr (fun k => by
      simpa only [p, Complex.norm_real, Real.norm_eq_abs] using hl k.val)
  have hres (G : SourceCriticalHistory) (hG : SourceCriticalHistorySmall G e ρ) (j : ℕ) :
      residual G j = (coefficientRgComplexReferencePrefixBeta D j (p G.lambda j) -
        coefficientRgComplexReferencePrefixBeta D j (fun _ => p G.lambda j (Fin.last j))).re := by
    have hf := hreal (fun _ => G.lambda j) (fun _ => hG.1 j) j
    change normalizedPureReferenceBeta D G.lambda j -
      normalizedPureReferenceBeta D (fun _ => G.lambda j) j = _
    rw [Complex.sub_re, ← hreal G.lambda hG.1 j, hf]
    rfl
  have hhalf (j : ℕ) (x : ℝ) : criticalFlowHistoryWeight j * (x * criticalTailRatio ^ j) = x := by
    rw [mul_left_comm, criticalFlowHistoryWeight_mul_ratio, mul_one]
  constructor
  · intro H hH j
    let u := p H.lambda j
    let v : Fin (j + 1) → ℂ := fun _ => u (Fin.last j)
    have hv : ‖v‖ ≤ e :=
      (pi_norm_le_iff_of_nonneg he.le).mpr (fun _ => (norm_le_pi_norm u (Fin.last j)).trans (hp _ hH.1 j))
    have h := terminalVariation_le_of_complexMarks _ he hA.le hθ.le criticalTailRatio_pos hθb
      (L := 0) (M := c * ρ) (N := ‖u - v‖) (by norm_num) (mul_nonneg hc.le hρ) (norm_nonneg _)
      (hAna j) (hMark j) v u hv (hp _ hH.1 j)
      (fun _ => by simp [v]) (fun k => by
        simpa only [v, u, p, Fin.val_last, sub_self, sub_zero, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] using
          terminalVariation_tail hρ (terminalVariation_increment hH) (Nat.le_of_lt_succ k.isLt)) le_rfl
    simp only [v, sub_self, sub_zero, zero_mul, add_zero] at h
    have hbound := (Complex.abs_re_le_norm _).trans h
    rw [← hres H hH j] at hbound
    calc
      _ ≤ criticalFlowHistoryWeight j * ((A * (e * (c * ρ))) * (K * criticalTailRatio ^ j)) :=
        mul_le_mul_of_nonneg_left hbound (criticalFlowHistoryWeight_positive j).le
      _ = (A * (e * (c * ρ))) * K := by rw [← mul_assoc _ K _, hhalf]
      _ ≤ B * e * ρ := by
        dsimp only [B]
        nlinarith only [mul_nonneg (a := A * c ^ 2 * K) (by positivity) (mul_nonneg he.le hρ)]
  · intro H H' hH hH' h₀ j
    let d := (sourceCriticalHistoryDistance H H').toReal
    have hd₀ : 0 ≤ d := ENNReal.toReal_nonneg
    obtain ⟨hd, _, hsup⟩ := coefficientRgComplexHistoryOfReal_direction_of_small hρ hH hH' h₀
    have hincrement (k : ℕ) : criticalFlowHistoryWeight k *
        |(H'.lambda (k + 1) - H.lambda (k + 1)) - (H'.lambda k - H.lambda k)| ≤ d := by
      rw [show (H'.lambda (k + 1) - H.lambda (k + 1)) - (H'.lambda k - H.lambda k) =
          -((H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k)) by ring, abs_neg]
      apply (ENNReal.ofReal_le_ofReal_iff hd₀).mp
      rw [ENNReal.ofReal_toReal hd.ne]
      exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_max_right ‖H.q k - H'.q k‖ _)
        (criticalFlowHistoryWeight_positive k).le)).trans (le_iSup (fun k => ENNReal.ofReal
          (criticalFlowHistoryWeight k * max ‖H.q k - H'.q k‖
            |(H.lambda (k + 1) - H.lambda k) - (H'.lambda (k + 1) - H'.lambda k)|)) k)
    have h := terminalVariation_le_of_complexMarks _ he hA.le hθ.le criticalTailRatio_pos hθb
      (L := c * ρ) (M := c * d) (N := c * d)
      (mul_nonneg hc.le hρ) (mul_nonneg hc.le hd₀) (mul_nonneg hc.le hd₀)
      (hAna j) (hMark j) (p H.lambda j) (p H'.lambda j) (hp _ hH.1 j) (hp _ hH'.1 j)
      (fun k => by
        simpa only [p, Fin.val_last, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_sub_comm] using terminalVariation_tail hρ (terminalVariation_increment hH)
            (Nat.le_of_lt_succ k.isLt))
      (fun k => by
        simp only [p, Fin.val_last, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        rw [show (H'.lambda k.val - H'.lambda j) - (H.lambda k.val - H.lambda j) =
          -((H'.lambda j - H.lambda j) - (H'.lambda k.val - H.lambda k.val)) by ring, abs_neg]
        exact terminalVariation_tail (u := fun k => H'.lambda k - H.lambda k) hd₀ hincrement (Nat.le_of_lt_succ k.isLt))
      ((pi_norm_le_iff_of_nonneg (mul_nonneg hc.le hd₀)).mpr (fun k => hsup k.val))
    have hbound := (Complex.abs_re_le_norm _).trans h
    rw [Complex.sub_re, ← hres H hH j, ← hres H' hH' j] at hbound
    calc
      _ ≤ criticalFlowHistoryWeight j * ((A * (e * (c * d) + c * ρ * (c * d))) *
          (K * criticalTailRatio ^ j)) := mul_le_mul_of_nonneg_left hbound (criticalFlowHistoryWeight_positive j).le
      _ = (A * (e * (c * d) + c * ρ * (c * d))) * K := by rw [← mul_assoc _ K _, hhalf]
      _ ≤ B * e * d := by
        dsimp only [B]
        nlinarith only [mul_le_mul_of_nonneg_right hH.2.2.2 (show 0 ≤ A * c ^ 2 * K * d by positivity)]

end TiltedIsing.Impl.RG
