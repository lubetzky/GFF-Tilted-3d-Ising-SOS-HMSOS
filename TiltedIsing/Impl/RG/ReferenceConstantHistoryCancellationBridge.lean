-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceConstantHistoryCancellationCandidate
public import TiltedIsing.Impl.RG.CriticalFlowCanonicalNormalization
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-! # Internal comparison with the canonical pure-local beta -/

public section
namespace TiltedIsing.Impl.RG

/-- The normalized reference beta on the prescribed quartic history.
The canonical recursion starts with zero irrelevant endpoint, uses a
pure local quartic at each step and uses the linear shell pairing. -/
@[expose] noncomputable def normalizedPureReferenceBeta
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) (j : ℕ) : ℝ :=
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D l)
  let U : SourceRGAction D (j + 1) :=
    Quotient.mk (sourceRGActionSetoid D (j + 1)) (criticalCanonicalReferenceUnrescaled D l R.z j)
  U.localPart.quartic.re / (1 + R.z (j + 1)) ^ 2 - l j

/-- The pre-absorption quartic contribution on a finite canonical prefix. -/
@[expose] noncomputable def criticalCanonicalReferenceQuarticJet
    (D : AdaptedInfraredCutoffData) (j : ℕ)
    (l z : Fin (j + 1) → ℝ) : ℝ :=
  ((criticalCanonicalReferenceUnrescaled D (criticalExtendPrefix l)
    (criticalExtendPrefix z) j).localReadout (infraredScale D.shell (j + 1))).quartic.re -
      l (Fin.last j)

/-- The concrete readout implements the formula after eliminating the
scalar history, with the same unrescaled field convention. -/
theorem normalizedPureReferenceBeta_eq_normalizedReferenceBeta
    (D : AdaptedInfraredCutoffData) (l : CriticalQuarticHistory) (j : ℕ)
    (hden : let J := criticalCanonicalNormalizationJet D l
      let R := criticalCausalNormalization J
      1 + J.scalarJet j (fun i => J.lambda i.1) (fun i => R.z i.1) ≠ 0) :
    let J := criticalCanonicalNormalizationJet D l
    let R := criticalCausalNormalization J
    normalizedPureReferenceBeta D l j =
      normalizedReferenceBeta J R (criticalCanonicalReferenceQuarticJet D) j hden := by
  dsimp only
  let J := criticalCanonicalNormalizationJet D l
  let R := criticalCausalNormalization J
  change normalizedPureReferenceBeta D l j =
    normalizedReferenceBeta J R (criticalCanonicalReferenceQuarticJet D) j hden
  have hp (u : ℕ → ℝ) (k : ℕ) (hk : k ≤ j) :
      criticalExtendPrefix (fun i : Fin (j + 1) => u i.1) k = u k := by
    simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
  unfold normalizedReferenceBeta referenceBetaAtHistories criticalCanonicalReferenceQuarticJet
  rw [← (R.step j).1]
  change _ = (l j +
    (((criticalCanonicalReferenceUnrescaled D
      (criticalExtendPrefix (fun i : Fin (j + 1) => l i.1))
      (criticalExtendPrefix (fun i : Fin (j + 1) => R.z i.1)) j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re - l j)) /
    (1 + R.z (j + 1)) ^ 2 - l j
  rw [criticalCanonicalReferenceUnrescaled_congr_prefix D j (hp l) (hp R.z)]
  unfold normalizedPureReferenceBeta
  simp only [sourceRGAction_localPart_mk]
  change _ / (1 + R.z (j + 1)) ^ 2 - l j = _
  ring

/-- The isotropic cutoff of the actual outer chart consumed by the
canonical recursion, including the upper end of the matching shell. -/
@[expose] noncomputable def criticalGMT20ReferenceBetaChart
    (D : AdaptedInfraredCutoffData) : GMT20ReferenceBetaChart where
  scale := D.shell.dStar
  cutoff r := D.shell.chi (r, 0)
  cutoff_range r := by
    constructor
    · let R := max 2 (momentumNorm (r, 0))
      have hR : momentumNorm (R, 0) = R := by
        simp [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg
          (show 0 ≤ R from le_trans (by norm_num) (le_max_left _ _))]
      have h₂ : 2 ≤ momentumNorm (R, 0) := by rw [hR]; exact le_max_left _ _
      have hr : momentumNorm (r, 0) ≤ momentumNorm (R, 0) := by rw [hR]; exact le_max_right _ _
      simpa only [D.shell.chi_zero (R, 0) h₂] using
        D.shell.chi_antitone (r, 0) (R, 0) hr
    · rw [← D.shell.chi_one (0, 0) (by simp [momentumNorm])]
      exact D.shell.chi_antitone _ _ (by simpa [momentumNorm] using momentumNorm_nonneg (r, 0))
  cutoff_one r hr := by
    apply D.shell.chi_one
    simpa [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg hr.1] using hr.2
  cutoff_zero r hr := by
    apply D.shell.chi_zero
    simpa [momentumNorm, Real.sqrt_sq_eq_abs, abs_of_nonneg (show 0 ≤ r by linarith)] using hr

/-- The two cutoff profiles agree at every step in the outer chart. -/
theorem criticalGMT20ReferenceBetaChart_cutoff
    (D : AdaptedInfraredCutoffData) (j : ℕ) (q : ℝ × ℝ) :
    (criticalGMT20ReferenceBetaChart D).shellCutoff j (D.A q) =
      adaptedInfraredCutoff D j q := by
  change D.shell.chi (momentumNorm (D.A q) / infraredScale D.shell j, 0) =
    D.shell.chi (D.A ((infraredScale D.shell j)⁻¹ • q))
  apply D.shell.chi_radial
  have hs : 0 < infraredScale D.shell j := div_pos D.shell.dStar.property (by positivity)
  have h : 0 ≤ momentumNorm (D.A q) / infraredScale D.shell j :=
    div_nonneg (momentumNorm_nonneg _) hs.le
  rw [map_smul]
  have hm : (infraredScale D.shell j)⁻¹ • D.A q =
      ((D.A q).1 / infraredScale D.shell j, (D.A q).2 / infraredScale D.shell j) := by
    ext <;> simp [div_eq_inv_mul]
  rw [hm, momentumNorm_div _ _ hs]
  have haxis : ∀ u : ℝ, momentumNorm (u, 0) = |u| := by
    intro u
    simp [momentumNorm, Real.sqrt_sq_eq_abs]
  rw [haxis, abs_of_nonneg h]

/-- Pointwise momentum dictionary for the linear denominator. -/
theorem linearDispersion_eq_referenceIsotropicDirac (D : AdaptedInfraredCutoffData)
    (w : Fin 2) (q : ℝ × ℝ) :
    linearDispersion D.shell w q = referenceIsotropicDirac w (D.A q) := by
  fin_cases w
  · simpa [referenceIsotropicDirac] using D.linear_plus_coordinates q
  · change linearDispersion D.shell 1 q = referenceIsotropicDirac 1 (D.A q)
    rw [D.linear_minus_reflection, D.linear_plus_coordinates]
    change -starRingEnd ℂ ((D.A q).1 + Complex.I * (D.A q).2) = _
    simp [referenceIsotropicDirac, map_mul, Complex.conj_I]
    ring

/-- The scalar absorption factor in normalized fields, including the
cutoff on the scalar insertion in the denominator. -/
theorem criticalAbsorbedShell_eq_referenceIsotropicFormula
    (D : AdaptedInfraredCutoffData) (j : ℕ) (Z z : ℝ) (w : Fin 2) (q : ℝ × ℝ) :
    let p := D.A q
    let χ := fun k => D.shell.chi ((infraredScale D.shell k)⁻¹ • p)
    criticalAbsorbedShell D j Z z true w q =
      (1 + (z : ℂ)) * (((χ j - χ (j + 1) : ℝ) : ℂ) /
        ((1 + (z : ℂ) * (χ j : ℂ)) * referenceIsotropicDirac w p)) := by
  dsimp only
  rw [criticalAbsorbedShell, jetWickAdaptedRunningMultiplier, ite_eq_left rfl,
    linearDispersion_eq_referenceIsotropicDirac]
  simp only [adaptedInfraredShellCutoff, adaptedInfraredCutoff, map_smul]

/-- All normalized shells agree with the native prescription, including
the matching shell at index zero. -/
theorem criticalCausalShells_eq_gmt20Propagator
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℝ) (hz₀ : z 0 = 0)
    (hz : ∀ k, |z k| < 1) (j : ℕ) (w : Fin 2) (q : ℝ × ℝ) (hq : q ≠ 0) :
    let d := criticalHalfCutoff D
    criticalCausalShells d (criticalMatchingShell d (adaptedInfraredCutoff D 0) true)
      z (criticalCumulativeNormalization z) true j w q =
    (criticalGMT20ReferenceBetaChart D).propagator j ⟨z j, hz j⟩ w
      ⟨D.A q, fun h => hq (D.A.injective (h.trans D.A.map_zero.symm))⟩ := by
  dsimp only
  rw [criticalCausalShells_eq_outer D z _ hz₀ rfl, GMT20ReferenceBetaChart.propagator]
  dsimp only
  rw [criticalGMT20ReferenceBetaChart_cutoff, criticalGMT20ReferenceBetaChart_cutoff]
  rw [← linearDispersion_eq_referenceIsotropicDirac]
  simp only [jetWickAdaptedRunningMultiplier, ite_true, adaptedInfraredShellCutoff]

/-- A causal identification of the scalar jets and a comparison of the
signed quartic readouts imply equality of the normalized betas. The
comparison is valid in different quartic units, with a common nonzero
conversion factor for the coupling and the generated quartic jet. -/
theorem normalizedPureReferenceBeta_eq_gmt20Beta_of_jet_transport
    (D : AdaptedInfraredCutoffData) {J : GMT20ReferenceJetTerms} {t a : ℝ}
    (H : GMT20ReferenceBetaHistory (criticalGMT20ReferenceBetaChart D) J (a * t))
    (hscalar : ∀ j, H.z (j + 1) = (criticalCanonicalNormalizationJet D (fun _ => t)).scalarJet j
      (fun _ => t) (fun i => H.z i.val))
    (hquartic : ∀ j, a * ((criticalCanonicalReferenceUnrescaled D (fun _ => t) H.z j).localReadout
      (infraredScale D.shell (j + 1))).quartic.re = a * t + H.quartic j) (j : ℕ) :
    a * normalizedPureReferenceBeta D (fun _ => t) j = H.beta j := by
  let K := criticalCanonicalNormalizationJet D (fun _ => t)
  let R := criticalCausalNormalization K
  have hR : R.z = H.z := by
    funext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact R.z_zero.trans H.z_zero.symm
      | succ m =>
        rw [(R.step m).1, hscalar m]
        have hh : (fun i : Fin (m + 1) => R.z i.val) = fun i => H.z i.val :=
          funext fun i => ih i.val i.isLt
        rw [hh]
        rfl
  change a * (_ / (1 + R.z (j + 1)) ^ 2 - t) = H.beta j
  rw [show (criticalCausalNormalization (criticalCanonicalNormalizationJet D (fun _ => t))).z =
    R.z from rfl, hR]
  rw [sourceRGAction_localPart_mk, mul_sub, ← mul_div_assoc, hquartic]
  rfl

/-- Transfer the candidate decay to the concrete functional after the
internal jet dictionary. Both cutoffs refer to the same outer chart. -/
theorem normalizedPureReferenceBeta_flat_bound_of_gmt20Cancellation
    (D : AdaptedInfraredCutoffData) (Q : GMT20ReferenceBetaFamily (criticalGMT20ReferenceBetaChart D))
    {a : ℝ} (ha : a ≠ 0) (input : ReferenceConstantHistoryCancellationInput Q)
    (hjets : ∀ (t : {t : ℝ // |t| ≤ Q.radius.val}) j,
      a * normalizedPureReferenceBeta D (fun _ => t.val / a) j = (Q.history t).beta j) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  obtain ⟨e, C, he, heQ, hC, hbound⟩ := input
  have ha' : 0 < |a| := abs_pos.mpr ha
  refine ⟨e / |a|, C * |a|, div_pos he ha', mul_pos hC ha', ?_⟩
  intro t ht j
  have hat : |a * t| ≤ e := by
    rw [abs_mul, mul_comm]
    exact (le_div_iff₀ ha').mp ht
  let u : {t : ℝ // |t| ≤ Q.radius.val} := ⟨a * t, hat.trans heQ⟩
  have h := hbound u hat j
  rw [← hjets u j] at h
  change |a * normalizedPureReferenceBeta D (fun _ => (a * t) / a) j| ≤
    C * |a * t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) at h
  rw [mul_comm a t, mul_div_cancel_right₀ _ ha, abs_mul, abs_mul] at h
  apply le_of_mul_le_mul_left _ ha'
  calc
    |a| * |normalizedPureReferenceBeta D (fun _ => t) j| ≤ _ := h
    _ = _ := by ring

/-- GMT20 (6.96) uses the same decay with native index `h = -j`. -/
theorem referenceCancellation_gmtDecay_eq (j : ℕ) :
    (2 : ℝ) ^ ((1 / 2 : ℝ) * -(j : ℝ)) = (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
  congr 1
  ring

/-- The real finite-difference step of §5.4.2 [`sec:critical-flow`]. The second
derivative estimate is the internal Cauchy dependency. -/
theorem normalizedPureReferenceBeta_flat_deriv_of_cancellation
    (D : AdaptedInfraredCutoffData)
    (input : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → 2 * ε ≤ ε₀ → ∀ j : ℕ,
    let f := fun t => normalizedPureReferenceBeta D (fun _ => t) j
    (∀ s, |s| ≤ 2 * ε → DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
      |deriv (deriv f) s| ≤ M) →
    ∀ t, |t| ≤ ε → |deriv f t| ≤ C * ε * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j) := by
  obtain ⟨ε₀, K, hε₀, hK, hc⟩ := input
  refine ⟨ε₀, 5 * K + M, hε₀, by linarith, ?_⟩
  intro ε hε he j f hf t ht
  let a : ℝ := (2 : ℝ) ^ (-(1 / 4 : ℝ) * j)
  have ha : 0 < a := Real.rpow_pos_of_pos (by norm_num) _
  have ha₁ : a ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg j))
  have ha₂ : a ^ 2 = (2 : ℝ) ^ (-(1 / 2 : ℝ) * j) := by
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  let h := ε * a
  have hh : 0 < h := mul_pos hε ha
  have hle : h ≤ ε := mul_le_of_le_one_right hε.le ha₁
  have hin (x : ℝ) (hx : x ∈ Set.Icc t (t + h)) : |x| ≤ 2 * ε := by
    have ht' := abs_le.mp ht
    exact abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hft : DifferentiableOn ℝ f (Set.Icc t (t + h)) :=
    fun x hx => (hf x (hin x hx)).1.differentiableWithinAt
  obtain ⟨c, htc, hc'⟩ := exists_deriv_eq_slope f (show t < t + h by linarith)
    hft.continuousOn (hft.mono Set.Ioo_subset_Icc_self)
  have hslope : |deriv f c| ≤ 5 * K * ε * a := by
    have ht₁ := ht.trans (show ε ≤ 2 * ε by linarith)
    have hth := hin (t + h) ⟨by linarith, le_rfl⟩
    have h₀ : |f t| ≤ K * ε ^ 2 * a ^ 2 :=
      (hc t (ht₁.trans he) j).trans (by rw [← ha₂]; gcongr)
    have h₁ : |f (t + h)| ≤ K * (2 * ε) ^ 2 * a ^ 2 :=
      (hc (t + h) (hth.trans he) j).trans (by rw [← ha₂]; gcongr)
    rw [hc', add_sub_cancel_left, abs_div, abs_of_pos hh, div_le_iff₀ hh]
    exact (abs_sub _ _).trans (by dsimp only [h]; nlinarith)
  have hdc : |deriv f c - deriv f t| ≤ M * h := by
    have hb := (convex_Icc t (t + h)).norm_image_sub_le_of_norm_deriv_le
      (f := deriv f) (fun x hx => (hf x (hin x hx)).2.1)
      (fun x hx => by simpa only [Real.norm_eq_abs] using (hf x (hin x hx)).2.2)
      (Set.left_mem_Icc.mpr (by linarith)) ⟨htc.1.le, htc.2.le⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr htc.1.le)] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left (by linarith [htc.2]) hM)
  calc
    |deriv f t| = |deriv f c + (deriv f t - deriv f c)| := congrArg abs (by ring)
    _ ≤ |deriv f c| + |deriv f c - deriv f t| := by
      rw [abs_sub_comm (deriv f c) (deriv f t)]
      exact abs_add_le _ _
    _ ≤ _ := by dsimp only [h] at hdc; change _ ≤ _ * ε * a; linarith

/-- The constant-history contribution to §5.4.2 [`sec:critical-flow`] for two
terminal real quartics. -/
theorem normalizedPureReferenceBeta_flat_difference_of_cancellation
    (D : AdaptedInfraredCutoffData)
    (input : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ ε₀ → ∀ j : ℕ,
      |normalizedPureReferenceBeta D (fun _ => t) j| ≤
        C * |t| ^ 2 * (2 : ℝ) ^ (-(1 / 2 : ℝ) * j))
    (M : ℝ) (hM : 0 ≤ M) :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ ε : ℝ, 0 < ε → 2 * ε ≤ ε₀ → ∀ j : ℕ,
    let f := fun t => normalizedPureReferenceBeta D (fun _ => t) j
    (∀ s, |s| ≤ 2 * ε → DifferentiableAt ℝ f s ∧ DifferentiableAt ℝ (deriv f) s ∧
      |deriv (deriv f) s| ≤ M) →
    ∀ t t', |t| ≤ ε → |t'| ≤ ε →
      |f t - f t'| ≤ C * ε * (2 : ℝ) ^ (-(1 / 4 : ℝ) * j) * |t - t'| := by
  obtain ⟨ε₀, C, he, hC, hd⟩ :=
    normalizedPureReferenceBeta_flat_deriv_of_cancellation D input M hM
  refine ⟨ε₀, C, he, hC, ?_⟩
  intro ε hε he' j f hf t t' ht ht'
  have hsub (x : ℝ) (hx : x ∈ Set.Icc (-ε) ε) : |x| ≤ 2 * ε := by
    exact (abs_le.mpr hx).trans (by linarith)
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-ε) ε).norm_image_sub_le_of_norm_deriv_le (f := f)
      (fun x hx => (hf x (hsub x hx)).1)
      (fun x hx => by
        simpa only [Real.norm_eq_abs] using hd ε hε he' j hf x (abs_le.mpr hx))
      (abs_le.mp ht') (abs_le.mp ht)

end TiltedIsing.Impl.RG
