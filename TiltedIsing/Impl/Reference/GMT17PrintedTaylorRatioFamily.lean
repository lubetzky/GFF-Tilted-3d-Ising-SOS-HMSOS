-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedComparisonGate
public import TiltedIsing.Impl.Reference.GMT17PrintedTaylorRatioVariation
import TiltedIsing.Impl.RG.CoefficientRgReferenceCanonicalRealChart
import TiltedIsing.Impl.RG.CoefficientRgUniformComplexReferenceShell
import TiltedIsing.Impl.RG.CoefficientRgUniformReferencePrefix
import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import Mathlib.Tactic

/-! # The real prescribed Taylor readouts on common chart families -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG
open scoped BigOperators

private theorem realPrefix_to_complex {j : ℕ} (x : Fin (j + 1) → ℝ) :
    (fun k => (criticalExtendPrefix x k : ℂ)) =
      criticalExtendComplexPrefix (fun i => (x i : ℂ)) := by
  funext k
  by_cases hk : k < j + 1
  · simp only [criticalExtendPrefix, criticalExtendComplexPrefix, dite_eq_left hk]
  · simp only [criticalExtendPrefix, criticalExtendComplexPrefix, dite_eq_right hk, Complex.ofReal_zero]

/-- The row-5 Taylor scalar and raw quartic on a finite real prefix are the
two complex prescribed readouts on the same coordinates. The scalar of the
real normalization uses the real part. -/
theorem printedTaylorReadouts_eq_complex_prefix (D : AdaptedInfraredCutoffData)
    (j : ℕ) (q z : Fin (j + 1) → ℝ) (hz : z 0 = 0) :
    let u := criticalExtendPrefix q
    let ρ := criticalExtendPrefix z
    let Q := fun i => (q i : ℂ)
    let Z := fun i => (z i : ℂ)
    criticalReferenceScalarReadout D j (criticalCanonicalReferenceUnrescaled D u ρ j) =
        (criticalComplexPrefixScalar D j (Q, Z)).re ∧
      canonicalReferenceRawQuartic D u ρ j =
        criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix Q)
          (criticalExtendComplexPrefix Z) j := by
  intro u ρ Q Z
  have hρ : ρ 0 = 0 := by
    simpa [ρ, criticalExtendPrefix, Nat.zero_lt_succ] using hz
  have hU := criticalCanonicalReferenceUnrescaled_eq_complex D u ρ hρ j
  have hq : (fun k => (u k : ℂ)) = criticalExtendComplexPrefix Q := realPrefix_to_complex q
  have hz' : (fun k => (ρ k : ℂ)) = criticalExtendComplexPrefix Z := realPrefix_to_complex z
  rw [hq, hz'] at hU
  simp only [canonicalReferenceRawQuartic, criticalReferenceScalarReadout, hU,
    criticalComplexPrefixScalar, criticalComplexPrescribedScalar, criticalComplexPrescribedQuartic,
    sourceRGAction_localPart_mk, and_self]

private theorem canonicalTaylorRatio_guard_of_shellControl
    {κ c₁ cΓ m g : ℝ} (hκ : 0 < κ) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hm : 0 < m) (hg : 0 < g) (hg' : g ≤ 1 / 96) :
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧
      ∀ (D : AdaptedInfraredCutoffData),
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ z : ℂ, ‖z‖ ≤ 1 / 96 → ∀ j, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => z) true j))
          κ (infraredScale D.shell j) c₁ cΓ)) →
        ∀ (J : ℕ) (u : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ r →
          (∀ k ≤ J, |u k| ≤ e) → ∀ k ≤ J + 1,
          |(criticalCausalNormalization (criticalCanonicalNormalizationJet D u)).z k| ≤ A * e^2 ∧
          A * e^2 ≤ g / 2 := by
  obtain ⟨r, K, hr, hK, hRead⟩ :=
    coefficientRgCanonicalReferencePrefix_scalar_le_of_shellControl κ c₁ cΓ hκ hc₁ hcΓ
  let A := K / m
  have hA : 0 < A := div_pos hK hm
  let r' := min r (min 1 (g / (2 * A)))
  refine ⟨r', A, lt_min hr (lt_min one_pos (by positivity)), hA, ?_⟩
  intro D hlin hShell J u e he her hu k hk
  have h₁ : e ≤ 1 := her.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h' : e ≤ g / (2 * A) := her.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hbudget : A * e^2 ≤ g / 2 := by
    have hsq : e^2 ≤ e := by nlinarith [mul_nonneg he (sub_nonneg.mpr h₁)]
    have hAe := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp h'
    linarith [mul_le_mul_of_nonneg_left hsq hA.le]
  let R := criticalCausalNormalization (criticalCanonicalNormalizationJet D u)
  refine ⟨?_, hbudget⟩
  change |R.z k| ≤ A * e^2
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      rw [R.z_zero, abs_zero]
      positivity
    | succ j =>
      have hj : j ≤ J := by omega
      have hprefix (l : ℕ) (hl : l ≤ j) : |R.z l| ≤ 1 / 96 :=
        (ih l (by omega) (by omega)).trans
          (hbudget.trans ((half_le_self hg.le).trans hg'))
      have hS (l : ℕ) (hl : l ≤ j) : Nonempty (JetKernelTreeShellControl
          (criticalCanonicalReferencePairing D R.z l)
          κ (infraredScale D.shell l) c₁ cΓ) := by
        rw [criticalCanonicalReferencePairing_eq_complex D R.z R.z_zero]
        have hEq : criticalComplexShells D (fun k => (R.z k : ℂ)) true l =
            criticalComplexShells D (fun _ => (R.z l : ℂ)) true l := by
          funext w q
          rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
        rw [hEq]
        exact hShell _ (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hprefix l hl) l
      have hpre (a : ℕ → ℝ) (l : ℕ) (hl : l ≤ j) :
          criticalExtendPrefix (fun k : Fin (j + 1) => a k.val) l = a l := by
        simp only [criticalExtendPrefix, dite_eq_left (Nat.lt_succ_of_le hl)]
      have hstep : R.z (j + 1) = criticalReferenceScalarReadout D j
          (criticalCanonicalReferenceUnrescaled D u R.z j) := by
        rw [(R.step j).1]
        exact congrArg (criticalReferenceScalarReadout D j)
          (criticalCanonicalReferenceUnrescaled_congr_prefix D j (hpre u) (hpre R.z))
      rw [hstep]
      refine (hRead D u R.z j e he (her.trans (min_le_left _ _))
        (fun l hl => hu l (hl.trans hj)) hprefix hS).trans ?_
      calc
        _ ≤ K * e^2 / m := div_le_div_of_nonneg_left (by positivity) hm hlin
        _ = A * e^2 := by dsimp [A]; ring

/-- The ratio-variation radius and constants can be chosen before the
member and depth when the family has a common Gevrey profile, scale ceiling
and bounds on its linear chart and inverse. The generated Taylor ratio
then stays in the inner half of the same comparison guard. -/
theorem printedTaylorRatioVariation_of_chartFamily
    {I : Type*} (D : I → AdaptedInfraredCutoffData) (χ : ℝ × ℝ → ℝ)
    (hχ : IsGevreyTwo χ) (hprofile : ∀ i, (D i).shell.chi = χ)
    {M L S : ℝ} (hM : 0 < M) (hL : 0 < L) (hS : 0 < S)
    (hmap : ∀ i, ‖(D i).A.toContinuousLinearMap‖ ≤ M)
    (hinv : ∀ i, ‖(D i).A.symm.toContinuousLinearMap‖ ≤ L)
    (hscale : ∀ i, (D i).shell.dStar.val ≤ S) :
    ∃ r g K A : ℝ, 0 < r ∧ 0 < g ∧ g ≤ 1 / 192 ∧ 0 < K ∧ 0 < A ∧
      (∀ (i : I) (J : ℕ) (u : ℕ → ℝ) (e : ℝ), 0 ≤ e → e ≤ r →
        (∀ k ≤ J, |u k| ≤ e) → ∀ k ≤ J + 1,
        |(criticalCausalNormalization (criticalCanonicalNormalizationJet (D i) u)).z k| ≤ A * e^2 ∧
        A * e^2 ≤ g / 2) ∧
      ∀ (i : I) (e : ℝ), 0 < e → e ≤ r →
        ∀ j (q z z' : Fin (j + 1) → ℝ), (∀ k, |q k| ≤ e) →
          (∀ k, |z k| < g) → (∀ k, |z' k| < g) → z 0 = 0 → z' 0 = 0 →
          let u := criticalExtendPrefix q
          let ρ := criticalExtendPrefix z
          let ρ' := criticalExtendPrefix z'
          let T w := criticalReferenceScalarReadout (D i) j
            (criticalCanonicalReferenceUnrescaled (D i) u w j)
          let Q w := canonicalReferenceRawQuartic (D i) u w j
          let X := K * e^2 * ∑ k : Fin (j + 1), Packet3.memory (3 / 4) j k.val * |z' k - z k|
          |T ρ' - T ρ| ≤ X ∧ ‖Q ρ' - Q ρ‖ ≤ X := by
  obtain ⟨κ, c₁, cΓ, hκ, hc₁, hcΓ, hShell⟩ :=
    coefficientRgComplexReferencePairing_uniform_of_chart D χ hχ hprofile M L S hM hL hS
      hmap hinv hscale
  letI sampler : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨κ₀, hκ₀, hChoose⟩ := jetFlow_choose_calculus_constants
  obtain ⟨C, hCκ, hC₁, hCΓ, hC⟩ :=
    hChoose ⟨min κ₀ κ, lt_min hκ₀ hκ⟩ (min_le_left _ _) c₁ cΓ hc₁ hcΓ
  have hLinear (i : I) : L⁻¹ ≤ ‖linearDispersion (D i).shell 0 (jetMomentumBasis 0)‖ := by
    let q := jetMomentumBasis 0
    have hq : ‖q‖ = 1 := by simp [q, jetMomentumBasis, Prod.norm_def]
    have h := (D i).A.symm.toContinuousLinearMap.le_opNorm ((D i).A q)
    change ‖(D i).A.symm ((D i).A q)‖ ≤ ‖(D i).A.symm.toContinuousLinearMap‖ * ‖(D i).A q‖ at h
    rw [(D i).A.symm_apply_apply, hq] at h
    rw [adaptedLinearDispersion_norm, ← one_div, div_le_iff₀ hL, mul_comm _ L]
    exact h.trans (mul_le_mul (hinv i) (momentumProductNorm_le _) (norm_nonneg _) hL.le)
  have hShell' (i : I) (z : ℂ) (hz : ‖z‖ ≤ 1 / 96) (j : ℕ) :
      Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing (D i) (criticalComplexShells (D i) (fun _ => z) true j))
        C.κ (infraredScale (D i).shell j) C.c₁ C.cΓ) := by
    obtain ⟨P⟩ := hShell i z hz j
    rw [hC₁, hCΓ]
    exact coefficientRgReferenceTreeControl_of_smallerWeight P C.κ_pos.le
      (hCκ.trans_le (min_le_right κ₀ κ))
  obtain ⟨r, K, hr, hK, hVariation⟩ := printedTaylorRatioVariation_of_shellControl C hC (inv_pos.mpr hL)
  obtain ⟨s, A, hs, hA, hGuard⟩ := canonicalTaylorRatio_guard_of_shellControl
    hκ hc₁ hcΓ (inv_pos.mpr hL) C.epsilon_pos (hC.radius_le.trans (by norm_num))
  refine ⟨min r s, C.ε₀, K, A, lt_min hr hs, C.epsilon_pos, hC.radius_le, hK, hA, ?_, ?_⟩
  · intro i J u e he her hu k hk
    exact hGuard (D i) (hLinear i) (hShell i) J u e he (her.trans (min_le_right _ _)) hu k hk
  intro i e he her j q z z' hq hz hz' hzero hzero' u ρ ρ' T Q X
  let qc (k : Fin (j + 1)) := (q k : ℂ)
  let zc (k : Fin (j + 1)) := (z k : ℂ)
  let zc' (k : Fin (j + 1)) := (z' k : ℂ)
  have hqC : ‖qc‖ < 4 * e := (pi_norm_lt_iff (by positivity)).mpr fun k => by
    simpa only [qc, Complex.norm_real, Real.norm_eq_abs] using (hq k).trans_lt (by linarith)
  have hzC : ‖zc‖ < C.ε₀ := (pi_norm_lt_iff C.epsilon_pos).mpr fun k => by
    simpa only [zc, Complex.norm_real, Real.norm_eq_abs] using hz k
  have hzC' : ‖zc'‖ < C.ε₀ := (pi_norm_lt_iff C.epsilon_pos).mpr fun k => by
    simpa only [zc', Complex.norm_real, Real.norm_eq_abs] using hz' k
  have ⟨hT, hq'⟩ := hVariation (D i) e he (her.trans (min_le_left _ _)) (hLinear i)
    (hShell' i) j qc zc zc' hqC hzC hzC'
  obtain ⟨ht, hraw⟩ := printedTaylorReadouts_eq_complex_prefix (D i) j q z hzero
  obtain ⟨ht', hraw'⟩ := printedTaylorReadouts_eq_complex_prefix (D i) j q z' hzero'
  have hnorm (k : Fin (j + 1)) : ‖zc' k - zc k‖ = |z' k - z k| := by
    change ‖(z' k : ℂ) - (z k : ℂ)‖ = |z' k - z k|
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simp only [hnorm] at hT hq'
  refine ⟨?_, ?_⟩
  · unfold T
    rw [ht, ht']
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans hT
  · unfold Q
    rw [hraw, hraw']
    exact hq'

end TiltedIsing.Impl.Reference.GMT17Printed
