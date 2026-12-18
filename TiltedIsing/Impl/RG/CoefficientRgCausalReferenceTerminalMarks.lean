-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceAnalytic
public import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceReadoutBound
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic

/-! # Marks at the terminal reference readout

The quadratic bounds control derivatives in each coordinate before
short memory is applied (the proof of Lemma 5.22 [`lem:reference-history-derivatives`]).
-/

public section

open Metric Set

namespace TiltedIsing.Impl.RG

private theorem reference_normalize_quartic_le {Q l z : ℂ} {e A B : ℝ}
    (he₁ : e ≤ 1) (hQ : ‖Q - l‖ ≤ A * e ^ 2) (hl : ‖l‖ ≤ e)
    (hz : ‖z‖ ≤ B * e ^ 2) (hz₁ : ‖z‖ ≤ 1 / 2) :
    ‖Q / (1 + z) ^ 2 - l‖ ≤ 4 * (A + 3 * B) * e ^ 2 := by
  have hden : 1 / 2 ≤ ‖(1 : ℂ) + z‖ := by
    have h := norm_sub_le ((1 : ℂ) + z) z
    rw [add_sub_cancel_right, norm_one] at h
    linarith
  have hne : 1 + z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hden)
  have hrewrite : Q / (1 + z) ^ 2 - l = ((Q - l) - l * (2 * z + z ^ 2)) / (1 + z) ^ 2 := by
    field_simp
    ring
  have hquad : ‖2 * z + z ^ 2‖ ≤ 3 * ‖z‖ := by
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_two, norm_pow, pow_two]
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz₁)]
  have hnum : ‖Q - l - l * (2 * z + z ^ 2)‖ ≤ (A + 3 * B) * e ^ 2 := by
    calc
      _ ≤ ‖Q - l‖ + ‖l‖ * ‖2 * z + z ^ 2‖ := by
        rw [← norm_mul]
        exact norm_sub_le _ _
      _ ≤ A * e ^ 2 + 1 * (3 * (B * e ^ 2)) :=
        add_le_add hQ (mul_le_mul (hl.trans he₁)
          (hquad.trans (mul_le_mul_of_nonneg_left hz (by norm_num))) (norm_nonneg _) zero_le_one)
      _ = _ := by ring
  rw [hrewrite, norm_div, norm_pow]
  calc
    _ ≤ ‖Q - l - l * (2 * z + z ^ 2)‖ / (1 / 2 : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num)
        (pow_le_pow_left₀ (by norm_num) hden 2)
    _ ≤ _ := by norm_num at ⊢; linarith

/-- A common lower bound on the linear jet yields a common scalar and
normalized beta bound on prescribed histories. The scalar radius is
independent of the quartic activity and of the terminal shell. -/
theorem coefficientRgPrescribedReferenceBeta_le_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ B : ℝ, 0 < e₀ ∧ 0 < B ∧ ∀ (D : AdaptedInfraredCutoffData)
      (l z : ℕ → ℂ) (j : ℕ) (e : ℝ), 0 ≤ e → e ≤ e₀ →
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ h ≤ j, ‖l h‖ ≤ e) → (∀ h ≤ j, ‖z h‖ ≤ 1 / 96) →
      (∀ h, h ≤ j → Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D z true h))
        C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
      (‖criticalComplexPrescribedScalar D l z j‖ ≤ B * e ^ 2 ∧
        ‖criticalComplexPrescribedScalar D l z j‖ ≤ 1 / 2) ∧
      ‖criticalComplexPrescribedReferenceBeta D l z j‖ ≤ B * e ^ 2 := by
  let _ : JetSamplingKernel := coefficientRgReferenceSampler
  obtain ⟨K, hK, hread⟩ := coefficientRgPrescribedReferenceReadouts_le_of_shellControl C bounds
  let A := K / m
  have hA : 0 < A := div_pos hK hm
  let r := min C.ε₀ (1 / (2 * A))
  have hr : 0 < r := lt_min C.epsilon_pos (by positivity)
  let B := max A (4 * (K + 3 * A))
  refine ⟨r, B, hr, hA.trans_le (le_max_left _ _), ?_⟩
  intro D l z j e he her hlin hl hz S
  have heε := her.trans (min_le_left _ _)
  have he₁ : e ≤ 1 := heε.trans (bounds.radius_le.trans (by norm_num))
  obtain ⟨hs, hq⟩ := hread D l z j e he heε hl hz S
  have hsA : ‖criticalComplexPrescribedScalar D l z j‖ ≤ A * e ^ 2 :=
    hs.trans ((div_le_div_of_nonneg_left (by positivity) hm hlin).trans_eq (by dsimp [A]; ring))
  have hs₁ : ‖criticalComplexPrescribedScalar D l z j‖ ≤ 1 / 2 := by
    apply hsA.trans
    have h := (le_div_iff₀ (by positivity : 0 < 2 * A)).mp (her.trans (min_le_right _ _))
    nlinarith [mul_nonneg (mul_nonneg hA.le he) (sub_nonneg.mpr he₁)]
  refine ⟨⟨hsA.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)), hs₁⟩, ?_⟩
  exact (reference_normalize_quartic_le he₁ hq (hl j le_rfl) hsA hs₁).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

private theorem reference_affine_mark_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} {U : Set E}
    (hf : AnalyticOnNhd ℂ f U) (v d : E) {r M : ℝ} (hr : 0 < r)
    (hdom : ∀ t : ℂ, ‖t‖ ≤ r → v + t • d ∈ U)
    (hbound : ∀ t : ℂ, ‖t‖ = r → ‖f (v + t • d)‖ ≤ M) :
    ‖fderiv ℂ f v d‖ ≤ M / r := by
  let line (t : ℂ) := v + t • d
  have hline (t : ℂ) : HasDerivAt line d t := by
    simpa only [line, one_smul] using ((hasDerivAt_id' t).smul_const d).const_add v
  have hdiff : DiffContOnCl ℂ (f ∘ line) (ball 0 r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    intro t ht
    exact ((hf (line t) (hdom t (mem_closedBall_zero_iff.mp ht))).differentiableAt.comp
      t (hline t).differentiableAt).differentiableWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr hdiff (fun t ht =>
    hbound t (by simpa only [mem_sphere, dist_zero_right] using ht))
  have hbase : HasFDerivAt f (fderiv ℂ f v) (line 0) := by
    have h0 := hdom 0 (by simpa only [norm_zero] using hr.le)
    simp only [line, zero_smul, add_zero] at h0 ⊢
    exact (hf v h0).differentiableAt.hasFDerivAt
  rw [(hbase.comp_hasDerivAt 0 (hline 0)).deriv] at h
  exact h

/-- Cauchy's estimate for the signed reference readouts before the
short-memory step. It gives the required activity powers for the
terminal and adjacent coordinates in both prescribed mark bounds.
For earlier coordinates a separate propagation estimate supplies the
geometric factor. The analytic premise concerns the same prescribed
readouts on the open polydisc of the proof of Lemma 5.22 [`lem:reference-history-derivatives`]. -/
theorem coefficientRgPrescribedReferenceMarks_le_of_analytic_and_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ e₀ B : ℝ, 0 < e₀ ∧ 0 < B ∧ ∀ (D : AdaptedInfraredCutoffData) (j : ℕ) (e : ℝ),
      0 < e → 2 * e ≤ e₀ →
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ (u : ℂ), ‖u‖ ≤ 1 / 96 → ∀ h ≤ j, Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true h))
        C.κ (infraredScale D.shell h) C.c₁ C.cΓ)) →
      ∀ f : ((Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) → ℂ,
        (f = criticalComplexPrefixScalar D j ∨ f = coefficientRgPrescribedReferencePrefixBeta D j) →
        AnalyticOnNhd ℂ f (ball 0 (3 * e) ×ˢ ball 0 (1 / 96)) →
        ∀ (v : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)),
          ‖v.1‖ ≤ e → ‖v.2‖ ≤ 1 / 192 → ∀ k : Fin (j + 1),
            ‖fderiv ℂ f v (Pi.single k 1, 0)‖ ≤ B * e ∧
            ‖fderiv ℂ f v (0, Pi.single k 1)‖ ≤ B * e ^ 2 := by
  classical
  obtain ⟨r, B, hr, hB, hread⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  refine ⟨r, 1536 * B, hr, by positivity, ?_⟩
  intro D j e he her hlin S f hf ha v hl hz k
  have hbound (w : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ)) {a : ℝ}
      (ha₀ : 0 ≤ a) (har : a ≤ r) (hwL : ‖w.1‖ ≤ a) (hwZ : ‖w.2‖ ≤ 1 / 96) :
      ‖f w‖ ≤ B * a ^ 2 := by
    let l := criticalExtendComplexPrefix w.1
    let z := criticalExtendComplexPrefix w.2
    have hL (h : ℕ) (hh : h ≤ j) : ‖l h‖ ≤ a := by
      simpa only [l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hh)] using
        (norm_le_pi_norm w.1 (⟨h, Nat.lt_succ_of_le hh⟩ : Fin (j + 1))).trans hwL
    have hZ (h : ℕ) (hh : h ≤ j) : ‖z h‖ ≤ 1 / 96 := by
      simpa only [z, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hh)] using
        (norm_le_pi_norm w.2 (⟨h, Nat.lt_succ_of_le hh⟩ : Fin (j + 1))).trans hwZ
    have hshell (h : ℕ) (hh : h ≤ j) :
        Nonempty (JetKernelTreeShellControl (sourceRGShellPairing D (criticalComplexShells D z true h))
          C.κ (infraredScale D.shell h) C.c₁ C.cΓ) := by
      have hEq : criticalComplexShells D z true h = criticalComplexShells D (fun _ => z h) true h := by
        funext w q
        rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
      rw [hEq]
      exact S _ (hZ h hh) h hh
    obtain ⟨⟨hscalar, _⟩, hbeta⟩ := hread D l z j a ha₀ har hlin hL hZ hshell
    rcases hf with rfl | rfl
    · exact hscalar
    · exact hbeta
  have hsingle : ‖(Pi.single k (1 : ℂ) : Fin (j + 1) → ℂ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    by_cases h : i = k
    · subst i
      simp
    · simp [Pi.single_eq_of_ne h]
  have hspace (t : ℂ) (w : Fin (j + 1) → ℂ) (hw : ‖w‖ ≤ 1) :
      ‖t • w‖ ≤ ‖t‖ := by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg t) hw
  constructor
  · let d : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ) := (Pi.single k 1, 0)
    have hpath (t : ℂ) (ht : ‖t‖ ≤ e) : ‖(v + t • d).1‖ ≤ 2 * e := by
      exact (norm_add_le v.1 (t • d.1)).trans (by linarith [hspace t _ hsingle])
    have hfixed (t : ℂ) : (v + t • d).2 = v.2 := by simp [d]
    have hh := reference_affine_mark_le ha v d he
      (fun t ht => ⟨mem_ball_zero_iff.mpr ((hpath t ht).trans_lt (by linarith)),
        mem_ball_zero_iff.mpr (by rw [hfixed]; exact hz.trans_lt (by norm_num))⟩)
      (fun t ht => hbound (v + t • d) (by positivity) her (hpath t ht.le)
        (by rw [hfixed]; exact hz.trans (by norm_num)))
    exact hh.trans (by rw [show B * (2 * e) ^ 2 / e = 4 * B * e by field_simp; ring]; gcongr; norm_num)
  · let d : (Fin (j + 1) → ℂ) × (Fin (j + 1) → ℂ) := (0, Pi.single k 1)
    have hpath (t : ℂ) (ht : ‖t‖ ≤ 1 / 384) : ‖(v + t • d).2‖ ≤ 1 / 128 := by
      exact (norm_add_le v.2 (t • d.2)).trans (by linarith [hspace t _ hsingle])
    have hfixed (t : ℂ) : (v + t • d).1 = v.1 := by simp [d]
    have hh := reference_affine_mark_le ha v d (show (0 : ℝ) < 1 / 384 by norm_num)
      (fun t ht => ⟨mem_ball_zero_iff.mpr (by rw [hfixed]; exact hl.trans_lt (by linarith)),
        mem_ball_zero_iff.mpr ((hpath t ht).trans_lt (by norm_num))⟩)
      (fun t ht => hbound (v + t • d) he.le (by linarith) (by rw [hfixed]; exact hl)
        ((hpath t ht.le).trans (by norm_num)))
    exact hh.trans (by nlinarith [mul_nonneg hB.le (sq_nonneg e)])

end TiltedIsing.Impl.RG
