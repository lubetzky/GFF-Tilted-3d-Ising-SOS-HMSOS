-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCausalReferencePrescribedRatioBounds
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelRoots
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! # Variation of the Taylor readouts at fixed prescribed quartics -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open TiltedIsing.Impl.RG Metric Set
open scoped BigOperators

private theorem ratioDifference_le_sum_of_fderiv {I : Type*} [Fintype I] [DecidableEq I]
    (f : ((I → ℂ) × (I → ℂ)) → ℂ) (q z z' : I → ℂ) {r : ℝ}
    (hz : z ∈ ball 0 r) (hz' : z' ∈ ball 0 r) (B : I → ℝ)
    (hF : ∀ w ∈ ball (0 : I → ℂ) r, DifferentiableAt ℂ f (q, w))
    (hMark : ∀ w ∈ ball (0 : I → ℂ) r, ∀ k,
      ‖fderiv ℂ f (q, w) (0, Pi.single k 1)‖ ≤ B k) :
    ‖f (q, z') - f (q, z)‖ ≤ ∑ k, B k * ‖z' k - z k‖ := by
  let v := z' - z
  let U (t : ℂ) : (I → ℂ) × (I → ℂ) := (q, z + t • v)
  let S := segment ℝ (0 : ℂ) 1
  have hIn (t : ℂ) (ht : t ∈ S) : (U t).2 ∈ ball 0 r := by
    obtain ⟨a, b, ha, hb, hab, ht⟩ := ht
    have ht' : b • (1 : ℂ) = t := by
      simpa only [smul_zero, zero_add] using ht
    have he : (U t).2 = a • z + b • z' := by
      have ha' : a = 1 - b := by linarith
      change z + t • (z' - z) = _
      rw [← ht', smul_assoc, one_smul, ha', sub_smul, one_smul, smul_sub]
      abel
    rw [he]
    exact convex_ball (0 : I → ℂ) r hz hz' ha hb hab
  have hDeriv (t : ℂ) (ht : t ∈ S) :
      HasDerivAt (fun u => f (U u)) (fderiv ℂ f (U t) (0, v)) t := by
    have h := ((hasDerivAt_id t).smul_const v).const_add z
    have hPath : HasDerivAt U (0, v) t :=
      (hasDerivAt_const t q).prodMk (by simpa only [id_eq, one_smul] using h)
    exact (hF (U t).2 (hIn t ht)).hasFDerivAt.comp_hasDerivAt t hPath
  have hv : (0, v) = ∑ k : I, v k • ((0 : I → ℂ), Pi.single k (1 : ℂ)) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simp only [Prod.snd_sum, Prod.smul_snd]
      exact pi_eq_sum_univ' v
  have hNorm (t : ℂ) (ht : t ∈ S) : ‖fderiv ℂ f (U t) (0, v)‖ ≤ ∑ k, B k * ‖v k‖ := by
    rw [hv, map_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hMark (U t).2 (hIn t ht) k) (norm_nonneg _)
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hDeriv t ht).hasDerivWithinAt) hNorm
    (convex_segment (0 : ℂ) 1) (left_mem_segment ℝ (0 : ℂ) 1) (right_mem_segment ℝ (0 : ℂ) 1)
  have hU₀ : U 0 = (q, z) := by simp [U]
  have hU₁ : U 1 = (q, z') := by
    change (q, z + 1 • (z' - z)) = _
    rw [one_smul]
    exact congrArg (fun w => (q, w)) (by abel)
  simpa only [hU₀, hU₁, sub_zero, norm_one, mul_one, v, Pi.sub_apply] using h

private theorem ratioDecay_le (j k : ℕ) : jetFlowDecay ^ (j - k) ≤ Packet3.memory (3 / 4) j k := by
  unfold jetFlowDecay Packet3.memory
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  nlinarith only [Nat.cast_nonneg (α := ℝ) (j - k)]

/-- Undo the outgoing divisor on the whole quartic to pass from variation
of the prescribed beta to variation of the raw readout. -/
private theorem rawQuartic_sub_le_of_betaAndScalar
    (Q Q' S S' B B' u : ℂ) {X A : ℝ} (hA : 0 ≤ A)
    (hS : ‖S‖ ≤ 1 / 2) (hS' : ‖S'‖ ≤ 1 / 2)
    (hsize : ‖B + u‖ ≤ A) (hSd : ‖S' - S‖ ≤ X) (hBd : ‖B' - B‖ ≤ X)
    (hQ : Q = (B + u) * (1 + S) ^ 2) (hQ' : Q' = (B' + u) * (1 + S') ^ 2) :
    ‖Q' - Q‖ ≤ (9 / 4 + 3 * A) * X := by
  have h₁ : ‖1 + S‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have h₁' : ‖1 + S'‖ ≤ 3 / 2 := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
  have hsquare : ‖(1 + S') ^ 2‖ ≤ 9 / 4 := by
    rw [norm_pow]
    nlinarith [norm_nonneg (1 + S'), mul_nonneg
      (show 0 ≤ 3 / 2 - ‖1 + S'‖ by linarith) (norm_nonneg (1 + S'))]
  have hsum : ‖(1 + S') + (1 + S)‖ ≤ 3 :=
    (norm_add_le _ _).trans (by linarith)
  have hd : ‖(1 + S') ^ 2 - (1 + S) ^ 2‖ ≤ X * 3 := by
    rw [show (1 + S') ^ 2 - (1 + S) ^ 2 = (S' - S) * ((1 + S') + (1 + S)) by ring,
      norm_mul]
    exact mul_le_mul hSd hsum (norm_nonneg _) ((norm_nonneg _).trans hSd)
  rw [hQ, hQ', show (B' + u) * (1 + S') ^ 2 - (B + u) * (1 + S) ^ 2 =
    (B' - B) * (1 + S') ^ 2 + (B + u) * ((1 + S') ^ 2 - (1 + S) ^ 2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc
    _ ≤ X * (9 / 4) + A * (X * 3) :=
      add_le_add (mul_le_mul hBd hsquare (norm_nonneg _) ((norm_nonneg _).trans hBd))
        (mul_le_mul hsize hd (norm_nonneg _) hA)
    _ = _ := by ring

/-- At fixed quartics, the Taylor scalar and raw quartic respond to guarded
ratio changes with two powers of the activity and the ratio's own birth
weight. A common shell and kinetic reserve gives constants for all charts
and depths in the family. -/
theorem printedTaylorRatioVariation_of_shellControl
    (C : JetFlowConstants) (bounds : @JetFlowCalculusBounds coefficientRgReferenceSampler C)
    {m : ℝ} (hm : 0 < m) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧
      ∀ (D : AdaptedInfraredCutoffData) (e : ℝ), 0 < e → e ≤ r →
        m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
        (∀ u : ℂ, ‖u‖ ≤ 1 / 96 → ∀ k, Nonempty (JetKernelTreeShellControl
          (sourceRGShellPairing D (criticalComplexShells D (fun _ => u) true k))
          C.κ (infraredScale D.shell k) C.c₁ C.cΓ)) →
        ∀ j (q z z' : Fin (j + 1) → ℂ), ‖q‖ < 4 * e → ‖z‖ < C.ε₀ → ‖z'‖ < C.ε₀ →
          let S w := criticalComplexPrefixScalar D j (q, w)
          let Q w := criticalComplexPrescribedQuartic D (criticalExtendComplexPrefix q)
            (criticalExtendComplexPrefix w) j
          let X := K * e^2 * ∑ k : Fin (j + 1), Packet3.memory (3 / 4) j k.val * ‖z' k - z k‖
          ‖S z' - S z‖ ≤ X ∧ ‖Q z' - Q z‖ ≤ X := by
  obtain ⟨rM, M, hrM, hM, hMarks⟩ :=
    coefficientRgPrescribedReferenceRatioMarks_le_of_shellControl C bounds hm
  obtain ⟨rA, hrA, hAnalytic⟩ :=
    coefficientRgPrescribedReferencePrefixes_analytic_of_shellControl C bounds hm
      (b := 1 / 96) (by norm_num) le_rfl
  obtain ⟨rB, B, hrB, hB, hBeta⟩ := coefficientRgPrescribedReferenceBeta_le_of_shellControl C bounds hm
  let A := B + 1
  let F := 9 / 4 + 3 * A
  have hF : 1 ≤ F := by dsimp [F, A]; linarith
  refine ⟨min rM (min (rA / 4) (min (rB / 4) (1 / 4))), F * M,
    lt_min hrM (lt_min (by positivity) (lt_min (by positivity) (by norm_num))),
    mul_pos (zero_lt_one.trans_le hF) hM, ?_⟩
  intro D e he her hlin hShell j q z z' hq hz hz' S Q X
  have heA : 4 * e ≤ rA := by linarith [her.trans ((min_le_right _ _).trans (min_le_left _ _))]
  have heB : 4 * e ≤ rB := by
    linarith [her.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))]
  have he₁ : 4 * e ≤ 1 := by
    linarith [her.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))]
  have hr : C.ε₀ ≤ 1 / 96 :=
    (@JetFlowCalculusBounds.radius_le coefficientRgReferenceSampler C bounds).trans (by norm_num)
  let H := ∑ k : Fin (j + 1), Packet3.memory (3 / 4) j k.val * ‖z' k - z k‖
  have hH : 0 ≤ H := Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _) (norm_nonneg _)
  let Y := M * e ^ 2 * H
  let beta w := coefficientRgPrescribedReferencePrefixBeta D j (q, w)
  obtain ⟨hSa, hBa⟩ := hAnalytic D (4 * e) (by positivity) heA hlin hShell j
  have hD (w) (hw : w ∈ ball (0 : Fin (j + 1) → ℂ) C.ε₀) :
      (q, w) ∈ ball (0 : Fin (j + 1) → ℂ) (4 * e) ×ˢ ball 0 (1 / 96) :=
    ⟨mem_ball_zero_iff.mpr hq, mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hw).trans_le hr)⟩
  have hmark (w) (hw : w ∈ ball (0 : Fin (j + 1) → ℂ) C.ε₀) (k : Fin (j + 1)) :=
    hMarks D e he (her.trans (min_le_left _ _)) hlin hShell j (q, w)
      ⟨mem_ball_zero_iff.mpr hq, hw⟩ k
  have hs : ‖S z' - S z‖ ≤ Y := by
    unfold Y H
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using ratioDifference_le_sum_of_fderiv
      (criticalComplexPrefixScalar D j) q z z' (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz')
      (fun k => M * e ^ 2 * Packet3.memory (3 / 4) j k.val)
      (fun w hw => (hSa _ (hD w hw)).differentiableAt)
      (fun w hw k => (hmark w hw k).1.trans (mul_le_mul_of_nonneg_left (ratioDecay_le _ _) (by positivity)))
  have hb : ‖beta z' - beta z‖ ≤ Y := by
    unfold Y H
    rw [Finset.mul_sum]
    simpa only [mul_assoc] using ratioDifference_le_sum_of_fderiv
      (coefficientRgPrescribedReferencePrefixBeta D j) q z z'
      (mem_ball_zero_iff.mpr hz) (mem_ball_zero_iff.mpr hz')
      (fun k => M * e ^ 2 * Packet3.memory (3 / 4) j k.val)
      (fun w hw => (hBa _ (hD w hw)).differentiableAt)
      (fun w hw k => (hmark w hw k).2.trans (mul_le_mul_of_nonneg_left (ratioDecay_le _ _) (by positivity)))
  let l := criticalExtendComplexPrefix q
  have hl (k : ℕ) (hk : k ≤ j) : ‖l k‖ ≤ 4 * e := by
    simp only [l, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
    exact (norm_le_pi_norm q _).trans hq.le
  have hValue (w) (hw : ‖w‖ < C.ε₀) : ‖S w‖ ≤ 1 / 2 ∧ ‖beta w‖ ≤ B * (4 * e) ^ 2 := by
    let Z := criticalExtendComplexPrefix w
    have hZ (k : ℕ) (hk : k ≤ j) : ‖Z k‖ ≤ 1 / 96 := by
      simp only [Z, criticalExtendComplexPrefix, dite_eq_left (Nat.lt_succ_of_le hk)]
      exact (norm_le_pi_norm w _).trans (hw.le.trans hr)
    have hShell' (k : ℕ) (hk : k ≤ j) : Nonempty (JetKernelTreeShellControl
        (sourceRGShellPairing D (criticalComplexShells D Z true k))
        C.κ (infraredScale D.shell k) C.c₁ C.cΓ) := by
      have heq : criticalComplexShells D Z true k = criticalComplexShells D (fun _ => Z k) true k := by
        funext i x
        rw [criticalComplexShells_reference_eq, criticalComplexShells_reference_eq]
      rw [heq]
      exact hShell _ (hZ k hk) k
    have h := hBeta D l Z j (4 * e) (by positivity) heB hlin hl hZ hShell'
    exact ⟨h.1.2, h.2⟩
  obtain ⟨hsz, hbz⟩ := hValue z hz
  obtain ⟨hsz', _⟩ := hValue z' hz'
  have hSize : ‖beta z + l j‖ ≤ A :=
    (norm_add_le _ _).trans (by
      dsimp only [A]
      have he₂ : (4 * e) ^ 2 ≤ 1 := by nlinarith
      linarith [mul_le_mul_of_nonneg_left he₂ hB.le, hl j le_rfl])
  have hRaw (w) (hw : ‖S w‖ ≤ 1 / 2) : Q w = (beta w + l j) * (1 + S w) ^ 2 := by
    have hne : 1 + S w ≠ 0 := by
      intro h
      have heq : S w = -1 := eq_neg_of_add_eq_zero_right h
      norm_num [heq] at hw
    change Q w = (Q w / (1 + S w) ^ 2 - l j + l j) * (1 + S w) ^ 2
    rw [sub_add_cancel, div_mul_cancel₀ _ (pow_ne_zero _ hne)]
  have heq : F * Y = X := by dsimp only [X, Y, H]; ring
  refine ⟨hs.trans ?_, ?_⟩
  · rw [← heq]
    exact le_mul_of_one_le_left (by dsimp [Y]; positivity) hF
  · rw [← heq]
    exact rawQuartic_sub_le_of_betaAndScalar _ _ _ _ _ _ _ (by dsimp [A]; positivity)
      hsz hsz' hSize hs hb (hRaw z hsz) (hRaw z' hsz')

end TiltedIsing.Impl.Reference.GMT17Printed
