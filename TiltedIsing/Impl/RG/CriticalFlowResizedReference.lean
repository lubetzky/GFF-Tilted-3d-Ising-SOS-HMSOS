-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.External.GMT17Proposition10
public import TiltedIsing.Impl.Reference.GMT17PrintedFlatLimitResizeMarks
public import TiltedIsing.Impl.RG.CriticalFlowReferenceDilationReadout
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarksAtRate
import TiltedIsing.Impl.RG.CriticalFlowFlatDecay
import TiltedIsing.Impl.RG.CriticalFlowResizedFlatLimit
import TiltedIsing.Impl.RG.CoefficientRgCausalReferenceScalarRadius
import all TiltedIsing.Impl.Reference.GMT17PrintedFlatLimitResizeMarks
import all TiltedIsing.Impl.RG.CriticalFlowReferenceDilationReadout
import Mathlib.Tactic

/-! # Quantitative flat reference cancellation on every eligible resize -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Metric Set Weak51
open TiltedIsing.Impl.Reference.GMT17Printed
open scoped Topology

/-- Uniform complex reference shell bounds, including Gevrey regularity
and momentum support, on all eligible native resizes. -/
theorem packetFour_referenceShellBounds_on_resizes (support : ℝ) (hsupport : 0 < support) :
    ∃ (S m : ℝ) (C : JetFlowConstants), 0 < S ∧ 0 < m ∧
      @JetFlowCalculusBounds coefficientRgReferenceSampler C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
            let D := criticalResizeCutoff base cut hcut
            m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ ∧
            ∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
              SourceRGShellBounds D j C.κ C.c₁ C.cΓ (criticalComplexShells D z true j) := by
  obtain ⟨S, m, C, hS, hm, hC, hMember⟩ := printedFixedRatioTaylorShellBudget_on_resizes support hsupport
  refine ⟨S, m, C, hS, hm, hC, ?_⟩
  intro W s b P hs i y base cut hcut D
  obtain ⟨hLinear, hTree⟩ := hMember W s b P hs i y cut hcut
  exact ⟨hLinear, referenceShellBounds_of_guardedTreeControl D C hTree⟩

private theorem packetFour_referencePrefixBeta_halfCutoff_of_shellBounds
    (K : JetFlowConstants) (hK : @JetFlowCalculusBounds coefficientRgReferenceSampler K)
    {m : ℝ} (hm : 0 < m) :
    ∃ r > 0, ∀ (D : AdaptedInfraredCutoffData),
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
        SourceRGShellBounds D j K.κ K.c₁ K.cΓ (criticalComplexShells D z true j)) →
      ∀ (J : ℕ) (q : Fin (J + 1) → ℂ), ‖q‖ ≤ r →
        coefficientRgComplexReferencePrefixBeta (criticalHalfCutoff D) J q =
          coefficientRgComplexReferencePrefixBeta D J q := by
  obtain ⟨r₀, hr₀, hScaling⟩ :=
    physicalPacketFour_referenceUnrescaled_dyadic_of_shellBounds K.κ_pos K.c₁_pos K.cΓ_pos
  obtain ⟨r₁, _, hr₁, _, hScalar⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    K hK hm (by norm_num : (0 : ℝ) < 1 / 96) le_rfl
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨r, hr, ?_⟩
  intro D hLinear hShell J q hq
  let l := criticalExtendComplexPrefix q
  have hl (k : ℕ) : ‖l k‖ ≤ r := by
    by_cases hk : k < J + 1
    · simpa only [l, criticalExtendComplexPrefix, dite_eq_left hk] using
        (norm_le_pi_norm q ⟨k, hk⟩).trans hq
    · simp only [l, criticalExtendComplexPrefix, dite_eq_right hk, norm_zero, hr.le]
  let z := criticalComplexScalarHistory D l
  have hz (k : ℕ) : ‖z k‖ ≤ 1 / 96 :=
    (hScalar D l r hr.le (min_le_right _ _) hLinear hl
      (fun u hu k => (hShell (fun _ => u) k hu).1.2) k).2.le
  apply physicalPacketFour_referencePrefixBeta_halfCutoff_of_prescribedReadouts
  intro j hj
  exact (hScaling D l z j r hr.le (min_le_left _ _) (fun k _ => hl k) (fun k _ => hz k)
    (fun k _ => referenceShellBounds_halfCutoff D z k (hShell (fun _ => z k) (k + 1) (hz k)))
    (fun k _ => hShell z k (hz k))).localReadout

private theorem packetFour_prefixDifference_of_coordinateMarks {J : ℕ}
    (F : (Fin (J + 1) → ℂ) → ℂ) {e : ℝ} (B : Fin (J + 1) → ℝ) (he : 0 < e)
    (hF : AnalyticOnNhd ℂ F (ball 0 (4*e)))
    (hMark : ∀ p, ‖p‖ ≤ 3*e → ∀ k : Fin (J + 1),
      ‖fderiv ℂ F p (Pi.single k 1)‖ ≤ B k)
    (p q : Fin (J + 1) → ℂ) (hp : ‖p‖ ≤ 3*e) (hq : ‖q‖ ≤ 3*e) :
    ‖F q - F p‖ ≤ ∑ k : Fin (J + 1), (B k) * ‖q k - p k‖ := by
  let path (t : ℝ) := p + t • (q - p)
  have hpath (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖path t‖ ≤ 3*e := by
    have hEq : path t = (1-t) • p + t • q := by
      simp only [path, smul_sub, sub_smul, one_smul]
      abel
    rw [hEq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2),abs_of_nonneg ht.1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr ht.2))
      (mul_le_mul_of_nonneg_left hq ht.1)).trans_eq (by ring)
  have hDir (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => F (path u)) (fderiv ℂ F (path t) (q-p)) t := by
    have hP : HasDerivAt path (q-p) t := by
      simpa only [path,one_smul] using ((hasDerivAt_id' t).smul_const (q-p)).const_add p
    have hBall := mem_ball_zero_iff.mpr ((hpath t ht).trans_lt (by linarith : 3*e < 4*e))
    exact ((hF (path t) hBall).differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hP
  have hWeight (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖fderiv ℂ F (path t) (q-p)‖ ≤
        ∑ k : Fin (J + 1), (B k) * ‖q k - p k‖ := by
    let L := fderiv ℂ F (path t)
    have hExpand : (∑ k : Fin (J + 1), (q k-p k) • Pi.single k (1 : ℂ)) = q-p := by
      funext i
      simp [Finset.sum_apply,Pi.single_apply]
    change ‖L (q-p)‖ ≤ _
    conv_lhs => rw [← hExpand]
    simp only [map_sum,map_smul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_smul,mul_comm ‖q k-p k‖]
    exact mul_le_mul_of_nonneg_right (hMark _ (hpath t ht) k) (norm_nonneg _)
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hDir t ht).hasDerivWithinAt)
    (fun t ht => hWeight t ⟨ht.1,ht.2.le⟩)
  simpa only [path,zero_smul,add_zero,one_smul,add_sub_cancel] using h

private theorem packetFour_referenceFlatShift_of_shellBounds
    (K : JetFlowConstants) (hK : @JetFlowCalculusBounds coefficientRgReferenceSampler K)
    {m : ℝ} (hm : 0 < m) :
    ∃ r A : ℝ, 0 < r ∧ 0 < A ∧ ∀ (D : AdaptedInfraredCutoffData),
      m ≤ ‖linearDispersion D.shell 0 (jetMomentumBasis 0)‖ →
      (∀ (z : ℕ → ℂ) j, ‖z j‖ ≤ 1 / 96 →
        SourceRGShellBounds D j K.κ K.c₁ K.cΓ (criticalComplexShells D z true j)) →
      ∀ t : ℂ, ‖t‖ ≤ r → ∀ j,
        ‖coefficientRgComplexReferencePrefixBeta D (j + 1) (fun _ => t) -
          coefficientRgComplexReferencePrefixBeta D j (fun _ => t)‖ ≤
          A * ‖t‖ ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  obtain ⟨r₀, hr₀, hHalf⟩ := packetFour_referencePrefixBeta_halfCutoff_of_shellBounds K hK hm
  let q := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hdecay : jetFlowDecay < q := by
    unfold jetFlowDecay q
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  obtain ⟨r₁, A, hr₁, hA, hMarks⟩ :=
    coefficientRgCausalReference_analytic_mark_atRate_of_shellControl K hK hm hdecay
  refine ⟨min r₀ r₁, A, lt_min hr₀ hr₁, hA, ?_⟩
  intro D hLinear hShell t ht j
  by_cases ht0 : t = 0
  · subst t
    have hRestart := physicalPacketFour_referencePrefixBeta_restart D j (fun _ => 0) rfl
    rw [hRestart, hHalf D hLinear hShell j (fun _ => 0) (by simp [hr₀.le]), sub_self, norm_zero]
    positivity
  let J := j + 1
  let p : Fin (J + 1) → ℂ := fun _ => t
  let p₀ := Function.update p 0 0
  obtain ⟨hAnalytic, hMark⟩ := hMarks D ‖t‖ (norm_pos_iff.mpr ht0)
    (ht.trans (min_le_right _ _)) hLinear (fun z hz k => (hShell (fun _ => z) k hz).1.2)
  have hBound : ‖p‖ ≤ 3 * ‖t‖ :=
    (pi_norm_const_le t).trans (by linarith only [norm_nonneg t])
  have hBound₀ : ‖p₀‖ ≤ 3 * ‖t‖ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => by
    by_cases hk : k = 0
    · subst k
      simp [p₀, norm_nonneg]
    · simp only [p₀, Function.update_of_ne hk, p]
      linarith only [norm_nonneg t]
  let F := coefficientRgComplexReferencePrefixBeta D J
  have hDiff := packetFour_prefixDifference_of_coordinateMarks F (fun k => A * q ^ (J - k.val) * ‖t‖) (norm_pos_iff.mpr ht0)
    (hAnalytic J) (hMark J) p₀ p hBound₀ hBound
  have hSum : (∑ k : Fin (J + 1), (A * q ^ (J - k.val) * ‖t‖) * ‖p k - p₀ k‖) =
      A * ‖t‖ ^ 2 * q ^ J := by
    rw [Finset.sum_eq_single (0 : Fin (J + 1))]
    · simp only [p, p₀, Function.update_self, sub_zero, Fin.val_zero, Nat.sub_zero]
      ring
    · intro k _ hk
      simp only [p₀, Function.update_of_ne hk, sub_self, norm_zero, mul_zero]
    · simp
  rw [hSum] at hDiff
  have hp₀ : p₀ 0 = 0 := Function.update_self ..
  have hTail : (fun k : Fin (j + 1) => p₀ k.succ) = fun _ => t := by
    funext k
    simp only [p₀, Function.update_of_ne (Fin.succ_ne_zero k), p]
  dsimp only [F, J] at hDiff
  rw [physicalPacketFour_referencePrefixBeta_restart D j p₀ hp₀, hTail,
    hHalf D hLinear hShell j (fun _ => t) ((pi_norm_const_le t).trans (ht.trans (min_le_left _ _)))] at hDiff
  exact hDiff.trans (mul_le_mul_of_nonneg_left
    (by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hq.le _) hq₁.le)
    (mul_nonneg hA.le (sq_nonneg _)))

/-- Under the GMT17 input, the flat real quartic has the quadratic
half-rate bound on the entire resize family. The constant and radius are
fixed before the member and resize (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_flatReferenceCancellation_on_resizes_of_proposition10
    (E : InfraredShellData) (support : ℝ) (hsupport : 0 < support) (h10 : GMT17Proposition10Input) :
    ∃ S r C : ℝ, 0 < S ∧ 0 < r ∧ 0 < C ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let base := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (cut : {x : ℝ // 0 < x}) (hcut : cut.val ≤ base.shell.dStar.val),
            let D := criticalResizeCutoff base cut hcut
            ∀ t : ℝ, |t| ≤ r → ∀ j,
              |normalizedPureReferenceBeta D (fun _ => t) j| ≤
                C * |t| ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  obtain ⟨S₀, r₀, hS₀, hr₀, hLimit⟩ :=
    packetFour_flatReferenceLimit_on_resizes_of_proposition10 E support hsupport h10
  obtain ⟨S₁, m, K, hS₁, hm, hK, hShell⟩ := packetFour_referenceShellBounds_on_resizes support hsupport
  obtain ⟨r₁, A, hr₁, hA, hShift⟩ := packetFour_referenceFlatShift_of_shellBounds K hK hm
  obtain ⟨S₂, r₂, _, _, hS₂, hr₂, _, _, _, hReal⟩ := printedTaylor_betaMarksV2_on_resizes support hsupport
  let q := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hq : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  refine ⟨min S₀ (min S₁ S₂), min r₀ (min r₁ r₂), A / (1 - q), lt_min hS₀ (lt_min hS₁ hS₂),
    lt_min hr₀ (lt_min hr₁ hr₂), div_pos hA (sub_pos.mpr hq), ?_⟩
  intro W s b P hs i y base cut hcut D t ht
  simp only [le_min_iff] at hs ht
  obtain ⟨hLinear, hBounds⟩ := hShell W s b P hs.2.1 i y cut hcut
  have hIdent (j : ℕ) := (hReal W s b P hs.2.2 i y cut hcut).2.2 (fun _ => t) (fun _ => ht.2.2) j
  apply referenceFlat_abs_le_of_limit_and_dyadicShift
    (normalizedPureReferenceBeta D (fun _ => t))
    (hLimit W s b P hs.1 i y cut hcut t ht.1) hA.le
  intro j
  rw [hIdent (j + 1), hIdent j]
  have h := (Complex.abs_re_le_norm
    (coefficientRgComplexReferencePrefixBeta D (j + 1) (fun _ => (t : ℂ)) -
      coefficientRgComplexReferencePrefixBeta D j (fun _ => (t : ℂ)))).trans
    (hShift D hLinear hBounds t (by simpa only [Complex.norm_real, Real.norm_eq_abs] using ht.2.1) j)
  simpa only [Complex.sub_re, Complex.norm_real, Real.norm_eq_abs] using h

end TiltedIsing.Impl.RG.Packet3
