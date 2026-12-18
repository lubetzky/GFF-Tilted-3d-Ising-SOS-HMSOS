-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CriticalFlowFlatDecay
public import TiltedIsing.Impl.RG.CriticalFlowComplexBetaBound
public import TiltedIsing.Impl.RG.CriticalFlowReferenceTerminal
import TiltedIsing.Impl.RG.ReferenceConstantHistoryS2CanonicalRestriction
import TiltedIsing.Impl.RG.CoefficientRgComplexReferenceCommonSlope
import TiltedIsing.Impl.RG.CriticalFlowReferenceMarkDerivatives
import Mathlib.Tactic

/-! # Dyadic alignment of the linear reference shells -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Weak51

private theorem packetFour_adaptedCutoff_halfMomentum (D : AdaptedInfraredCutoffData)
    (k : ℕ) (q : ℝ × ℝ) :
    adaptedInfraredCutoff D (k + 1) ((1 / 2 : ℝ) • q) = adaptedInfraredCutoff D k q := by
  unfold adaptedInfraredCutoff
  rw [infraredScale_succ, smul_smul]
  have h : (infraredScale D.shell k / 2)⁻¹ * (1/2) = (infraredScale D.shell k)⁻¹ := by
    rw [inv_div, div_eq_mul_inv, mul_assoc]
    ring
  rw [h]

/-- At equal incoming ratios, the reference multiplier on the longer
prefix's shell (k+1) is exactly the dilate of shell (k). This is the
single-line identity for the aligned Taylor trees (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceMultiplier_dyadic
    (D : AdaptedInfraredCutoffData) (z z' : ℕ → ℂ) (k : ℕ) (hz : z' (k + 1) = z k)
    (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells D z' true (k + 1) w ((1 / 2 : ℝ) • q) =
      2 * criticalComplexShells D z true k w q := by
  have hχ := packetFour_adaptedCutoff_halfMomentum D k q
  have hχ' := packetFour_adaptedCutoff_halfMomentum D (k + 1) q
  have hShell : adaptedInfraredShellCutoff D (k + 1) ((1 / 2 : ℝ) • q) =
      adaptedInfraredShellCutoff D k q := by
    simp only [adaptedInfraredShellCutoff,hχ,hχ']
  have hL : linearDispersion D.shell w ((1 / 2 : ℝ) • q) =
      (1 / 2 : ℂ) * linearDispersion D.shell w q := by
    unfold linearDispersion
    rw [map_smul,Complex.real_smul]
    norm_num
  rw [criticalComplexShells_reference_eq,criticalComplexShells_reference_eq,hz,hShell,hχ,hL]
  rw [show (1 + z k * (adaptedInfraredCutoff D k q : ℂ)) *
      ((1 / 2 : ℂ) * linearDispersion D.shell w q) =
      (1 / 2 : ℂ) * ((1 + z k * (adaptedInfraredCutoff D k q : ℂ)) *
        linearDispersion D.shell w q) by ring]
  simp only [div_mul_eq_div_div,div_div_eq_mul_div]
  ring

/-- At unchanged physical momentum, rebasing the cutoff removes the
first shell and preserves the ratios at the remaining shell addresses. -/
theorem physicalPacketFour_referenceMultiplier_rebase
    (D : AdaptedInfraredCutoffData) (z : ℕ → ℂ) (k : ℕ) (w : Fin 2) (q : ℝ × ℝ) :
    criticalComplexShells (criticalHalfCutoff D) (fun i => z (i + 1)) true k w q =
      criticalComplexShells D z true (k + 1) w q := by
  rw [criticalComplexShells_reference_eq,criticalComplexShells_reference_eq]
  simp only [adaptedInfraredShellCutoff,criticalHalfCutoff_cutoff]
  rfl

/-- The scalar-recursion and quartic comparison inequalities for aligned
prefixes imply the required half-exponent shift as soon as their signed
boundary estimates are supplied (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem referenceFlat_dyadicShift_of_boundaryAndRatioMemory
    (T d : ℕ → ℝ) {t A B C : ℝ} (ht : |t| ≤ 1) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hd : ∀ j, 0 ≤ d j)
    (hSmall : B * |t| ^ 2 *
      (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 1 / 2)
    (hRatio : ∀ j, d j ≤ A * |t| ^ 2 * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j +
      B * |t| ^ 2 * ∑ k ∈ Finset.range j, ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j-k) * d k)
    (hQuartic : ∀ j, |T (j+1) - T j| ≤ A * |t| ^ 2 * ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ j +
      C * |t| * ∑ k ∈ Finset.range (j+1), ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (j-k) * d k) :
    ∀ j, |T (j+1) - T j| ≤
      (A + 2 * A * C *
        (1 - (2 : ℝ) ^ (-(3 / 4 : ℝ)) / (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹) *
        |t| ^ 2 * ((2 : ℝ) ^ (-(1 / 2 : ℝ))) ^ j := by
  let a := (2 : ℝ) ^ (-(3 / 4 : ℝ))
  let b := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  let M := (1-a/b)⁻¹
  let L := 2 * A * |t| ^ 2
  have ha : 0 ≤ a := Real.rpow_nonneg (by norm_num) _
  have hb : 0 < b := Real.rpow_pos_of_pos (by norm_num) _
  have hab : a < b := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  have hM : 0 ≤ M := inv_nonneg.mpr (sub_nonneg.mpr ((div_lt_one hb).mpr hab).le)
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hPow j : a ^ j ≤ b ^ j := pow_le_pow_left₀ ha hab.le _
  have hMemory (j n : ℕ) (hn : n ≤ j+1)
      (hLocal : ∀ k < n, d k ≤ L * b ^ k) :
      (∑ k ∈ Finset.range n, a ^ (j-k) * d k) ≤ L * (M * b ^ j) := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, a ^ (j-k) * (L * b ^ k) :=
        Finset.sum_le_sum (fun k hk => mul_le_mul_of_nonneg_left
          (hLocal k (Finset.mem_range.mp hk)) (pow_nonneg ha _))
      _ = L * (∑ k ∈ Finset.range n, a ^ (j-k) * b ^ k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
          (fun k _ _ => mul_nonneg (pow_nonneg ha _) (pow_nonneg hb.le _))).trans
            (criticalBeta_memory_sum_le ha hb hab j)) hL
  have hBound (j : ℕ) : d j ≤ L * b ^ j := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hT : B * |t|^2 * M ≤ 1/2 := hSmall
      calc
        d j ≤ A * |t|^2 * a^j + B * |t|^2 * ∑ k ∈ Finset.range j, a^(j-k) * d k := hRatio j
        _ ≤ A * |t|^2 * b^j + B * |t|^2 * (L * (M * b^j)) := add_le_add
          (mul_le_mul_of_nonneg_left (hPow j) (by positivity))
          (mul_le_mul_of_nonneg_left (hMemory j j (Nat.le_succ _) ih) (by positivity))
        _ = A * |t|^2 * b^j + (B * |t|^2 * M) * (L * b^j) := by ring
        _ ≤ A * |t|^2 * b^j + (1/2) * (L * b^j) := add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hT (mul_nonneg hL (pow_nonneg hb.le _)))
        _ = L * b^j := by dsimp only [L]; ring
  intro j
  calc
    _ ≤ A * |t|^2 * a^j + C * |t| * ∑ k ∈ Finset.range (j+1), a^(j-k) * d k := hQuartic j
    _ ≤ A * |t|^2 * b^j + C * (L * (M * b^j)) := by
      refine add_le_add (mul_le_mul_of_nonneg_left (hPow j) (by positivity)) ?_
      exact (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right hC ht)
        (Finset.sum_nonneg (fun k _ => mul_nonneg (pow_nonneg ha _) (hd k)))).trans
          (mul_le_mul_of_nonneg_left (hMemory j (j+1) le_rfl (fun k _ => hBound k)) hC)
    _ = _ := by dsimp only [L,M,a,b]; ring

/-- The normalized physical beta is the real restriction of the paired
reference readout, at every real prefix on the common activity ball.
This identifies the flat value in the real forcing with the one in the
trajectory limit argument (the proof of Lemma 5.23 [`lem:reference-localization-comparison`]). -/
theorem physicalPacketFour_referenceBeta_eq_re_prefix_on_member (support : ℝ) (hsupport : 0 < support) :
    ∃ S r : ℝ, 0 < S ∧ 0 < r ∧
      ∀ (W : CoefficientRgCompactLiquidWeightSet) (s : {x : ℝ // 0 < x}) (b : ℝ)
        (P : VacuumPacketOneMember W support s b), s.val ≤ S →
        ∀ (i : W.weights) (y : DressedSourceParameter s.val b),
          let D := physicalNativeShellChart (movingNativeChart (P.O i y))
          ∀ (l : ℕ → ℝ), (∀ k, |l k| ≤ r) → ∀ j,
            normalizedPureReferenceBeta D l j =
              (coefficientRgComplexReferencePrefixBeta D j (fun k => (l k.val : ℂ))).re := by
  obtain ⟨S,m,K,hS,hm,hK,hMember⟩ := physicalPacketFour_referenceShellBounds_before_member support hsupport
  obtain ⟨r₀,hr₀,hSlope⟩ := coefficientRgComplexReferenceReadout_uniform_of_shellBounds K hK hm
  obtain ⟨r₁,_,hr₁,_,hSmall⟩ := coefficientRgReferenceScalarHistory_le_of_shellControl
    K hK hm (by norm_num : (0 : ℝ) < 1/96) le_rfl
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  refine ⟨S,r,hS,hr,?_⟩
  intro W s b P hs i y D l hl j
  obtain ⟨hLinear,hShell⟩ := hMember W s b P hs i y
  let v : Fin (j+1) → ℝ := fun k => l k.val
  let L (k : ℕ) : ℂ := criticalExtendPrefix v k
  have hL k : ‖L k‖ ≤ r := by
    by_cases hk : k < j+1
    · simpa only [L,v,criticalExtendPrefix,dite_eq_left hk,Complex.norm_real,Real.norm_eq_abs] using hl k
    · simpa only [L,criticalExtendPrefix,dite_eq_right hk,Complex.ofReal_zero,norm_zero] using hr.le
  have h := normalizedPureReferenceBeta_eq_re_complexPrefix_of_commonSlope D j v
    (hSlope D (criticalComplexPureHistory L) r hr.le (min_le_left _ _) hLinear hL hShell).reference_slope
    (fun k hk => by
      have hz := (hSmall D L r hr.le (min_le_right _ _) hLinear hL
        (fun z hz k => (hShell (fun _ => z) k hz).1.2) (k + 1)).2
      have hn := norm_one_add_ge (x := criticalComplexScalarHistory D L (k + 1))
      change 1 + criticalComplexScalarHistory D L (k + 1) = 0 at hk
      rw [hk,norm_zero] at hn
      linarith)
  have hPrefix k (hk : k ≤ j) : l k = criticalExtendPrefix v k := by
    simp only [criticalExtendPrefix,dite_eq_left (Nat.lt_succ_of_le hk),v]
  exact (normalizedPureReferenceBeta_congr_quarticPrefix D j hPrefix).trans h

end TiltedIsing.Impl.RG.Packet3
