-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MatchedSourceReference
public import TiltedIsing.Impl.RG.ReferenceTwoEdgeNormalization
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Matched normalization increments and source characters

§5.7.1 [`sec:sharp-source-flow`]. Compare the logarithms of the actual normalization
ratios. Distinct reference characters force the off-diagonal source
entries of an equivariant local readout to vanish.
-/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG

/-- The weighted marks in the normalization increment comparison
(§5.7.1 [`sec:sharp-source-flow`]) preserve the slower rate of the quartic history.
The first term is the contribution of the initial irrelevant endpoint. -/
theorem matchedReferenceNormalizationDifference_of_markedBound
    (quartic quarticR z zR : ℕ → ℝ) {A B I r q : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ I) (hr : 0 ≤ r) (hrq : r < q)
    (hQuartic : ∀ k, |quartic k - quarticR k| ≤ A * q ^ k)
    (hMark : ∀ j, |z j - zR j| ≤ I * r ^ j +
      ∑ k ∈ Finset.range (j + 1), B * r ^ (j - k) * |quartic k - quarticR k|) :
    ∀ j, |z j - zR j| ≤ (I + B * A * (1 - r / q)⁻¹) * q ^ j := by
  intro j
  have hq : 0 < q := hr.trans_lt hrq
  have hratio₀ : 0 ≤ r / q := div_nonneg hr hq.le
  have hratio₁ : r / q < 1 := (div_lt_one hq).mpr hrq
  have hEq (k : ℕ) (hk : k ∈ Finset.range (j + 1)) :
      B * r ^ (j - k) * (A * q ^ k) = (B * A * q ^ j) * (r / q) ^ (j - k) := by
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hpow : q ^ j = q ^ k * q ^ (j - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkj]
    rw [hpow, div_pow]
    field_simp [hq.ne']
    <;> ring
  have hSum : (∑ k ∈ Finset.range (j + 1), (r / q) ^ (j - k)) ≤ (1 - r / q)⁻¹ := by
    calc
      _ = ∑ k ∈ Finset.range (j + 1), (r / q) ^ k := by
        simpa only [Nat.add_sub_cancel] using
          Finset.sum_range_reflect (fun k => (r / q) ^ k) (j + 1)
      _ ≤ _ := by
        rw [← tsum_geometric_of_lt_one hratio₀ hratio₁]
        exact (summable_geometric_of_lt_one hratio₀ hratio₁).sum_le_tsum _
          (fun k _ => pow_nonneg hratio₀ _)
  calc
    _ ≤ I * r ^ j + ∑ k ∈ Finset.range (j + 1), B * r ^ (j - k) * (A * q ^ k) := by
      refine (hMark j).trans (add_le_add le_rfl (Finset.sum_le_sum fun k _ => ?_))
      exact mul_le_mul_of_nonneg_left (hQuartic k) (mul_nonneg hB (pow_nonneg hr _))
    _ ≤ I * q ^ j + (B * A * q ^ j) * (1 - r / q)⁻¹ := by
      refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrq.le _) hI) ?_
      rw [Finset.sum_congr rfl hEq, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hSum (by positivity)
    _ = _ := by ring

private theorem matchedLog_sub_le {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) :
    Real.log x - Real.log y ≤ 2 * |x - y| := by
  have hy₀ : 0 < y := by linarith
  have hx₀ : 0 < x := by linarith
  rw [← Real.log_div hx₀.ne' hy₀.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hx₀ hy₀)).trans ?_
  have h : x / y - 1 = (x - y) / y := by
    field_simp
  rw [h, div_le_iff₀ hy₀]
  have hAbs := abs_nonneg (x - y)
  nlinarith [le_abs_self (x - y), mul_nonneg hAbs (show 0 ≤ y - 1 / 2 by linarith)]

/-- Perturbing normalization increments in the fixed positive
neighborhood in §5.7.1 [`sec:sharp-source-flow`] perturbs their log ratio by the same rate. -/
theorem matchedReferenceLogIncrement_abs_le {z zR : ℝ}
    (hz : 1 / 2 ≤ 1 + z) (hzR : 1 / 2 ≤ 1 + zR) :
    |Real.log (1 + z) - Real.log (1 + zR)| ≤ 2 * |z - zR| := by
  have h := matchedLog_sub_le hz hzR
  have h' := matchedLog_sub_le hzR hz
  have hdiff : (1 + z) - (1 + zR) = z - zR := by ring
  have hdiff' : (1 + zR) - (1 + z) = -(z - zR) := by ring
  rw [hdiff] at h
  rw [hdiff', abs_neg] at h'
  exact abs_le.mpr ⟨by linarith, h⟩

/-- The log of the matched ratio of running normalizations converges
with a geometric tail, using only ratios of successive scales. -/
theorem matchedReferenceLogRatio_of_incrementBound
    (Z ZR z zR : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hZR : ∀ j, 0 < ZR j)
    (hinitial : Z 0 = ZR 0)
    (hStep : ∀ j, Z (j + 1) = Z j * (1 + z j))
    (hStepR : ∀ j, ZR (j + 1) = ZR j * (1 + zR j))
    (hz : ∀ j, 1 / 2 ≤ 1 + z j) (hzR : ∀ j, 1 / 2 ≤ 1 + zR j)
    {A q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hDiff : ∀ j, |z j - zR j| ≤ A * q ^ j) :
    ∃ a : ℝ, |a| ≤ 2 * A * (1 - q)⁻¹ ∧
      Tendsto (fun j => Real.log (Z j / ZR j)) atTop (𝓝 a) ∧
      ∀ j, |Real.log (Z j / ZR j) - a| ≤ 2 * A * q ^ j * (1 - q)⁻¹ := by
  let D (j : ℕ) := Real.log (1 + z j) - Real.log (1 + zR j)
  let H (j : ℕ) := Real.log (Z j / ZR j)
  have hH (j : ℕ) : H (j + 1) - H j = D j := by
    dsimp [H, D]
    rw [Real.log_div (hZ _).ne' (hZR _).ne', Real.log_div (hZ _).ne' (hZR _).ne',
      hStep, hStepR, Real.log_mul (hZ j).ne' (by linarith [hz j]),
      Real.log_mul (hZR j).ne' (by linarith [hzR j])]
    ring
  have h0 : H 0 = 0 := by simp [H, hinitial, (hZR 0).ne']
  have hBound : ∀ j, ‖D j‖ ≤ (2 * A) * q ^ j := by
    intro j
    rw [Real.norm_eq_abs, mul_assoc]
    exact (matchedReferenceLogIncrement_abs_le (hz j) (hzR j)).trans (by gcongr; exact hDiff j)
  have hNorm : Summable (fun j => ‖D j‖) :=
    ((summable_geometric_of_lt_one hq₀ hq₁).mul_left _).of_nonneg_of_le (fun _ => norm_nonneg _) hBound
  have hLimit : Tendsto H atTop (𝓝 (∑' j, D j)) := by
    have hSum := hNorm.of_norm.hasSum.tendsto_sum_nat
    simpa only [← hH, Finset.sum_range_sub, h0, sub_zero] using hSum
  have hTail j := matchedReferenceHistoryTail_of_incrementBound H _ hLimit hq₀ hq₁
    (fun j => (hH j).symm ▸ hBound j) j
  refine ⟨_, ?_, hLimit, fun j => ?_⟩
  · simpa only [h0, sub_zero, pow_zero, mul_one, Real.norm_eq_abs] using hTail 0
  · simpa only [Real.norm_eq_abs, abs_sub_comm] using hTail j

private theorem matchedReference_exp_sub_one_le {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1| ≤ 2 * |x| := by
  have ht := Real.norm_exp_sub_one_sub_id_le (by simpa only [Real.norm_eq_abs] using hx)
  have ht' : |Real.exp x - 1 - x| ≤ |x| ^ 2 := by simpa only [Real.norm_eq_abs] using ht
  calc
    _ = |(Real.exp x - 1 - x) + x| := by ring_nf
    _ ≤ |Real.exp x - 1 - x| + |x| := abs_add_le _ _
    _ ≤ _ := by nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr hx)]

/-- Exponentiating the matched logarithmic history gives the
normalization ratio with a nonzero limiting constant and the same
geometric relative-error rate, §5.7.1 [`sec:sharp-source-flow`]. -/
theorem matchedReferenceRatio_of_incrementBound
    (Z ZR z zR : ℕ → ℝ) (hZ : ∀ j, 0 < Z j) (hZR : ∀ j, 0 < ZR j)
    (hinitial : Z 0 = ZR 0)
    (hStep : ∀ j, Z (j + 1) = Z j * (1 + z j))
    (hStepR : ∀ j, ZR (j + 1) = ZR j * (1 + zR j))
    (hz : ∀ j, 1 / 2 ≤ 1 + z j) (hzR : ∀ j, 1 / 2 ≤ 1 + zR j)
    {A q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1)
    (hDiff : ∀ j, |z j - zR j| ≤ A * q ^ j)
    (hsmall : 2 * A * (1 - q)⁻¹ ≤ 1) :
    ∃ a : ℝ, 0 < a ∧ |a - 1| ≤ 4 * A * (1 - q)⁻¹ ∧
      ∀ j, ∃ e : ℝ, |e| ≤ 4 * A * q ^ j * (1 - q)⁻¹ ∧
        Z j / ZR j = a * (1 + e) := by
  obtain ⟨ℓ, hℓ, _, hTail⟩ := matchedReferenceLogRatio_of_incrementBound
    Z ZR z zR hZ hZR hinitial hStep hStepR hz hzR hq₀ hq₁ hDiff
  refine ⟨Real.exp ℓ, Real.exp_pos _, ?_, fun j => ?_⟩
  · calc
      _ ≤ 2 * |ℓ| := matchedReference_exp_sub_one_le (hℓ.trans hsmall)
      _ ≤ _ := by linarith
  have hA : 0 ≤ A := by simpa using (abs_nonneg (z 0 - zR 0)).trans (hDiff 0)
  let d := Real.log (Z j / ZR j) - ℓ
  have hd : |d| ≤ 1 := by
    refine (hTail j).trans (?_ : 2 * A * q ^ j * (1 - q)⁻¹ ≤ 1)
    refine le_trans ?_ hsmall
    conv_rhs => rw [← mul_one (2 * A)]
    gcongr
    exact pow_le_one₀ hq₀ hq₁.le
  refine ⟨Real.exp d - 1, ?_, ?_⟩
  · calc
      _ ≤ 2 * |d| := matchedReference_exp_sub_one_le hd
      _ ≤ _ := by dsimp [d]; linarith [hTail j]
  · rw [show 1 + (Real.exp d - 1) = Real.exp d by ring, ← Real.exp_add]
    rw [show ℓ + d = Real.log (Z j / ZR j) by dsimp [d]; ring,
      Real.exp_log (div_pos (hZ j) (hZR j))]

/-- The GMT20 special endpoints before (6.159) divide the
unnormalized source at `h` by the field factor at `h - 1`.
In infrared indices this is `Y j / Z (j + 1)`, so the limiting
amplitude contains the factor `2 ^ (-ηZ)`. -/
theorem matchedReferenceNormalizedSource_of_shiftedAsymptotics
    {Y Z A B eY eZ : ℂ} {ηY ηZ : ℝ} (j : ℕ)
    (hY : Y = B * ((2 : ℝ) ^ (ηY * j) : ℝ) * (1 + eY))
    (hZ : Z = A * ((2 : ℝ) ^ (ηZ * ((j : ℝ) + 1)) : ℝ) * (1 + eZ))
    (hA : A ≠ 0) (heZ : ‖eZ‖ ≤ 1 / 2) :
    ∃ e : ℂ, ‖e‖ ≤ 2 * (‖eY‖ + ‖eZ‖) ∧
      Y / Z = B / (A * ((2 : ℝ) ^ ηZ : ℝ)) *
        ((2 : ℝ) ^ ((ηY - ηZ) * j) : ℝ) * (1 + e) := by
  have hZ' : Z = (A * ((2 : ℝ) ^ ηZ : ℝ)) *
      ((2 : ℝ) ^ (ηZ * j) : ℝ) * (1 + eZ) := by
    rw [hZ, show ηZ * ((j : ℝ) + 1) = ηZ * (j : ℝ) + ηZ by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Complex.ofReal_mul]
    ring
  have hA' : A * ((2 : ℝ) ^ ηZ : ℝ) ≠ 0 :=
    mul_ne_zero hA (Complex.ofReal_ne_zero.mpr
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne')
  exact matchedReferenceNormalizedSource_of_asymptotics j hY hZ' hA' heZ

/-- The mass source exponent of the matched model is small whenever
the anomaly coefficient is small. This uses GMT20 (4.20) and (6.110)
in the same normalization. -/
theorem matchedReferenceMassExponent_abs_le_of_GMT20
    (Q : GMT20MatchedExponentReadout) (hMatch : Q.referenceQuarticLimit = Q.physicalQuarticLimit)
    (hτ : |gmt20ReferenceTau Q.Δ.val Q.bareQuartic| ≤ 1 / 2)
    (h : GMT20MatchedMassExponentCandidate Q hMatch (hτ.trans_lt (by norm_num))) :
    |Q.η₁ - Q.η| ≤ 4 * |gmt20ReferenceTau Q.Δ.val Q.bareQuartic| := by
  let τ := gmt20ReferenceTau Q.Δ.val Q.bareQuartic
  have hDen : 1 / 2 ≤ 1 + τ := by
    change |τ| ≤ 1 / 2 at hτ
    linarith [(abs_le.mp hτ).1]
  have hPos : 0 < 1 + τ := by linarith
  have hEq : Q.η₁ - Q.η = 2 * τ / (1 + τ) := by
    change (1 - τ) / (1 + τ) = 1 + Q.η - Q.η₁ at h
    have h' := (div_eq_iff hPos.ne').mp h
    apply (eq_div_iff hPos.ne').mpr
    nlinarith only [h']
  rw [hEq, abs_div, abs_mul, abs_of_pos hPos, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)),
    div_le_iff₀ hPos]
  change 2 * |τ| ≤ 4 * |τ| * (1 + τ)
  nlinarith [mul_nonneg (abs_nonneg τ) (show 0 ≤ 1 + τ - 1/2 by linarith)]

/-- Two character values for each ordered source label. The first
coordinate is the density/mass flag. The first evaluation is a flavor
phase and the second is a spatial rotation in adapted coordinates.
For a mass label only the flavor phase is needed. -/
@[expose] noncomputable def referenceSourceDistinguishingCharacter
    (a : Bool × Bool) (rotation : Bool) : ℂ :=
  if rotation then
    if a.1 then 1 else if a.2 then Complex.I else -Complex.I
  else
    if a.1 then if a.2 then Complex.I else -Complex.I else 1

/-- The two tests of §5.7.1 [`sec:sharp-source-flow`] separate every pair of distinct
labels. The equivariance premise is on each entry of the readout. -/
theorem matchedReferenceSource_diagonal_of_characterEquivariance
    (M : (Bool × Bool) → (Bool × Bool) → ℂ)
    (h : ∀ a b r, referenceSourceDistinguishingCharacter a r * M a b =
      referenceSourceDistinguishingCharacter b r * M a b) :
    ∀ a b, a ≠ b → M a b = 0 := by
  intro a b hab
  by_contra hne
  have hEq r := mul_right_cancel₀ hne (h a b r)
  rcases a with ⟨aMass, aChir⟩
  rcases b with ⟨bMass, bChir⟩
  have hF := congrArg Complex.im (hEq false)
  have hR := congrArg Complex.im (hEq true)
  cases aMass <;> cases aChir <;> cases bMass <;> cases bChir <;>
    simp [referenceSourceDistinguishingCharacter] at hF hR hab
  all_goals linarith

end TiltedIsing.Impl.RG
