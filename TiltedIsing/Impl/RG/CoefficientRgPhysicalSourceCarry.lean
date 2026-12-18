-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceFreeStep
public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # Half-scale estimate for normalized, uncontracted source remainders -/

public section

namespace TiltedIsing.Impl.RG

open Filter Topology Lozenge

/-- Use the centered first moment for the marginal sector after subtraction
of its local term. All other sectors retain the ordinary engineering exponent
(Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRawRemainderWeight
    (κ ρ s : ℝ) (i : SourceRGRawSourceIndex) : ℝ :=
  sourceRGRawSourceWeight κ ρ s i *
    (if i.1 + jetWordOrder i.2.1 = 0
      then s * ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖ else 1)

/-- At half scale the centered remainder weight pays for the normalization
of every even degree, with reserve below the required memory rate. -/
theorem sourceRGRawRemainderWeight_normalized_half_le
    {κ ρ s a : ℝ} (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s)
    (ha : 0 ≤ a) (ha' : a ≤ 17 / 16) (i : SourceRGRawSourceIndex) :
    sourceRGRawRemainderWeight κ ρ (s / 2) i * a ^ (i.1 + 1) ≤
      (289 / 512) * sourceRGRawRemainderWeight κ ρ s i := by
  have hsp := jetPositionWeight_scale_mono i.2.2 hκ (show s / 2 ≤ s by linarith)
  have hsp0 : 0 ≤ jetPositionWeight κ (s / 2) i.2.2 := (Real.exp_pos _).le
  have hsp1 : 0 ≤ jetPositionWeight κ s i.2.2 := (Real.exp_pos _).le
  let k := i.1
  let e := i.1 + jetWordOrder i.2.1
  let b : ℝ := ρ ^ (2 * k + 2) / (Nat.factorial (2 * k + 2) : ℝ)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hke : k ≤ e := Nat.le_add_right _ _
  change
    b * (s / 2) ^ e * _ * (if e = 0 then _ else _) * a ^ (k + 1) ≤
      (289 / 512) * (b * s ^ e * _ * (if e = 0 then _ else _))
  by_cases he : e = 0
  · have hk : k = 0 := Nat.eq_zero_of_le_zero (he ▸ hke)
    simp only [he, hk, pow_zero, zero_add, pow_one, mul_one, ite_true]
    let m := ∑ l, ‖rgIntegerDisplacement (i.2.2 l)‖
    have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => norm_nonneg _
    change b * jetPositionWeight κ (s / 2) i.2.2 * (s / 2 * m) * a ≤
      (289 / 512) * (b * jetPositionWeight κ s i.2.2 * (s * m))
    calc
      _ = (a / 2) * (b * jetPositionWeight κ (s / 2) i.2.2 * (s * m)) := by ring
      _ ≤ (289 / 512) * (b * jetPositionWeight κ s i.2.2 * (s * m)) := by
        apply mul_le_mul (by linarith : a / 2 ≤ (289 : ℝ) / 512)
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsp hb)
            (mul_nonneg hs hm)
        · positivity
        · norm_num
  · have hfactor_aux (k' : ℕ) (hk' : k' ≤ e) :
        a ^ (k' + 1) / (2 : ℝ) ^ e ≤ 289 / 512 := by
      cases k' with
      | zero =>
        have ht : (2 : ℝ) ≤ 2 ^ e := le_self_pow₀ (by norm_num) he
        simp only [zero_add, pow_one]
        rw [div_le_iff₀ (by positivity)]
        linarith [mul_le_mul_of_nonneg_left ht (by norm_num : 0 ≤ (289 : ℝ) / 512)]
      | succ l =>
        have ht : (2 : ℝ) ^ (l + 1) ≤ 2 ^ e :=
          pow_le_pow_right₀ (by norm_num) hk'
        have hp : (a / 2) ^ l ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
        have ha₂ : a ^ 2 ≤ (17 / 16 : ℝ) ^ 2 := by gcongr
        calc
          _ ≤ a ^ (l + 1 + 1) / (2 : ℝ) ^ (l + 1) := by gcongr
          _ = (a ^ 2 / 2) * (a / 2) ^ l := by
            rw [show l + 1 + 1 = l + 2 by omega, pow_add, pow_succ, div_pow]
            ring
          _ ≤ 289 / 512 := by
            calc
              _ ≤ (17 / 16 : ℝ) ^ 2 / 2 * 1 := by gcongr
              _ = _ := by norm_num
    simp only [ite_eq_right he, mul_one, div_pow]
    calc
      _ = (a ^ (k + 1) / (2 : ℝ) ^ e) *
          (b * s ^ e * jetPositionWeight κ (s / 2) i.2.2) := by ring
      _ ≤ (289 / 512) * (b * s ^ e * jetPositionWeight κ s i.2.2) := by
        exact mul_le_mul (hfactor_aux k hke)
          (mul_le_mul_of_nonneg_left hsp (by positivity)) (by positivity) (by norm_num)

/-- The weighted absolute sum of the actual normalized uncontracted carry
has the same contraction factor uniformly over all positive even degrees.
The ratio bound is inherited from the shared constant of the matched flow. -/
theorem CoefficientRgMatchedBulkFlowOutput.sourceRemainderCarry_half_le_of_causal
    {D : AdaptedInfraredCutoffData} {κ ρ C s : ℝ}
    {O : CoefficientRgMatchedBulkFlowOutput D κ ρ}
    (hflow : O.FlowIsCausal) (h : O.HasCausalNormalization C)
    (hsmall : C * O.dBeta ^ 2 ≤ 1 / 32)
    (hκ : 0 ≤ κ) (hρ : 0 ≤ ρ) (hs : 0 ≤ s) (j : ℕ) (K : SourceRGRawKernel)
    (hK : Summable fun i : SourceRGRawSourceIndex =>
      sourceRGRawRemainderWeight κ ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖) :
    let ζ := O.prescribedHistory.normalization j
    (∑' i : SourceRGRawSourceIndex, sourceRGRawRemainderWeight κ ρ (s / 2) i *
      ‖sourceRGRawNormalize ζ K (2 * i.1 + 2) i.2.1 i.2.2‖) ≤
      (289 / 512) * ∑' i : SourceRGRawSourceIndex,
        sourceRGRawRemainderWeight κ ρ s i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖ := by
  intro ζ
  have ha : ‖ζ⁻¹‖ ≤ 17 / 16 := by
    have hζ := O.sourceNormalization_inv_norm_le_of_causal hflow h (by linarith) j
    change ‖ζ⁻¹‖ ≤ _ at hζ
    linarith
  have hp (i : SourceRGRawSourceIndex) :
      sourceRGRawRemainderWeight κ ρ (s / 2) i *
        ‖sourceRGRawNormalize ζ K (2 * i.1 + 2) i.2.1 i.2.2‖ ≤
      (289 / 512) * (sourceRGRawRemainderWeight κ ρ s i *
        ‖K (2 * i.1 + 2) i.2.1 i.2.2‖) := by
    rw [sourceRGRawNormalize, norm_mul, norm_pow,
      show (2 * i.1 + 2) / 2 = i.1 + 1 by omega, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (sourceRGRawRemainderWeight_normalized_half_le hκ hρ hs (norm_nonneg _) ha i)
      (norm_nonneg _)
  have hn (i : SourceRGRawSourceIndex) :
      0 ≤ sourceRGRawRemainderWeight κ ρ (s / 2) i *
        ‖sourceRGRawNormalize ζ K (2 * i.1 + 2) i.2.1 i.2.2‖ := by
    unfold sourceRGRawRemainderWeight sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  rw [← tsum_mul_left]
  exact (Summable.of_nonneg_of_le hn hp (hK.mul_left _)).tsum_le_tsum hp (hK.mul_left _)

/-- The carry constant is strictly below the memory rate in
`prop:source-flow-bound` (Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawRemainderCarry_lt_memoryRate :
    (289 / 512 : ℝ) < (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hpow : (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ)) = 1 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg, Real.rpow_natCast]
  by_contra! h
  have hh : (((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ (4 : ℕ)) ≤ (289 / 512 : ℝ) ^ (4 : ℕ) := by
    gcongr
  rw [hpow] at hh
  norm_num at hh

/-- The normalization reserve used in the carry estimate holds beyond one
temperature threshold for every member with the same matched parameters.
The threshold is independent of the weight, sector parameter and output
(Theorem 5.29 [`thm:matched-bulk-flow`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem CoefficientRgMatchedFlowParameters.eventually_sourceNormalizationSmall
    [LinearOrder FieldOccurrence] (MP : CoefficientRgMatchedFlowParameters) :
    ∀ᶠ β : ℝ in atTop,
      ∀ {F : RGAdmissible (ℝ × ℝ)} {hβ : β ∈ F.betaRange}
        {ξ : ℝ × ℝ} {hξ : ξ ∈ F.parameterRange} {w : LiquidHoneycombWeights}
        {D : AdaptedInfraredCutoffData} {O : CoefficientRgMatchedBulkFlowOutput D MP.κ MP.ρ},
        O.IsMatchedFlowMember MP F β hβ ξ hξ w → MP.C * O.dBeta ^ 2 ≤ 1 / 32 := by
  have hp : Tendsto (fun β : ℝ => Real.rpow β (2 / 5 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  have hd : Tendsto (fun β : ℝ => MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp (hp.const_mul_atTop_of_neg (neg_neg_of_pos MP.cd_pos))).const_mul MP.Cd
  have hz : Tendsto
      (fun β : ℝ => MP.C * (MP.Cd * Real.exp (-MP.cd * Real.rpow β (2 / 5 : ℝ))) ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hd.pow 2).const_mul MP.C
  filter_upwards [hz.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 32)] with β hsmall
  intro F hβ ξ hξ w D O hO
  obtain ⟨hOβ, -, hCd, hcd, -⟩ := hO
  rw [O.dBeta_eq, hOβ, hCd, hcd]
  exact hsmall

/-! ## Statement

The uncontracted step is the identity on raw coefficients before multiplying
each degree `2k+2` by the actual inverse field ratio to power `k+1`
(the proof of Proposition 5.31 [`prop:source-flow-bound`]). Halving the scale pays for this power through the
engineering exponent, except in the zero-order bilinear sector where the
centered moment pays one power (Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Lemma 5.30 [`lem:source-endpoints-localization`]).
The strictly smaller carry rate leaves room for contracted terms before
reaching the rate in Proposition 5.31 [`prop:source-flow-bound`]. The absolute sum uses the centered
weight on the zero-jet remainder; the local bilinear is estimated separately.
-/

end TiltedIsing.Impl.RG
