-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DensityNativeSingletonSeed
public import TiltedIsing.Impl.RG.DensityInitialRemainderChart
import TiltedIsing.Impl.RG.DensitySeedCorrectionMass
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkCountedStep
import TiltedIsing.Impl.Transfer.HmsosSampledOneSourceEnvelopeCarry
import all TiltedIsing.Impl.Transfer.HmsosSampledOneSourcePhysicalRemainderProjection

/-! # Weighted defect of the corrected singleton -/

public section

namespace TiltedIsing.Impl.RG

open MeasureTheory
open scoped ENNReal

private theorem seedDiscMass_compare {κ κ' ρ s s' C : ℝ}
    (hρ : 0 ≤ ρ) (hs' : 0 < s')
    (U : SourceRGRawKernel)
    (h : ∀ i, hmsosSampledSourceDiscWeight κ' ρ s' 0 i ≤
      C * hmsosSampledSourceDiscWeight κ ρ s 0 i)
    (hU : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) :
    let m (i : HmsosSampledSourceCoefficient) :=
      hmsosSampledSourceDiscWeight κ' ρ s' 0 i * ‖U i.1 i.2.1 i.2.2‖
    Summable m ∧ (∑' i, m i) ≤ C *
      ∑' i : HmsosSampledSourceCoefficient,
        hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖ := by
  intro m
  have hle (i : HmsosSampledSourceCoefficient) : m i ≤ C *
      (hmsosSampledSourceDiscWeight κ ρ s 0 i * ‖U i.1 i.2.1 i.2.2‖) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h i) (norm_nonneg _)
  have hm := (hU.mul_left C).of_nonneg_of_le (fun i => by
    unfold m hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity) hle
  exact ⟨hm, (hm.tsum_le_tsum hle (hU.mul_left C)).trans_eq tsum_mul_left⟩

private theorem seedRemainderState_add_correction {κ ρ s R₀ R₁ d : ℝ}
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hs : 0 < s)
    (D W : SourceRGRawKernel)
    (hD : Summable fun i : HmsosSampledSourceCoefficient =>
      hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i * ‖D i.1 i.2.1 i.2.2‖)
    (hDb : (∑' i : HmsosSampledSourceCoefficient,
      hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i * ‖D i.1 i.2.1 i.2.2‖) ≤ R₀ * d)
    (hW : Summable fun i : SourceRGRawSourceIndex =>
      sourceRGRawAnchoredRemainderWeight 0 κ ρ s i * ‖W (2 * i.1 + 2) i.2.1 i.2.2‖)
    (hWb : (∑' i : SourceRGRawSourceIndex,
      sourceRGRawAnchoredRemainderWeight 0 κ ρ s i * ‖W (2 * i.1 + 2) i.2.1 i.2.2‖) ≤ R₁ * d) :
    ∃ v : SourceRGRawSourceSpace,
      (∀ i, v i = (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) *
        (D (2 * i.1 + 2) i.2.1 i.2.2 + W (2 * i.1 + 2) i.2.1 i.2.2)) ∧
      ‖v‖ ≤ (s * (1 + 8 / κ ^ 2) * R₀ + R₁) * d := by
  obtain ⟨v, hv, hvb⟩ := sourceRGRawRemainderState_of_discMass hκ hρ hs D hD
  let u (i : SourceRGRawSourceIndex) :=
    (sourceRGRawAnchoredRemainderWeight 0 κ ρ s i : ℂ) * W (2 * i.1 + 2) i.2.1 i.2.2
  have hu (i : SourceRGRawSourceIndex) : ‖u i‖ =
      sourceRGRawAnchoredRemainderWeight 0 κ ρ s i * ‖W (2 * i.1 + 2) i.2.1 i.2.2‖ := by
    simp only [u, norm_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg]
    unfold sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  let w : SourceRGRawSourceSpace := ⟨u, memℓp_gen (by
    simpa only [ENNReal.toReal_one, Real.rpow_one, hu] using hW)⟩
  have hwb : ‖w‖ ≤ R₁ * d := by
    rw [lp.norm_eq_tsum_rpow (by simp : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
    simpa only [ENNReal.toReal_one, div_one, Real.rpow_one, show ∀ i, w i = u i from fun _ => rfl,
      hu] using hWb
  refine ⟨v + w, fun i => ?_, (norm_add_le _ _).trans ?_⟩
  · change v i + u i = _
    rw [hv, mul_add]
  · calc
      _ ≤ s * (1 + 8 / κ ^ 2) * (R₀ * d) + R₁ * d :=
        add_le_add (hvb.trans (mul_le_mul_of_nonneg_left hDb (by positivity))) hwb
      _ = _ := by ring

/-- On a fixed outer scale, the corrected singleton starts in the anchored
remainder chart with a defect proportional to the temperature amplitude. -/
theorem hmsosSampledOneSourceInitialAt_of_outerDiscDefect
    {κ ρ s c₁ cΓ A B I : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hI : 0 ≤ I) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) :
    ∃ C > 0, ∀ {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p}
      (G : JetKernelTreeShellControl g κ s c₁ cΓ)
      (hSelf : Real.sqrt (1 / 2 : ℝ) + Real.sqrt cΓ / ρ ≤ 4 / 5)
      (hBranch : Real.sqrt (1 / 2 : ℝ) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
      (V : JetKernel p) (hV : V.FiniteAt κ ρ s)
      (hSmall : c₁ / cΓ * (V.normAt κ ρ s).toReal ≤ 1 / 2)
      {d : ℝ} (hd : 0 ≤ d) (hd₁ : d ≤ 1) (hOrd : (V.normAt κ ρ s).toReal ≤ A * d)
      (D : AdaptedInfraredCutoffData) (hScale : infraredScale D.shell 0 = s / 2)
      (U Q : SourceRGRawKernel) (hQ : ∀ n, n ≠ 2 → ∀ α x, Q n α x = 0),
      let mass (K : SourceRGRawKernel) (i : HmsosSampledSourceCoefficient) :=
        hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i * ‖K i.1 i.2.1 i.2.2‖
      Summable (mass (sourceRGRawSub U Q)) →
      (∑' i, mass (sourceRGRawSub U Q) i) ≤ B * d →
      Summable (mass U) → (∑' i, mass U i) ≤ I →
      Nonempty (HmsosSampledOneSourceInitialAt D κ ρ C d
        (sourceRGRawAdd U (sourceRGRawMarkedContraction g V.value U))) := by
  obtain ⟨L, hL, hUnary⟩ := sourceRGRawNormalizedSelf_weightedMass_le_of_discMass hκ
  obtain ⟨J, hJ, hBranching⟩ := sourceRGRawPositiveBranching_weightedMass_le_of_discMass hκ
  let factor := s / 2 * (1 + 8 / κ ^ 2)
  let S := 2 * L * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ)^2
  let P := J * (2 * (c₁ / cΓ) * A * (s * I))
  let C := max 1 (max (factor * (4 * (I + B))) (factor * (4 * B) + (S * (s * B) + P)))
  refine ⟨C, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro p g G hSelf hBranch V hV hSmall d hd hd₁ hOrd D hScale U Q hQ mass hDiff hDiffb hU hUb
  let E := sourceRGRawSub U Q
  have hw (i : HmsosSampledSourceCoefficient) : 0 ≤ hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i := by
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    positivity
  have hQle (i : HmsosSampledSourceCoefficient) : mass Q i ≤ mass U i + mass E i := by
    unfold mass
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    have hq : Q i.1 i.2.1 i.2.2 = U i.1 i.2.1 i.2.2 - E i.1 i.2.1 i.2.2 := by
      simp only [E, sourceRGRawSub, sub_sub_cancel]
    nth_rewrite 1 [hq]
    exact norm_sub_le _ _
  have hQsum := (hU.add hDiff).of_nonneg_of_le (fun i => mul_nonneg (hw i) (norm_nonneg _)) hQle
  have hQb : (∑' i, mass Q i) ≤ I + B := by
    have h := hQsum.tsum_le_tsum hQle (hU.add hDiff)
    rw [hU.tsum_add hDiff] at h
    exact h.trans (add_le_add hUb (hDiffb.trans (mul_le_of_le_one_right hB hd₁)))
  have hHalf (i : HmsosSampledSourceCoefficient) :
      hmsosSampledSourceDiscWeight (2 * κ) ρ (s / 2) 0 i ≤
        4 * hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i := by
    simpa using hmsosSampledSourceDiscWeight_normalized_half_le
      (show 0 ≤ 2 * κ by positivity) hρ.le hs 0 (1 : ℂ) (by norm_num) i
  obtain ⟨hEHalf, hEHalfb⟩ := seedDiscMass_compare hρ.le (half_pos hs) E hHalf hDiff
  obtain ⟨hQHalf, hQHalfb⟩ := seedDiscMass_compare hρ.le (half_pos hs) Q hHalf hQsum
  have hWeak (i : HmsosSampledSourceCoefficient) :
      hmsosSampledSourceDiscWeight κ ρ s 0 i ≤
        1 * hmsosSampledSourceDiscWeight (2 * κ) ρ s 0 i := by
    rw [one_mul]
    unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
    gcongr
    linarith
  obtain ⟨hEWeak, hEWeakb⟩ := seedDiscMass_compare hρ.le hs E hWeak hDiff
  obtain ⟨hUWeak, hUWeakb⟩ := seedDiscMass_compare hρ.le hs U hWeak hU
  simp only [one_mul] at hEWeakb hUWeakb
  obtain ⟨hS, hSb⟩ := hUnary G hρ 1 (by simpa using hSelf) E hEWeak
  obtain ⟨hP, hPb⟩ := hBranching G hρ 1 (by simpa using hBranch) V hV hSmall U hUWeak
  let X := sourceRGRawNormalizedSelf g 1 E
  let Y := sourceRGRawNormalize 1 (sourceRGRawPositiveBranching g V.value U)
  let Z := sourceRGRawAdd X Y
  let w := sourceRGRawAnchoredRemainderWeight 0 κ ρ (s / 2)
  let m (K : SourceRGRawKernel) (i : SourceRGRawSourceIndex) :=
    w i * ‖K (2 * i.1 + 2) i.2.1 i.2.2‖
  have hw' (i : SourceRGRawSourceIndex) : 0 ≤ w i := by
    unfold w sourceRGRawAnchoredRemainderWeight sourceRGRawRemainderWeight
      sourceRGRawSourceWeight jetPositionWeight
    split <;> positivity
  have hZle (i : SourceRGRawSourceIndex) : m Z i ≤ m X i + m Y i := by
    simp only [m, Z, sourceRGRawAdd, ← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hw' i)
  have hZ := (hS.add hP).of_nonneg_of_le (fun i => mul_nonneg (hw' i) (norm_nonneg _)) hZle
  have hZb : (∑' i, m Z i) ≤ (S * (s * B) + P) * d := by
    have hz := (hZ.tsum_le_tsum hZle (hS.add hP)).trans_eq (hS.tsum_add hP)
    have hSelfBound : (∑' i, m X i) ≤ S * (s * B) * d := by
      refine hSb.trans ?_
      rw [show S * (s * B) * d = S * (s * (B * d)) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hEWeakb.trans hDiffb) hs.le)
        (by positivity [jetKernelOneStepSelfConstant_nonneg])
    have hBranchBound : (∑' i, m Y i) ≤ P * d := by
      refine hPb.trans ?_
      calc
        _ ≤ J * (2 * (c₁ / cΓ * (A * d)) * (s * I)) := by
          apply mul_le_mul_of_nonneg_left _ hJ.le
          have hFactor := mul_le_mul_of_nonneg_left hOrd (div_nonneg hc₁.le hcΓ.le)
          have hMass := mul_le_mul_of_nonneg_left (hUWeakb.trans hUb) hs.le
          refine mul_le_mul (mul_le_mul_of_nonneg_left hFactor (by norm_num)) hMass ?_ (by positivity)
          exact mul_nonneg hs.le (tsum_nonneg fun i => by
            unfold hmsosSampledSourceDiscWeight sourceAnchoredAreaWeight jetPositionWeight
            positivity)
        _ = P * d := by unfold P; ring
    exact hz.trans ((add_le_add hSelfBound hBranchBound).trans_eq (by ring))
  have hEPrice : (∑' i : HmsosSampledSourceCoefficient,
      hmsosSampledSourceDiscWeight (2 * κ) ρ (s / 2) 0 i * ‖E i.1 i.2.1 i.2.2‖) ≤ (4 * B) * d := by
    exact hEHalfb.trans ((mul_le_mul_of_nonneg_left hDiffb (by norm_num)).trans_eq (by ring))
  obtain ⟨v, hv, hvb⟩ := seedRemainderState_add_correction hκ hρ.le (half_pos hs)
    E Z hEHalf hEPrice hZ hZb
  obtain ⟨q, hq, hqb⟩ := sourceRGRawRemainderState_of_discMass hκ hρ.le (half_pos hs) Q hQHalf
  have hBareBound : ‖q‖ ≤ C := by
    exact hqb.trans ((mul_le_mul_of_nonneg_left
      (hQHalfb.trans (mul_le_mul_of_nonneg_left hQb (by norm_num)))
      (by positivity)).trans ((le_max_left ..).trans (le_max_right ..)))
  refine ⟨⟨Q, q, q + v, ?_, hQ, hBareBound, ?_, ?_⟩⟩
  · simpa only [hScale] using hq
  · intro i
    rw [hScale]
    change q i + v i = _
    rw [hq, hv, ← mul_add]
    apply congrArg (fun z : ℂ => (w i : ℂ) * z)
    have hSplit := congrFun (congrFun (congrFun
      (sourceRGRawNormalizedMarkedContraction_split g (1 : ℂ) V.value U) (2 * i.1 + 2))
      i.2.1) i.2.2
    simp only [sourceRGRawNormalize, inv_one, one_pow, one_mul, sourceRGRawAdd] at hSplit
    have hPositive : 0 < 2 * i.1 + 2 := by omega
    simp only [sourceRGRawAdd, hSplit]
    simp only [Z, X, Y, E, sourceRGRawSub, sourceRGRawAdd,
      sourceRGRawNormalizedSelf_sub_quadratic g 1 U Q hQ hPositive,
      sourceRGRawNormalize, inv_one, one_pow, one_mul]
    ring
  · rw [add_sub_cancel_left]
    exact hvb.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hd)

end TiltedIsing.Impl.RG
