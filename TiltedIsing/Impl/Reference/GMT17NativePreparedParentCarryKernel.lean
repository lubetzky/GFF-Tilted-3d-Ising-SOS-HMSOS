-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePreparedParentCarryRows
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryJets
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # The positive-shell carry as a sampled four-leg row -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17NativeShell

open TiltedIsing.Impl.RG MeasureTheory GMT17Printed GMT17Native

/-- Sample a real offset at the original cell lattice. The Fourier
series below attaches its test field to the site `-x`. -/
noncomputable def preparedParentCarryRow (d : ℝ) (v : ℂ) (x : ℤ × ℤ) : ℂ :=
  sourceShellJetInterpolation (jetCircularSamplingCutoff d) 0 0 (jetShellSite x + v)

/-- The constant white-site offset in cell coordinates. -/
noncomputable def preparedParentCarryWhiteOffset : ℂ := ⟨-1 / 2, -1 / 2⟩

/-- The spatial carry row with the two black fields at the anchor and
the two white fields at the sites indexed by the pair. -/
noncomputable def preparedParentCarryPairRow (d : ℝ) (w : ℂ) (xy : (ℤ × ℤ) × (ℤ × ℤ)) : ℂ :=
  (w / 2) *
    (preparedParentCarryRow d preparedParentCarryWhiteOffset xy.1 *
        preparedParentCarryRow d preparedParentCarryWhiteOffset xy.2 -
      preparedParentCarryRow d 0 xy.1 * preparedParentCarryRow d 0 xy.2)

private theorem carryRow_value (d : ℝ) (v : ℂ) (x : ℤ × ℤ) :
    preparedParentCarryRow d v x =
      shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
        ((v.re, v.im) - rgIntegerDisplacement (-x)) := by
  change shellInverseFourierInterpolation (jetCircularSamplingCutoff d)
    ((jetShellSite x + v).re, (jetShellSite x + v).im) = _
  rw [show ((jetShellSite x + v).re, (jetShellSite x + v).im) =
    (v.re, v.im) - rgIntegerDisplacement (-x) by
    ext <;> simp [jetShellSite, rgIntegerDisplacement] <;> ring]

private theorem carryRow_planeWave {d : ℝ} (hd : 0 < d) (hπ : 2 * d < Real.pi)
    (α : Fin 4) (q : Momentum) (hq : momentumNorm q ≤ d) (v : ℂ) :
    HasSum (fun x : ℤ × ℤ => preparedParentCarryRow d v x *
      Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q
        (rgIntegerDisplacement (-x)) : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q (v.re, v.im) : ℝ) : ℂ))) := by
  let p : ℂ := ⟨q.1, q.2⟩
  have hp : ‖p‖ ≤ d := by
    rw [← jetKernelOneStep_momentumNorm p]
    exact hq
  let φ := JetLowFunction.planeWave d α p hp
  have hf (z : ℂ) : φ.value z =
      Complex.exp (Complex.I * ((jetLabelSign α * momentumPairing q (z.re, z.im) : ℝ) : ℂ)) := by
    rw [φ.value_eq_integral_phase]
    simp [φ, p, JetLowFunction.planeWave, Complex.inner, momentumPairing,
      Complex.mul_re, mul_comm]
  have hs := φ.jet_sampling_circularRadius hd le_rfl hπ JetMultiIndex.zero v
  simp only [φ.jet_zero, hf] at hs
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := (finTwoArrowEquiv ℤ).trans (Equiv.neg _)
  apply e.hasSum_iff.mp
  refine hs.congr_fun fun y => ?_
  have he : -(e y) = (y 0, y 1) := by simp [e, finTwoArrowEquiv]
  simp only [Function.comp_apply, carryRow_value, he, rgIntegerDisplacement]

private theorem carryRow_weighted_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ), 0 < d → d ≤ Real.pi / 2 →
      let A := preparedParentCarryRow d preparedParentCarryWhiteOffset
      let B := preparedParentCarryRow d 0
      let W := fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (d * momentumNorm (x.1, x.2)))
      (Summable fun x => W x * ‖A x‖) ∧ (Summable fun x => W x * ‖B x‖) ∧
      (Summable fun x => W x * ‖A x - B x‖) ∧
      (∑' x, W x * ‖A x‖) ≤ C ∧ (∑' x, W x * ‖B x‖) ≤ C ∧
      (∑' x, W x * ‖A x - B x‖) ≤ C * d := by
  obtain ⟨B₀, c₀, hB₀, hc₀, hzero⟩ := jetCircularSampling_realOffset_bound
  obtain ⟨B₁, c₁, hB₁, hc₁, hdiff⟩ := preparedParentCarry_shiftedRow_bound
  let c := min c₀ c₁
  have hc : 0 < c := lt_min hc₀ hc₁
  let v := preparedParentCarryWhiteOffset
  let T := B₁ * ‖v‖ * Real.exp (c₁ * Real.sqrt (Real.pi / 2 * ‖v‖))
  have hT : 0 ≤ T := by unfold T; positivity
  refine ⟨B₀ + T * (Real.pi / 2 + 1), c, by positivity, hc, ?_⟩
  intro d hd hπ A B W
  have hB := hzero d hd hπ (c / 2) (by have := min_le_left c₀ c₁; linarith) 0
  have hBs : Summable (fun x => W x * ‖B x‖) := by
    convert hB.1 using 1
    funext x
    dsimp only [B]
    rw [carryRow_value, show -(x : ℤ × ℤ) = (-x.1, -x.2) from rfl]
    simp [W, rgIntegerDisplacement, mul_comm]
  have hBd : (∑' x, W x * ‖B x‖) ≤ B₀ := by
    convert hB.2 using 1
    refine tsum_congr fun x => ?_
    dsimp only [B]
    rw [carryRow_value, show -(x : ℤ × ℤ) = (-x.1, -x.2) from rfl]
    simp [W, rgIntegerDisplacement, mul_comm]
  have hAB := hdiff d hd hπ v
  let U := fun x : ℤ × ℤ => Real.exp ((c₁ / 2) * Real.sqrt (d * momentumNorm (x.1, x.2)))
  have hUW (x : ℤ × ℤ) : W x ≤ U x := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hpt (x : ℤ × ℤ) : W x * ‖A x - B x‖ ≤ U x * ‖A x - B x‖ :=
    mul_le_mul_of_nonneg_right (hUW x) (norm_nonneg _)
  have hABs' : Summable fun x => U x * ‖A x - B x‖ := by
    simpa [U, A, B, preparedParentCarryRow, v] using hAB.1
  have hABs := hABs'.of_nonneg_of_le (fun x => by dsimp [W]; positivity) hpt
  have hABd : (∑' x, W x * ‖A x - B x‖) ≤ T * d := by
    refine (hABs.tsum_le_tsum hpt hABs').trans ?_
    calc
      _ ≤ B₁ * d * ‖v‖ * Real.exp (c₁ * Real.sqrt (d * ‖v‖)) := by
        simpa [U, A, B, preparedParentCarryRow, v, infraredWeightedL1] using hAB.2
      _ ≤ B₁ * d * ‖v‖ * Real.exp (c₁ * Real.sqrt (Real.pi / 2 * ‖v‖)) := by
        gcongr
      _ = T * d := by unfold T; ring
  have hApt (x : ℤ × ℤ) : W x * ‖A x‖ ≤ W x * ‖A x - B x‖ + W x * ‖B x‖ := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_le_norm_sub_add _ _) (Real.exp_pos _).le
  have hAs := (hABs.add hBs).of_nonneg_of_le (fun x => by dsimp [W]; positivity) hApt
  refine ⟨hAs, hBs, hABs, ?_, ?_, ?_⟩
  · refine (hAs.tsum_le_tsum hApt (hABs.add hBs)).trans ?_
    rw [hABs.tsum_add hBs]
    linarith [mul_le_mul_of_nonneg_left hπ hT]
  · linarith [show 0 ≤ T * (Real.pi / 2 + 1) by positivity]
  · apply hABd.trans
    apply mul_le_mul_of_nonneg_right _ hd.le
    linarith [show 0 ≤ T * (Real.pi / 2) by positivity]

/-- Sampling the two unchanged words separately would lose the gain.
The product difference above has a single changed row in each term. -/
theorem preparedParentCarryPairRow_weighted_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (d : ℝ), 0 < d → d ≤ Real.pi / 2 → ∀ w : ℂ,
      let W := fun x : ℤ × ℤ => Real.exp ((c / 2) * Real.sqrt
        (d * momentumNorm (x.1, x.2)))
      let mass := fun xy : (ℤ × ℤ) × (ℤ × ℤ) =>
        ‖preparedParentCarryPairRow d w xy‖ * (W xy.1 * W xy.2)
      Summable mass ∧ (∑' xy, mass xy) ≤ C * ‖w‖ * d := by
  obtain ⟨C, c, hC, hc, hb⟩ := carryRow_weighted_bound
  refine ⟨C ^ 2, c, by positivity, hc, ?_⟩
  intro d hd hπ w W mass
  let A := preparedParentCarryRow d preparedParentCarryWhiteOffset
  let B := preparedParentCarryRow d 0
  let Da := fun x => W x * ‖A x - B x‖
  let An := fun x => W x * ‖A x‖
  let Bn := fun x => W x * ‖B x‖
  obtain ⟨hAs, hBs, hDs, hAn, hBn, hDn⟩ := hb d hd hπ
  have hnon (x : ℤ × ℤ) : 0 ≤ W x := (Real.exp_pos _).le
  have ha : Summable fun xy : (ℤ × ℤ) × (ℤ × ℤ) => Da xy.1 * An xy.2 :=
    hDs.mul_of_nonneg hAs (fun x => mul_nonneg (hnon x) (norm_nonneg _))
      (fun x => mul_nonneg (hnon x) (norm_nonneg _))
  have hb : Summable fun xy : (ℤ × ℤ) × (ℤ × ℤ) => Bn xy.1 * Da xy.2 :=
    hBs.mul_of_nonneg hDs (fun x => mul_nonneg (hnon x) (norm_nonneg _))
      (fun x => mul_nonneg (hnon x) (norm_nonneg _))
  let M := fun xy : (ℤ × ℤ) × (ℤ × ℤ) =>
    ‖w / 2‖ * (Da xy.1 * An xy.2 + Bn xy.1 * Da xy.2)
  have hMs : Summable M := (ha.add hb).mul_left _
  have hle (xy : (ℤ × ℤ) × (ℤ × ℤ)) : mass xy ≤ M xy := by
    change ‖w / 2 * (A xy.1 * A xy.2 - B xy.1 * B xy.2)‖ * (W xy.1 * W xy.2) ≤ _
    rw [show A xy.1 * A xy.2 - B xy.1 * B xy.2 =
      (A xy.1 - B xy.1) * A xy.2 + B xy.1 * (A xy.2 - B xy.2) by ring, norm_mul]
    have hu := norm_add_le ((A xy.1 - B xy.1) * A xy.2) (B xy.1 * (A xy.2 - B xy.2))
    simp only [norm_mul] at hu
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
      (mul_nonneg (hnon _) (hnon _))).trans_eq (by dsimp [M, Da, An, Bn]; ring)
  have hs := hMs.of_nonneg_of_le (fun xy => mul_nonneg (norm_nonneg _)
    (mul_nonneg (hnon _) (hnon _))) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hMs).trans ?_⟩
  unfold M
  rw [tsum_mul_left, ha.tsum_add hb, ← hDs.tsum_mul_tsum hAs ha, ← hBs.tsum_mul_tsum hDs hb]
  have hDn' : (∑' x, Da x) ≤ C * d := hDn
  have hAn' : (∑' x, An x) ≤ C := hAn
  have hBn' : (∑' x, Bn x) ≤ C := hBn
  calc
    _ ≤ ‖w / 2‖ * ((C * d) * C + C * (C * d)) := by
      gcongr <;> apply tsum_nonneg <;> intro <;> positivity
    _ = C ^ 2 * ‖w‖ * d := by rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]; ring

/-- The sampled four-leg row gives the exact phase defect on the common
slow plateau. Summability comes from the weighted shifted sampling
rows before any tree pairing is resolved. -/
theorem preparedParentCarryPairRow_hasSum (d : ℝ) (hd : 0 < d) (hπ : 2 * d < Real.pi)
    (w : ℂ) (q : Fin 4 → Momentum) (hq₁ : momentumNorm (q 1) ≤ d)
    (hq₃ : momentumNorm (q 3) ≤ d) :
    HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => preparedParentCarryPairRow d w xy *
      (Complex.exp (Complex.I * ((-momentumPairing (q 1) (rgIntegerDisplacement (-xy.1)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((-momentumPairing (q 3) (rgIntegerDisplacement (-xy.2)) : ℝ) : ℂ))))
      (preparedParentCarryTransport w (preparedParentCarryPhase q)) := by
  classical
  let v := preparedParentCarryWhiteOffset
  let phase := fun p : Momentum => fun x : ℤ × ℤ =>
    Complex.exp (Complex.I * ((-momentumPairing p (rgIntegerDisplacement (-x)) : ℝ) : ℂ))
  let F := fun z : ℂ => fun p : Momentum => fun x => preparedParentCarryRow d z x * phase p x
  obtain ⟨C, c, _, _, hb⟩ := carryRow_weighted_bound
  obtain ⟨hv, hzero, _, _, _, _⟩ := hb d hd (by linarith)
  have hnorm (z : ℂ) (p : Momentum)
      (hs : Summable (fun x : ℤ × ℤ => Real.exp ((c / 2) *
        Real.sqrt (d * momentumNorm (x.1, x.2))) * ‖preparedParentCarryRow d z x‖)) :
      Summable fun x => ‖F z p x‖ := by
    refine hs.of_nonneg_of_le (fun x => norm_nonneg _) fun x => ?_
    simp only [F, phase, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp ?_)
    positivity
  have hnormprod (z : ℂ) (hs : ∀ p, Summable fun x => ‖F z p x‖) :
      Summable (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => F z (q 1) xy.1 * F z (q 3) xy.2) :=
    summable_mul_of_summable_norm (hs _) (hs _)
  have hs₁ (z : ℂ) := carryRow_planeWave hd hπ 1 (q 1) hq₁ z
  have hs₃ (z : ℂ) := carryRow_planeWave hd hπ 3 (q 3) hq₃ z
  have hp (z : ℂ) (hs : ∀ p, Summable fun x => ‖F z p x‖) :
      HasSum (fun xy : (ℤ × ℤ) × (ℤ × ℤ) => F z (q 1) xy.1 * F z (q 3) xy.2)
        (Complex.exp (Complex.I * ((-momentumPairing (q 1) (z.re, z.im) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((-momentumPairing (q 3) (z.re, z.im) : ℝ) : ℂ))) := by
    have h₁ : HasSum (F z (q 1))
        (Complex.exp (Complex.I * ((-momentumPairing (q 1) (z.re, z.im) : ℝ) : ℂ))) := by
      simpa only [F, phase, show jetLabelSign (1 : Fin 4) = -1 by rfl, neg_one_mul] using hs₁ z
    have h₃ : HasSum (F z (q 3))
        (Complex.exp (Complex.I * ((-momentumPairing (q 3) (z.re, z.im) : ℝ) : ℂ))) := by
      simpa only [F, phase, show jetLabelSign (3 : Fin 4) = -1 by rfl, neg_one_mul] using hs₃ z
    rw [← h₁.tsum_eq, ← h₃.tsum_eq, h₁.summable.tsum_mul_tsum h₃.summable (hnormprod z hs)]
    exact (hnormprod z hs).hasSum
  have H := ((hp v (fun p => hnorm v p hv)).sub
    (hp 0 (fun p => hnorm 0 p hzero))).mul_left (w / 2)
  have he (p : Momentum) : -momentumPairing p (v.re, v.im) = (chartCellMomentum p).1 := by
    simp [momentumPairing, v, preparedParentCarryWhiteOffset, chartCellMomentum]
    ring
  have hz (p : Momentum) : momentumPairing p ((0 : ℂ).re, (0 : ℂ).im) = 0 := by
    simp [momentumPairing]
  rw [he, he, hz, hz, neg_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    ← Complex.exp_add] at H
  have ht : Complex.I * ((chartCellMomentum (q 1)).1 : ℂ) +
      Complex.I * ((chartCellMomentum (q 3)).1 : ℂ) =
      (preparedParentCarryPhase q : ℂ) * Complex.I := by
    unfold preparedParentCarryPhase
    push_cast
    ring
  rw [ht] at H
  apply H.congr_fun
  intro xy
  unfold preparedParentCarryPairRow
  dsimp only [F, phase, v]
  ring

end TiltedIsing.Impl.Reference.GMT17NativeShell
