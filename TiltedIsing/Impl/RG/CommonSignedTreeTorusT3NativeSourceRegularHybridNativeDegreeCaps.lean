-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybridNativeDegreeTail
public import TiltedIsing.Impl.RG.CriticalFlowNativeRunningVacuumSeries
import TiltedIsing.Impl.RG.CoefficientRgSourceRunningFixedMarkVacuumMass
import TiltedIsing.Impl.RG.CoefficientRgSourceResponse
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceUVTaylorRowsAllSupports
import Mathlib.Tactic

/-! # The premises of the native degree tail, natively

The native degree tail `nativeVacuumDegreeTail_le` and its winding form
`nativeVacuumDegreeWinding_le` take the `(5/4)`-boosted degree caps (`hDegree`, `hCap`, `hFix`),
the marked smallness `hMarkSmall`, the input analyticity `hInput` and the disc analyticity
`hDisc` as premises. Here they are produced from the conclusion of the native all-scales word
budget (`runningSourceFieldDifference_allScales_of_seed_and_shellBudgets`: the series of `δ_j` on
`radius E` and `(∑' word_j) · R^m ≤ growth^j · B₀`), exactly as the canonical
`planarVacuumDegreeTail_uniform`
produces them from its certificate:

* the degree caps by `runningVacuum_degreeCap_of_wordBound` (native counterpart of
  `sourceRGFixedMarkVacuum_degreeCap_of_wordBound`) and the boosted cap sum (local copy of the
  private canonical `certifiedVacuum_boostedDegreeCap`; needs `20 √Cgram ≤ ρ`);
* the damping `s_j growth^j ≤ dStar · 2^(-3j/4)` for `growth ≤ 2^(1/4)` (local copy of the
  private canonical `certifiedVacuum_scale_mul_growth_le`, with `dmax = dStar`);
* `hMarkSmall` from `2 (Cpoint/Cgram) dStar B₀ ≤ 1/4` (canonical `wideMarkedCap`).

Also: every shell before a shell through the stop is through the stop
(`stop_of_le`), the monotonicity used by the consumers of the hybrid identity.
-/

public section

namespace TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

open Classical Lozenge Transfer
open scoped ENNReal NNReal

variable {F : Weak51.Family} {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange}
variable {hx : (x, y) ∈ F.K} {w : LiquidHoneycombWeights} {d : ℝ}

/-- The infrared scales decrease: `s_j ≤ s_k` for `k ≤ j`. -/
theorem infraredScale_le_of_le (D : InfraredShellData) {k j : ℕ} (hkj : k ≤ j) :
    infraredScale D j ≤ infraredScale D k := by
  induction j, hkj using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    have hs : 0 < infraredScale D n := div_pos D.dStar.property (by positivity)
    rw [infraredScale_succ]
    linarith

/-- **Shells before the stop.** If shell `j` is through the stop `lo ≤ N s_j`, so is every
shell `k ≤ j`. -/
theorem stop_of_le (D : InfraredShellData) {N lo : ℝ} (hN : 0 ≤ N) {k j : ℕ} (hkj : k ≤ j)
    (h : lo ≤ N * infraredScale D j) : lo ≤ N * infraredScale D k :=
  h.trans (mul_le_mul_of_nonneg_left (infraredScale_le_of_le D hkj) hN)

/-- Local copy of the private canonical `certifiedVacuum_boostedDegreeCap`. -/
theorem nativeVacuum_boostedDegreeCap
    {s ρ G M : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hG : 0 ≤ G)
    (hDegree : 20 * Real.sqrt G ≤ ρ) (hM : 0 ≤ M) :
    let row (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (G * s)) ^ (n + 2) *
      (s * M / (ρ * Real.sqrt s) ^ (n + 2))
    Summable row ∧ ∑' n, row n ≤ s * M := by
  intro row
  let C := (5 / 4 : ℝ) ^ 2 * G
  have hC : 0 ≤ C := mul_nonneg (sq_nonneg _) hG
  have hCSqrt : Real.sqrt C = (5 / 4 : ℝ) * Real.sqrt G := by
    unfold C
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hCSqrt' : Real.sqrt (C * s) = (5 / 4 : ℝ) * Real.sqrt (G * s) := by
    unfold C
    rw [mul_assoc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have h := sourceRGFixedMarkVacuum_degreeCap_sum hs hρ hC
    (show 16 * Real.sqrt C ≤ ρ by rw [hCSqrt, ← mul_assoc]; norm_num; exact hDegree) hM
  simpa only [row, hCSqrt', mul_assoc] using h

/-- Local copy of the private canonical `certifiedVacuum_scale_mul_growth_le`, with `dmax = dStar`: for
`growth ≤ 2^(1/4)`, `s_j · growth^j ≤ dStar · 2^(-3j/4)`. -/
theorem nativeVacuum_scale_mul_growth_le (D : InfraredShellData) {growth : ℝ}
    (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ)) (j : ℕ) :
    infraredScale D j * growth ^ j ≤ D.dStar.val * dyadicWeight (3 / 4) j := by
  have hRate : growth / 2 ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) := by
    refine (div_le_div_of_nonneg_right hg' zero_le_two).trans_eq ?_
    rw [show (-(3 / 4 : ℝ)) = (1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub (by norm_num),
      Real.rpow_one]
  rw [dyadicWeight_eq_rpow,
    show -((3 / 4 : ℝ) * (j : ℝ)) = -(3 : ℝ) * j / 4 by ring,
    two_rpow_neg_three_mul_div_four_eq]
  calc
    _ = D.dStar.val * (growth / 2) ^ j := by unfold infraredScale; rw [div_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hRate j)
      D.dStar.property.le

/-- The dyadic weight `2^(-3j/4)` is at most one. -/
theorem dyadicWeight_three_quarters_le_one (j : ℕ) : dyadicWeight (3 / 4) j ≤ 1 := by
  rw [dyadicWeight_eq_rpow]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num)
    (neg_nonpos.mpr (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))

/-- **Native boosted degree caps.** From the native word budget at shell `j`
(`(∑' word_j) · R^m ≤ Bj` for every nonempty tuple) and `20 √Cgram ≤ ρ`: the fixed-mark budget
`hFix`, the caps `hCap` and the `(5/4)`-boosted degree sums `hDegree` of the native degree tail,
with `Cmark = s_j · Bj` and tail ratio `R⁻¹`. Port of the corresponding block of
`planarVacuumDegreeTail_uniform`. -/
theorem nativeVacuumDegreeCaps_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    {κ ρ Cgram R Bj : ℝ} (hρ : 0 < ρ) (hCg : 0 ≤ Cgram) (hR : 0 < R) (hBj : 0 ≤ Bj)
    (hDeg : 20 * Real.sqrt Cgram ≤ ρ)
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ Bj) :
    let s := infraredScale T.native.shell j
    let Bfix (f l : ℕ) (e : Fin l → CoefficientRgEdge) :=
      if l = 0 then 0 else
        (∑' z, T.runningSourceFixedRow j κ (n := f) (fun _ => True) e z) / (f.factorial : ℝ)
    let B (f l : ℕ) := s * (Bj * R⁻¹ ^ l) / (ρ * Real.sqrt s) ^ f
    (∀ f l, 0 ≤ B f l) ∧ T.RunningVacuumFixedMarkBudget j κ Bfix ∧
      (∀ (f l : ℕ) (e : Fin l → CoefficientRgEdge), 2 ≤ f → Bfix f l e ≤ B f l) ∧
      ∀ l : ℕ, l ≠ 0 →
        let a (n : ℕ) := ((8 * (5 / 4 : ℝ)) * Real.sqrt (Cgram * s)) ^ (n + 2) * B (n + 2) l
        Summable a ∧ ∑' n, a n ≤ (s * Bj) * R⁻¹ ^ l := by
  intro s Bfix B
  have hs : 0 < s := div_pos T.native.shell.dStar.property (by positivity)
  let b (l : ℕ) := Bj * R⁻¹ ^ l
  have hb (l : ℕ) : 0 ≤ b l := by dsimp only [b]; positivity
  have hBnn (f l : ℕ) : 0 ≤ B f l :=
    div_nonneg (mul_nonneg hs.le (hb l)) (pow_nonneg (mul_nonneg hρ.le (Real.sqrt_nonneg _)) _)
  have hW {l : ℕ} (hl : l ≠ 0) (e : Fin l → CoefficientRgEdge) :
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) ≤ b l := by
    have hh := hWord hl e
    refine ⟨hh.1, ((le_div_iff₀ (pow_pos hR l)).mpr hh.2).trans_eq ?_⟩
    dsimp only [b]
    rw [div_eq_mul_inv, inv_pow]
  obtain ⟨hBudget, hCaps⟩ := T.runningVacuum_degreeCap_of_wordBound j κ hρ (fun l _ => b l)
    (fun hl e => hW hl e)
  refine ⟨hBnn, hBudget, ?_, ?_⟩
  · intro f l e hf
    by_cases hl : l = 0
    · simpa only [Bfix, hl, ite_true] using hBnn f 0
    · exact hCaps f l e hf hl
  · intro l _ a
    have h := nativeVacuum_boostedDegreeCap hs hρ hCg hDeg (hb l)
    exact ⟨h.1, h.2.trans_eq (by dsimp only [b]; ring)⟩

/-- **Native marked smallness and damping.** With the native word budget
`Bj = growth^j · B₀`, `growth ≤ 2^(1/4)` and `2 (Cpoint/Cgram) · dStar · B₀ ≤ 1/4`, the mark
constant `Cmark = s_j · growth^j · B₀` is damped, `Cmark ≤ dStar · B₀ · 2^(-3j/4)`, and satisfies
`hMarkSmall`. Canonical source: `certifiedVacuum_scale_mul_growth_le` and `wideMarkedCap`. -/
theorem nativeVacuumMark_damped_and_small (D : InfraredShellData) (j : ℕ)
    {growth B₀ Cpoint Cgram : ℝ} (hg : 0 ≤ growth) (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hB₀ : 0 ≤ B₀) (hp : 0 ≤ Cpoint / Cgram)
    (hCap : 2 * (Cpoint / Cgram) * (D.dStar.val * B₀) ≤ 1 / 4) :
    infraredScale D j * (growth ^ j * B₀) ≤ (D.dStar.val * B₀) * dyadicWeight (3 / 4) j ∧
      2 * (Cpoint / Cgram) * (infraredScale D j * (growth ^ j * B₀)) ≤ 1 / 4 := by
  have hDamp := nativeVacuum_scale_mul_growth_le D hg hg' j
  have hCM : infraredScale D j * (growth ^ j * B₀) ≤ (D.dStar.val * B₀) * dyadicWeight (3 / 4) j :=
    calc
      _ = (infraredScale D j * growth ^ j) * B₀ := by ring
      _ ≤ (D.dStar.val * dyadicWeight (3 / 4) j) * B₀ := mul_le_mul_of_nonneg_right hDamp hB₀
      _ = _ := by ring
  refine ⟨hCM, ?_⟩
  have hdB : 0 ≤ D.dStar.val * B₀ := mul_nonneg D.dStar.property.le hB₀
  have hc := hCM.trans (mul_le_of_le_one_right hdB (dyadicWeight_three_quarters_le_one j))
  have hc' := mul_le_mul_of_nonneg_left hc (mul_nonneg zero_le_two hp)
  linarith

/-- The input analyticity `hInput` of the degree tail from the power series of the native field
difference (the `series j` conclusion of the native all-scales word budget). -/
theorem runningSourceInput_analyticAt_of_series (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (radius : Finset CoefficientRgEdge → NNReal)
    (hSeries : ∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
          j t n α x) p 0 (radius E)) :
    ∀ E n α x, AnalyticAt ℂ (fun A => T.runningSourceInput j E A n α x) 0 := by
  intro E n α x
  obtain ⟨p, hp⟩ := hSeries E n α x
  have h := (analyticAt_const (v := (sourceRGSourceFreeInput T.native T.shells T.prescription
    T.compensated j).value n α x)).add hp.analyticAt
  exact h.congr (Filter.Eventually.of_forall fun A => by
    simp only [runningSourceInput, sourceRGRawAdd, Pi.add_apply])

/-- The disc analyticity `hDisc` of the degree tail on `Metric.ball 0 (radius E)`, from the same
power series. -/
theorem fieldDifference_analyticOnNhd_of_series (T : Packet8NativeTrajectoryAt hb hx w d)
    (j : ℕ) (E : Finset CoefficientRgEdge) (radius : NNReal)
    (hSeries : ∀ n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
          j t n α x) p 0 radius) :
    ∀ n α x, AnalyticOnNhd ℂ (fun A : CoefficientRgFiniteSource E =>
      sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
        j A n α x) (Metric.ball 0 (radius : ℝ)) := by
  intro n α x A hA
  obtain ⟨p, hp⟩ := hSeries n α x
  apply hp.analyticAt_of_mem
  rw [Metric.eball_coe]
  exact hA

/-- **Native degree tail from the word budget.** The native degree tail with every premise of
the degree side supplied natively from the word budget at shell `j`
(`(∑' word_j) · R^m ≤ growth^j · B₀`), `growth ≤ 2^(1/4)`, `20 √Cgram ≤ ρ`,
`2 (Cpoint/Cgram) dStar B₀ ≤ 1/4` and the series of `δ_j` on `radius`: the omitted degrees above
`2n` have absolute tail `(4/5)^(2n+1) · 4 dStar B₀ 2^(-3j/4) / gap`, `gap = 1 - 2R⁻¹|E|·radius E`.
The remaining premises (`G`, `hpoint`, `hU`, `hOrdSmall`, `hMarkedNorm`) are those of the shell
control and the ordinary input, as in `nativeVacuumAnalyticMass_of_fixedMarkBudgets`. -/
theorem nativeVacuumDegreeTail_of_wordBudget (T : Packet8NativeTrajectoryAt hb hx w d) (j : ℕ)
    (σ : NNReal) (hσ : 0 < σ)
    (hMarkedNorm : firstBulkSourceMarkedNorm T.bulk T.spatialWeight T.fieldWeight σ < ⊤)
    {κ ρ Cint Cgram Cpoint : ℝ} (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hCpoint : 0 ≤ Cpoint)
    (G : JetKernelTreeShellControl (sourceRGPairing T.native T.shells j) κ
      (infraredScale T.native.shell j) Cint Cgram)
    (hpoint : ∀ l b : JetLeg × (ℤ × ℤ),
      ‖(sourceRGPairing T.native T.shells j).value l b‖ *
        jetKernelOneStepLineWeight κ (infraredScale T.native.shell j) (l.2 - b.2) ≤
        Cpoint * (infraredScale T.native.shell j) ^ (1 + (l.1.2.order + b.1.2.order)))
    (hU : (sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).FiniteAt κ ρ
      (infraredScale T.native.shell j))
    (hOrdSmall : (Cint / Cgram) *
      ((sourceRGSourceFreeInput T.native T.shells T.prescription T.compensated j).normAt κ ρ
        (infraredScale T.native.shell j)).toReal ≤ 1 / 4)
    (hDeg : 20 * Real.sqrt Cgram ≤ ρ)
    {R B₀ growth : ℝ} (hR : 0 < R) (hB₀ : 0 ≤ B₀) (hg : 0 ≤ growth)
    (hg' : growth ≤ (2 : ℝ) ^ (1 / 4 : ℝ))
    (hCapSmall : 2 * (Cpoint / Cgram) * (T.native.shell.dStar.val * B₀) ≤ 1 / 4)
    (radius : Finset CoefficientRgEdge → NNReal)
    (hSeries : ∀ (E : Finset CoefficientRgEdge) n α x, ∃ p, HasFPowerSeriesOnBall (𝕜 := ℂ)
      (fun t : CoefficientRgFiniteSource E =>
        sourceRGSourceFieldDifference T.native T.shells T.prescription T.compensated T.sourceField
          j t n α x) p 0 (radius E))
    (hWord : ∀ {m : ℕ}, m ≠ 0 → ∀ e : Fin m → CoefficientRgEdge,
      Summable (T.runningSourceWordRow j κ ρ e) ∧
        (∑' z, T.runningSourceWordRow j κ ρ e z) * R ^ m ≤ growth ^ j * B₀)
    (E : Finset CoefficientRgEdge) (hRad : 0 < (radius E : ℝ))
    (hPacked : (2 * R⁻¹) * (E.card : ℝ) * (radius E : ℝ) < 1)
    (n : ℕ) (a : CoefficientRgFiniteSource E) (ha : ‖a‖ < (radius E : ℝ)) :
    let f (u : SourceRGRunningVacuumIndex) :=
      if ∃ i, 2 * n < u.2.1.degree i + 2 then
        sourceRGRunningVacuumTerm T.native T.shells T.prescription T.compensated T.sourceField
          j a u
      else 0
    let order (r : ℕ) := ∑' u, f ⟨r, u⟩
    let tail := ((4 / 5 : ℝ) ^ (2 * n + 1) *
      (4 * ((T.native.shell.dStar.val * B₀) * dyadicWeight (3 / 4) j))) /
        (1 - (2 * R⁻¹) * (E.card : ℝ) * (radius E : ℝ))
    (Summable fun u => ‖f u‖) ∧ (∑' u, ‖f u‖) ≤ tail ∧
      ∀ Rmax : ℕ, (∑ r ∈ Finset.range Rmax, ‖order r‖) ≤ tail := by
  intro f order tail
  have hCg : 0 < Cgram := G.gram_pos
  obtain ⟨hBnn, hFix, hCap, hDegree⟩ :=
    T.nativeVacuumDegreeCaps_of_wordBudget j hρ hCg.le hR (by positivity) hDeg hWord
  obtain ⟨hCM, hMarkSmall⟩ := nativeVacuumMark_damped_and_small T.native.shell j hg hg' hB₀
    (div_nonneg hCpoint hCg.le) hCapSmall
  have hs : 0 < infraredScale T.native.shell j := div_pos T.native.shell.dStar.property
    (by positivity)
  have hOrdinary : (4 * (5 / 4 : ℝ)) * Real.sqrt Cgram ≤ ρ := by
    linarith [Real.sqrt_nonneg Cgram]
  have hT := T.nativeVacuumDegreeTail_le j σ hσ hMarkedNorm hκ hρ hCpoint G hpoint hU _
    (fun f l => hBnn f l) _ hOrdinary
    (show 0 ≤ infraredScale T.native.shell j * (growth ^ j * B₀) by positivity)
    (inv_nonneg.mpr hR.le) hOrdSmall hMarkSmall hDegree hCap
    (T.runningSourceInput_analyticAt_of_series j radius hSeries) hFix E hRad hPacked
    (T.fieldDifference_analyticOnNhd_of_series j E (radius E) (hSeries E)) n a ha
  have hgap : 0 < 1 - (2 * R⁻¹) * (E.card : ℝ) * (radius E : ℝ) := by linarith
  have hmono : ((4 / 5 : ℝ) ^ (2 * n + 1) *
      (4 * (infraredScale T.native.shell j * (growth ^ j * B₀)))) /
        (1 - (2 * R⁻¹) * (E.card : ℝ) * (radius E : ℝ)) ≤ tail := by
    apply div_le_div_of_nonneg_right _ hgap.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  exact ⟨hT.1, hT.2.1.trans hmono, fun Rmax => (hT.2.2 Rmax).trans hmono⟩

/-- **The geometric-seed reserve is satisfiable after `ρ`.** The geometric-seed word budget
`runningSourceFieldDifference_allScales_of_geometricSeed_and_sampledCaps` needs
`reserve = 2ρ √(s₀) / min 1 fw < 1` and `s₀ ≤ 1`, with `s₀ = dStar = T.scale / 2` and
`fw = 16 / degree > 16` (so `min 1 fw = 1`). Both hold for every native trajectory whose 
scale is at most `min 2 (1 / (4 ρ²))`, a cap depending on `ρ` only; the 
`generalFamilyVacuumPacketOneMember_of_externalInputs` accepts every positive scale cap after the
degree parameter. -/
theorem geometricSeedReserve_of_scale_le {ρ : ℝ} (hρ : 0 < ρ)
    (T : Packet8NativeTrajectoryAt hb hx w d)
    (hcap : T.scale.val ≤ min 2 (1 / (4 * ρ ^ 2))) :
    infraredScale T.native.shell 0 ≤ 1 ∧
      2 * ρ * Real.sqrt (infraredScale T.native.shell 0) / min 1 T.fieldWeight.val < 1 := by
  have hs0 : infraredScale T.native.shell 0 = T.scale.val / 2 := by
    rw [← T.native_shell_dStar]
    simp [infraredScale]
  have hfw : min 1 T.fieldWeight.val = 1 := by
    apply min_eq_left
    change (1 : ℝ) ≤ 16 / T.degree.val
    rw [le_div_iff₀ T.degree.property.1]
    linarith [T.degree.property.2]
  have hpos := T.scale.property
  have h2 := (hcap.trans (min_le_left _ _))
  have h4 := (hcap.trans (min_le_right _ _))
  rw [hs0, hfw, div_one]
  refine ⟨by linarith, ?_⟩
  have hx : 0 ≤ T.scale.val / 2 := by positivity
  have hsq := Real.sq_sqrt hx
  have hρ2 : 4 * ρ ^ 2 * T.scale.val ≤ 1 := by
    have h4' : T.scale.val ≤ 1 / (4 * ρ ^ 2) := h4
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * ρ ^ 2)] at h4'
    linarith
  by_contra hcon
  push Not at hcon
  nlinarith [Real.sqrt_nonneg (T.scale.val / 2)]

end TiltedIsing.Impl.RG.Packet8NativeTrajectoryAt

