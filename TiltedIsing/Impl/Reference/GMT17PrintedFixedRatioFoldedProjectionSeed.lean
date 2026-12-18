-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedFixedRatioFoldedProjectionNorm
public import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerSeed
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedInputMass
import TiltedIsing.Impl.Reference.GMT17NativeChartSamplerTransport
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingQuadraticMass
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelPreparation
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedTrim
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedSeed
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineJoinedPretrim
import Mathlib.Tactic

/-! # Irrelevant receiving seed of the folded projection mark -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native GMT17NativeShell TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3
open scoped ENNReal

private theorem foldedProjection_hasDerivAt_zero (c v₀ v₁ : ℂ) (a : Fin 2) :
    HasDerivAt (fun t : ℝ => preparedParentFoldedProjectionSymbol c v₀ v₁
      (chartCellMomentum (t • jetMomentumBasis a))) 0 0 := by
  have hSin (u : ℝ) :
      HasDerivAt (fun t : ℝ => ((u * t - Real.sin (u * t) : ℝ) : ℂ)) 0 0 := by
    have hu := (hasDerivAt_id (0 : ℝ)).const_mul u
    have hh := (Real.hasDerivAt_sin (u * 0)).comp 0 hu
    simpa using (hu.sub hh).ofReal_comp
  let X := v₀ + v₁ - Complex.I * c
  let Y := v₀ - v₁
  have h (u v : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp (((u * t : ℝ) : ℂ) * Complex.I) *
        (X * ((u * t - Real.sin (u * t) : ℝ) : ℂ) +
          Y * ((v * t - Real.sin (v * t) : ℝ) : ℂ))) 0 0 := by
    have hE := (((hasDerivAt_id (0 : ℝ)).const_mul u).ofReal_comp.mul_const Complex.I).cexp
    convert hE.mul (((hSin u).const_mul X).add ((hSin v).const_mul Y)) using 1
    · rfl
    · simp
  fin_cases a
  · convert h (1 / 2) (1 / 2) using 1
    funext t
    have he : chartCellMomentum (t • jetMomentumBasis (0 : Fin 2)) =
        ((1 / 2) * t, (1 / 2) * t) := by
      simp [chartCellMomentum, jetMomentumBasis, Prod.smul_def]
      ring
    change preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum (t • jetMomentumBasis 0)) = _
    rw [he]
    rfl
  · convert h (1 / 2) (-1 / 2) using 1
    funext t
    have he : chartCellMomentum (t • jetMomentumBasis (1 : Fin 2)) =
        ((1 / 2) * t, (-1 / 2) * t) := by
      simp [chartCellMomentum, jetMomentumBasis, Prod.smul_def]
      constructor <;> ring
    change preparedParentFoldedProjectionSymbol c v₀ v₁ (chartCellMomentum (t • jetMomentumBasis 1)) = _
    rw [he]
    rfl

/-- The sampled projection mark has zero constant, zero slope, and no
quartic term. These identities hold on the same raw input as the
projected Taylor and sine jets. -/
theorem preparedParentProjectionKernel_localReadout_zero (D : InfraredShellData)
    (l : ℕ) (K : JetKernel chartCellFermi) :
    (preparedParentProjectionKernel D l K).localReadout (infraredScale D l) = ⟨0, 0, 0⟩ := by
  let J := preparedParentProjectionKernel D l K
  let s := infraredScale D l
  let d := chartCellSamplingRadius D l
  have hd : 0 < d := chartCellSamplingRadius_pos D l
  let v := K.localReadout s
  let c (w : Fin 2) := (s : ℂ) * v.nu w
  change J.localReadout s = _
  unfold JetKernel.localReadout
  congr 1
  · funext w
    rw [show (0 : Fin 2 → Momentum) = (fun _ => 0) from rfl,
      preparedParentProjectionKernel_symbol D l K w 0 (by simpa [momentumNorm] using hd.le)]
    simp [preparedParentFoldedProjectionSymbol, chartCellMomentum]
  · funext w a
    have h := foldedProjection_hasDerivAt_zero (c w) (v.slope w 0) (v.slope w 1) a
    refine (h.congr_of_eventuallyEq ?_).deriv
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with r hr
    have hr' : |r| < d := by simpa [Metric.mem_ball, Real.dist_eq] using hr
    have hm : momentumNorm (r • jetMomentumBasis a) = |r| := by
      fin_cases a <;> simp [jetMomentumBasis, momentumNorm, Prod.smul_def, Real.sqrt_sq_eq_abs]
    apply preparedParentProjectionKernel_symbol D l K w
    rw [hm]
    exact hr'.le
  · unfold JetKernel.symbol
    have h4 (a : Fin 4 → JetLeg) (x : Fin 4 → Position) : J.value 4 a x = 0 := by
      dsimp only [J, preparedParentProjectionKernel]
      exact preparedParentQuadraticRow_value_of_ne_two _ 4 (by decide) a x
    simp only [h4, zero_mul, tsum_zero, Finset.sum_const_zero]

/-- The irrelevant representative of the signed change of projection. -/
@[expose] noncomputable def preparedParentProjectionSeed
    (D : InfraredShellData) (l : ℕ) (K : JetKernel chartCellFermi) : JetKernel chartCellFermi :=
  @JetKernel.trim chartCellSampler _ (preparedParentProjectionKernel D l K) D l

/-- The trim keeps all the receiver tests of this mark because its
local readout has already vanished. -/
theorem preparedParentProjectionSeed_lowEquivalent_of_finiteAt (D : InfraredShellData)
    (l : ℕ) (K : JetKernel chartCellFermi) {κ b : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    (hJ : (preparedParentProjectionKernel D l K).FiniteAt κ b (infraredScale D l)) :
    (preparedParentProjectionSeed D l K).LowEquivalent (chartCellSamplingRadius D l)
      (preparedParentProjectionKernel D l K) := by
  have hs : 0 < infraredScale D l := div_pos D.dStar.property (by positivity)
  have h := chartCellTrim_subtraction_lowEquivalent_of_finiteAt D l hJ hκ hb hs
  have hz : JetKernel.localize chartCellFermi (infraredScale D l) ⟨0, 0, 0⟩ = JetKernel.zero chartCellFermi := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.localize, JetKernel.add, JetKernel.finSum, jetLocalQuadratic,
      jetLocalQuartic, JetKernel.onsite, JetKernel.zero]
  rw [preparedParentProjectionKernel_localReadout_zero, hz] at h
  let J := preparedParentProjectionKernel D l K
  have he : J.add ((JetKernel.zero chartCellFermi).smul (-1)) = J := by
    apply JetKernel.ext_value
    funext n a x
    simp [JetKernel.add, JetKernel.smul, JetKernel.zero]
  rw [show _ = _ from he] at h
  exact h

private theorem projectionSeed_degree (D : InfraredShellData) (l : ℕ)
    (K : JetKernel chartCellFermi) (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg)
    (x : Fin n → Position) : (preparedParentProjectionSeed D l K).value n a x = 0 := by
  let J := preparedParentProjectionKernel D l K
  have hJ (n : ℕ) (hn : n ≠ 2) (a : Fin n → JetLeg) (x : Fin n → Position) :
      J.value n a x = 0 := by
    dsimp only [J, preparedParentProjectionKernel]
    exact preparedParentQuadraticRow_value_of_ne_two _ n hn a x
  exact quadraticTrim_support D l J hJ n hn a x

private theorem projectionSeed_mul_bound {A B L b r m : ℝ} {N : ENNReal}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L) (hb : 0 < b)
    (hm : ENNReal.ofReal m ≤ ENNReal.ofReal (L * b⁻¹ ^ 2) * N) :
    ENNReal.ofReal B * ENNReal.ofReal (A * b ^ 2 * r ^ 2 * m) ≤
      ENNReal.ofReal (B * A * L * r ^ 2) * N := by
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ A * b ^ 2 * r ^ 2), ← mul_assoc]
  refine (mul_le_mul_right hm _).trans_eq ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp [hb.ne']

/-- The projection birth on the actual normalized raw input keeps the
squared receiving radius in the joined norm. Its higher-degree
budget is zero before any succeeding contraction. -/
theorem preparedParentProjectionSeed_joinedNormAt_le (D : InfraredShellData) :
    ∃ cap : ℝ, 0 < cap ∧ ∀ κ : ℝ, 0 < κ → κ ≤ cap →
      ∃ A : ℝ, 0 < A ∧ ∀ (b : ℝ), 1 ≤ b → ∀ (j : ℕ), 1 ≤ j →
        ∀ K : JetKernel chartCellFermi,
          let s := infraredScale D j
          let t := infraredScale D (j + 1)
          let N := (wickJoinedReweight K κ s).pretrimNorm κ b s
          let M := preparedParentProjectionSeed D (j + 1) K
          M.IsIrrelevant ∧
            (∀ n, n ≠ 2 → ∀ a x, M.value n a x = 0) ∧
            wickJoinedNormAt M κ b t ≤ ENNReal.ofReal (A * radius (j + 1) ^ 2) * N := by
  obtain ⟨p, A, hp, hA, HP⟩ := preparedParentProjectionKernel_normAt_le D
  obtain ⟨q, hq, HQ⟩ := chartCellSampler_trim_normAt_le
  refine ⟨min (p / Real.sqrt 2) q, lt_min (by positivity) hq, ?_⟩
  intro κ hκ hk
  have hRate : Real.sqrt 2 * κ ≤ p := by
    rw [mul_comm, ← le_div_iff₀ (by positivity : 0 < Real.sqrt 2)]
    exact hk.trans (min_le_left _ _)
  obtain ⟨B, hB, HT⟩ := HQ κ hκ (hk.trans (min_le_right _ _))
  obtain ⟨L, hL, Hread⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨B * A * L, by positivity, ?_⟩
  intro b hb j hj K s t N M
  let J := preparedParentProjectionKernel D (j + 1) K
  have hs : 0 < s := div_pos D.dStar.property (by positivity)
  have ht : 0 < t := div_pos D.dStar.property (by positivity)
  have hDeg : ∀ n, n ≠ 2 → ∀ a x, M.value n a x = 0 := projectionSeed_degree D (j + 1) K
  refine ⟨@JetKernel.trim_isIrrelevant chartCellSampler _ J D (j + 1), hDeg, ?_⟩
  refine (wickJoinedNormAt_le_normAt_of_degree_le_four M κ b t ht.le
    (fun n hn => hDeg n (by omega))).trans ?_
  have hJ := HP (j + 1) (by omega) (Real.sqrt 2 * κ) b (by positivity) hRate K
  have hTrim : M.normAt κ b t ≤ ENNReal.ofReal B * J.normAt (Real.sqrt 2 * κ) b t :=
    HT D j b chartCellFermi J
  refine hTrim.trans ((mul_le_mul_right hJ _).trans ?_)
  have hM : ENNReal.ofReal ((K.localReadout t).magnitude : ℝ) ≤ ENNReal.ofReal (L * b⁻¹ ^ 2) * N := by
    rw [show t = s / 2 from infraredScale_succ D j]
    exact (Hread chartCellFermi K b s hb hs).trans
      (mul_le_mul_right (pretrimNorm_le_joinedReweight K κ b s hκ.le hs.le) _)
  exact projectionSeed_mul_bound hA.le hB.le hL.le (zero_lt_one.trans_le hb) hM

end TiltedIsing.Impl.Reference.GMT17Printed
