-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosGffPhysicalTransferStatement
public import TiltedIsing.Impl.Transfer.HmsosMixingCesaroVariance
public import TiltedIsing.Impl.Transfer.PeriodicPositiveDensityLaw
public import TiltedIsing.Impl.Transfer.QuantitativeCoordinateChangeL2Field

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! # Mixing for finite-range scalar observables

This is the scalar form of event mixing needed for residual covariance estimates. -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter Topology
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Lozenge
open scoped BigOperators

noncomputable section
attribute [local instance] Classical.propDecidable

/-- Event mixing gives the product limit for a bounded finite-range scalar observable. -/
theorem hmsos_simpleFunc_product_integral_tendsto
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (f : MeasureTheory.SimpleFunc Dimers.PlaneHoneycombMatching ℝ)
    (R : ℝ) (hR : 0 ≤ R) (hbound : ∀ M, |f M| ≤ R) :
    Tendsto (fun z : HexCoord =>
      ∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) cofinite
      (𝓝 ((∫ M, f M ∂L.measure) ^ 2)) := by
  classical
  let E : ℝ → Set Dimers.PlaneHoneycombMatching := fun r => {M | f M = r}
  let U : HexCoord → ℝ → ℝ → Set Dimers.PlaneHoneycombMatching := fun z r q =>
    E r ∩ Dimers.translatePlaneMatching z ⁻¹' E q
  have hE (r : ℝ) : MeasurableSet (E r) := f.measurableSet_fiber r
  have hT (z : HexCoord) : Measurable (Dimers.translatePlaneMatching z) :=
    measurable_translatePlaneMatching z
  letI : IsProbabilityMeasure L.measure := L.probability
  have hfint : Integrable (fun M => f M) L.measure := by
    refine Integrable.of_bound f.measurable.aestronglyMeasurable R ?_
    filter_upwards [] with M
    simpa [Real.norm_eq_abs] using hbound M
  have htermInt (z : HexCoord) (r q : ℝ) :
      Integrable (fun M => r * q * (if M ∈ U z r q then 1 else 0)) L.measure := by
    have hU : MeasurableSet (U z r q) := (hE r).inter (hT z (hE q))
    have hi : Integrable ((U z r q).indicator (fun _ : Dimers.PlaneHoneycombMatching => r * q))
        L.measure := (integrable_const (r * q)).indicator hU
    refine hi.congr ?_
    filter_upwards [] with M
    by_cases hM : M ∈ U z r q <;> simp [Set.indicator, hM] <;> ring
  have hdecomp (M : Dimers.PlaneHoneycombMatching) :
      f M = ∑ r ∈ f.range, r * (if M ∈ E r then 1 else 0) := by
    simp only [E, Set.mem_setOf_eq]
    calc
      f M = ∑ r ∈ f.range, if r = f M then r else 0 := by
        rw [Finset.sum_ite_eq' f.range (f M) (fun r : ℝ => r)]
        simp [f.mem_range_self M]
      _ = ∑ r ∈ f.range, r * (if f M = r then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h : r = f M
        · subst r
          simp [E]
        · have h' : f M ≠ r := fun hfr => h hfr.symm
          simp [E, h, h']
  have hpoint (z : HexCoord) (M : Dimers.PlaneHoneycombMatching) :
      f M * f (Dimers.translatePlaneMatching z M) =
        ∑ r ∈ f.range, ∑ q ∈ f.range,
          r * q * (if M ∈ U z r q then 1 else 0) := by
    calc
      f M * f (Dimers.translatePlaneMatching z M) =
          (∑ r ∈ f.range, r * (if M ∈ E r then 1 else 0)) *
            (∑ q ∈ f.range, q *
              (if Dimers.translatePlaneMatching z M ∈ E q then 1 else 0)) := by
        rw [← hdecomp M, ← hdecomp (Dimers.translatePlaneMatching z M)]
      _ = ∑ r ∈ f.range, ∑ q ∈ f.range,
          r * q * (if M ∈ U z r q then 1 else 0) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro q hq
        change r * (if M ∈ E r then 1 else 0) *
          (q * (if Dimers.translatePlaneMatching z M ∈ E q then 1 else 0)) = _
        by_cases hrM : M ∈ E r <;>
          by_cases hqM : Dimers.translatePlaneMatching z M ∈ E q <;>
          simp [U, hrM, hqM] <;> ring
  have hformula (z : HexCoord) :
      (∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) =
        ∑ r ∈ f.range, ∑ q ∈ f.range,
          r * q * L.measure.real (U z r q) := by
    rw [show (fun M => f M * f (Dimers.translatePlaneMatching z M)) =
      (fun M => ∑ r ∈ f.range, ∑ q ∈ f.range,
        r * q * (if M ∈ U z r q then 1 else 0)) from funext (hpoint z)]
    rw [integral_finsetSum (f.range) (fun r hr =>
      integrable_finsetSum (f.range) (fun q hq => htermInt z r q))]
    apply Finset.sum_congr rfl
    intro r hr
    rw [integral_finsetSum (f.range) (fun q hq => htermInt z r q)]
    apply Finset.sum_congr rfl
    intro q hq
    have hU : MeasurableSet (U z r q) := (hE r).inter (hT z (hE q))
    rw [show (fun M => r * q * (if M ∈ U z r q then 1 else 0)) =
      (U z r q).indicator (fun _ => r * q) from by
        funext M
        by_cases hM : M ∈ U z r q <;> simp [Set.indicator, hM] <;> ring]
    rw [integral_indicator_const (r * q) hU]
    simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]
  have hterm (r q : ℝ) :
      Tendsto (fun z : HexCoord => r * q * L.measure.real (U z r q)) cofinite
        (𝓝 (r * q * (L.measure.real (E r) * L.measure.real (E q)))) := by
    exact (hMix (E r) (E q) (hE r) (hE q)).const_mul (r * q)
  have hinner (r : ℝ) : Tendsto
      (fun z : HexCoord => ∑ q ∈ f.range, r * q * L.measure.real (U z r q)) cofinite
      (𝓝 (∑ q ∈ f.range, r * q * (L.measure.real (E r) * L.measure.real (E q)))) := by
    apply tendsto_finsetSum
    intro q hq
    exact hterm r q
  have hdouble : Tendsto
      (fun z : HexCoord => ∑ r ∈ f.range, ∑ q ∈ f.range,
        r * q * L.measure.real (U z r q)) cofinite
      (𝓝 (∑ r ∈ f.range, ∑ q ∈ f.range,
        r * q * (L.measure.real (E r) * L.measure.real (E q)))) := by
    apply tendsto_finsetSum
    intro r hr
    exact hinner r
  have hfactor :
      (∑ r ∈ f.range, ∑ q ∈ f.range,
        r * q * (L.measure.real (E r) * L.measure.real (E q))) =
      (∑ r ∈ f.range, L.measure.real (E r) * r) ^ 2 := by
    calc
      _ = (∑ r ∈ f.range, L.measure.real (E r) * r) *
          (∑ q ∈ f.range, L.measure.real (E q) * q) := by
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro q hq
        ring
      _ = _ := by rw [pow_two]
  have hmean : ∫ M, f M ∂L.measure = ∑ r ∈ f.range, L.measure.real (E r) * r := by
    rw [SimpleFunc.integral_eq_sum f hfint]
    apply Finset.sum_congr rfl
    intro r hr
    rfl
  have hEq : (fun z : HexCoord =>
      ∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) =
      (fun z => ∑ r ∈ f.range, ∑ q ∈ f.range,
        r * q * L.measure.real (U z r q)) := by
    funext z
    exact hformula z
  rw [hEq]
  simpa only [hfactor, ← hmean] using hdouble

/-- Event mixing forces covariance decay for every bounded measurable centered scalar
observable. The proof approximates the observable in scalar `L¹` by finite-range simple functions;
the translation error has the same `L¹` norm by stationarity. -/
theorem hmsos_boundedScalarCovariance_tendsto_zero
    (L : StationaryErgodicLozengeLaw) (hMix : HmsosMixingLozengeLaw L)
    (f : Dimers.PlaneHoneycombMatching → ℝ) (R : ℝ) (hR : 0 ≤ R)
    (hf : Measurable f) (hbound : ∀ M, |f M| ≤ R)
    (hcenter : (∫ M, f M ∂L.measure) = 0) :
    Tendsto (fun z : HexCoord =>
      ∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) cofinite (𝓝 0) := by
  classical
  letI : IsProbabilityMeasure L.measure := L.probability
  have hfint : Integrable f L.measure := by
    refine Integrable.of_bound hf.aestronglyMeasurable R ?_
    filter_upwards [] with M
    simpa [Real.norm_eq_abs] using hbound M
  let q (n : ℕ) : MeasureTheory.SimpleFunc Dimers.PlaneHoneycombMatching ℝ :=
    SimpleFunc.approxOn f hf (Set.range f ∪ {0}) 0 (by simp) n
  have hqbound (n : ℕ) (M : Dimers.PlaneHoneycombMatching) : |q n M| ≤ R := by
    have hmem : q n M ∈ Set.range f ∪ {0} := by
      exact SimpleFunc.approxOn_mem (f := f) hf
        (s := Set.range f ∪ {0}) (y₀ := 0) (by simp) n M
    rcases hmem with h | h
    · rcases Set.mem_range.mp h with ⟨N, hN⟩
      rw [← hN]
      exact hbound N
    · simp only [Set.mem_singleton_iff] at h
      rw [h]
      simp [hR]
  have hqint (n : ℕ) : Integrable (q n) L.measure := by
    refine Integrable.of_bound (q n).measurable.aestronglyMeasurable R ?_
    filter_upwards [] with M
    simpa [Real.norm_eq_abs] using hqbound n M
  have happrox := tendsto_integral_norm_approxOn_sub hf hfint
  have happroxAbs : Tendsto (fun n => ∫ M, |q n M - f M| ∂L.measure) atTop (𝓝 0) := by
    simpa [q, Real.norm_eq_abs] using happrox
  let Aerr (n : ℕ) : ℝ := ∫ M, |q n M - f M| ∂L.measure
  have hA_nonneg (n : ℕ) : 0 ≤ Aerr n := by
    dsimp [Aerr]
    exact integral_nonneg (fun _ => abs_nonneg _)
  have hA_upper (n : ℕ) : Aerr n ≤ 2 * R := by
    dsimp [Aerr]
    calc
      (∫ M, |q n M - f M| ∂L.measure) ≤
          ∫ _ : Dimers.PlaneHoneycombMatching, (2 * R : ℝ) ∂L.measure := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => abs_nonneg _)
        · exact integrable_const _
        · filter_upwards [] with M
          calc
            |q n M - f M| ≤ |q n M| + |f M| := by
              simpa using (abs_sub_le (q n M) (0 : ℝ) (f M))
            _ ≤ R + R := add_le_add (hqbound n M) (hbound M)
            _ = 2 * R := by ring
      _ = 2 * R := by simp
  have hA_tendsto : Tendsto Aerr atTop (𝓝 0) := by
    simpa [Aerr] using happroxAbs
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / (8 * R + 8)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hchoose : ∀ᶠ n : ℕ in atTop, Aerr n < δ :=
    hA_tendsto.eventually (Iio_mem_nhds hδ)
  obtain ⟨n, hn⟩ := Filter.Eventually.exists hchoose
  let g : MeasureTheory.SimpleFunc Dimers.PlaneHoneycombMatching ℝ := q n
  let m : ℝ := ∫ M, g M ∂L.measure
  have hmBound : |m| ≤ Aerr n := by
    have hsub : m = ∫ M, (g M - f M) ∂L.measure := by
      dsimp [m]
      rw [integral_sub (hqint n) hfint, hcenter, sub_zero]
    rw [hsub]
    calc
      |∫ M, (g M - f M) ∂L.measure| ≤ ∫ M, |g M - f M| ∂L.measure :=
        abs_integral_le_integral_abs
      _ = Aerr n := by rfl
  have hmSq : m ^ 2 ≤ 2 * R * Aerr n := by
    have hA := hA_nonneg n
    have hA2 : Aerr n ^ 2 ≤ 2 * R * Aerr n := by
      calc
        Aerr n ^ 2 = Aerr n * Aerr n := by ring
        _ ≤ (2 * R) * Aerr n := mul_le_mul_of_nonneg_right (hA_upper n) hA
        _ = 2 * R * Aerr n := by ring
    have hAbsSquare : |m| ^ 2 ≤ (Aerr n) ^ 2 := by
      have hmul := mul_self_le_mul_self (abs_nonneg m) hmBound
      nlinarith [hmul]
    nlinarith [sq_abs m, hAbsSquare]
  have herrorBound (z : HexCoord) :
      |(∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) -
        (∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure)| ≤
        2 * R * Aerr n := by
    let T := Dimers.translatePlaneMatching z
    have hT : Measurable T := measurable_translatePlaneMatching z
    have hprodF : Integrable (fun M => f M * f (T M)) L.measure := by
      have hm := hf.mul (hf.comp hT)
      refine Integrable.of_bound hm.aestronglyMeasurable (R ^ 2) ?_
      filter_upwards [] with M
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [mul_le_mul (hbound M) (hbound (T M)) (abs_nonneg _) hR]
    have hprodG : Integrable (fun M => g M * g (T M)) L.measure := by
      have hm := g.measurable.mul (g.measurable.comp hT)
      refine Integrable.of_bound hm.aestronglyMeasurable (R ^ 2) ?_
      filter_upwards [] with M
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [mul_le_mul (hqbound n M) (hqbound n (T M)) (abs_nonneg _) hR]
    have hdiffInt : Integrable (fun M => f M * f (T M) - g M * g (T M)) L.measure :=
      hprodF.sub hprodG
    have hfgInt : Integrable (fun M => |f M - g M|) L.measure := by
      have hm := (hf.sub g.measurable).abs
      refine Integrable.of_bound hm.aestronglyMeasurable (2 * R) ?_
      filter_upwards [] with M
      rw [Real.norm_eq_abs, abs_abs]
      calc
        |f M - g M| ≤ |f M| + |g M| := by
          simpa using (abs_sub_le (f M) (0 : ℝ) (g M))
        _ ≤ R + R := add_le_add (hbound M) (hqbound n M)
        _ = 2 * R := by ring
    have hfgShiftInt : Integrable (fun M => |f (T M) - g (T M)|) L.measure := by
      have hmp := coordinateChangeLiftShift_measurePreserving L (-z)
      have hmem := (memLp_one_iff_integrable.mpr hfgInt).comp_measurePreserving hmp
      have hmem' : MemLp (fun M => |f (T M) - g (T M)|) 1 L.measure := by
        simpa only [Function.comp_def, T, liftShift, neg_neg] using hmem
      exact memLp_one_iff_integrable.mp hmem'
    have hbase : ∫ M, |f M - g M| ∂L.measure = Aerr n := by
      dsimp [Aerr, g]
      apply integral_congr_ae
      filter_upwards [] with M
      rw [abs_sub_comm]
    have hshift : ∫ M, |f (T M) - g (T M)| ∂L.measure = Aerr n := by
      have h := L.stationary_integral (-z) (fun M => |f M - g M|) hfgInt
      have h' : ∫ M, |f (T M) - g (T M)| ∂L.measure =
          ∫ M, |f M - g M| ∂L.measure := by
        simpa only [T, neg_neg] using h
      calc
        _ = ∫ M, |f M - g M| ∂L.measure := h'
        _ = Aerr n := hbase
    have hpoint (M : Dimers.PlaneHoneycombMatching) :
        f M * f (T M) - g M * g (T M) =
          (f M - g M) * f (T M) + g M * (f (T M) - g (T M)) := by ring
    have hpointBound (M : Dimers.PlaneHoneycombMatching) :
        |f M * f (T M) - g M * g (T M)| ≤
          R * |f M - g M| + R * |f (T M) - g (T M)| := by
      rw [hpoint]
      calc
        |(f M - g M) * f (T M) + g M * (f (T M) - g (T M))| ≤
            |(f M - g M) * f (T M)| + |g M * (f (T M) - g (T M))| := abs_add_le _ _
        _ = |f M - g M| * |f (T M)| + |g M| * |f (T M) - g (T M)| := by simp [abs_mul]
        _ ≤ R * |f M - g M| + R * |f (T M) - g (T M)| := by
          apply add_le_add
          · calc
              |f M - g M| * |f (T M)| ≤ |f M - g M| * R :=
                mul_le_mul_of_nonneg_left (hbound (T M)) (abs_nonneg _)
              _ = R * |f M - g M| := by ring
          · exact mul_le_mul_of_nonneg_right (hqbound n M) (abs_nonneg _)
    calc
      _ = |∫ M, (f M * f (T M) - g M * g (T M)) ∂L.measure| := by
        rw [integral_sub hprodF hprodG]
      _ ≤ ∫ M, |f M * f (T M) - g M * g (T M)| ∂L.measure :=
        abs_integral_le_integral_abs
      _ ≤ ∫ M, (R * |f M - g M| + R * |f (T M) - g (T M)|) ∂L.measure := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun _ => abs_nonneg _)
        · exact (hfgInt.const_mul R).add (hfgShiftInt.const_mul R)
        · exact ae_of_all _ hpointBound
      _ = 2 * R * Aerr n := by
        rw [integral_add (hfgInt.const_mul R) (hfgShiftInt.const_mul R),
          integral_const_mul, integral_const_mul, hshift, hbase]
        ring
  have hsimpleLimit := hmsos_simpleFunc_product_integral_tendsto L hMix g R hR
    (hqbound n)
  have hsimpleNear : ∀ᶠ z : HexCoord in cofinite,
      |(∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure) - m ^ 2| < ε / 2 := by
    have h := Metric.tendsto_nhds.mp hsimpleLimit (ε / 2) (by linarith)
    simpa [m, dist_eq_norm, Real.norm_eq_abs] using h
  have hsmall : 2 * R * Aerr n + m ^ 2 < ε / 2 := by
    have hA : 0 ≤ Aerr n := hA_nonneg n
    have hAerr : Aerr n < δ := hn
    have htotal : 2 * R * Aerr n + 2 * R * Aerr n < ε / 2 := by
      dsimp [δ] at hAerr
      have hden : 0 < 8 * R + 8 := by positivity
      have hRratio : 4 * R / (8 * R + 8) < (1 / 2 : ℝ) := by
        rw [div_lt_iff₀ hden]
        nlinarith [hR]
      have hRterm : 4 * R * (ε / (8 * R + 8)) < ε / 2 := by
        calc
          4 * R * (ε / (8 * R + 8)) = ε * (4 * R / (8 * R + 8)) := by ring
          _ < ε * (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hRratio hε
          _ = ε / 2 := by ring
      nlinarith [hRterm]
    nlinarith [hmSq]
  filter_upwards [hsimpleNear] with z hz
  have h1 : |(∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) -
      (∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure)| ≤ 2 * R * Aerr n :=
    herrorBound z
  have h2 : |(∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure) - m ^ 2| < ε / 2 := hz
  have h3 : |m ^ 2| = m ^ 2 := abs_of_nonneg (sq_nonneg _)
  have hfinal : |∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure| < ε := by
    have htriangle :
        |∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure| ≤
          |(∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure) -
            (∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure)| +
          |(∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure) - m ^ 2| +
          |m ^ 2| := by
      let a := ∫ M, f M * f (Dimers.translatePlaneMatching z M) ∂L.measure
      let b := ∫ M, g M * g (Dimers.translatePlaneMatching z M) ∂L.measure
      calc
        |a| = |(a - b) + (b - m ^ 2) + m ^ 2| := by congr 1 <;> ring
        _ ≤ |(a - b) + (b - m ^ 2)| + |m ^ 2| := abs_add_le _ _
        _ ≤ |a - b| + |b - m ^ 2| + |m ^ 2| := by
          have hab := abs_add_le (a - b) (b - m ^ 2)
          dsimp [a, b]
          linarith
    rw [h3] at htriangle
    exact lt_of_le_of_lt htriangle (by linarith [h1, h2, hsmall])
  simpa [Real.dist_eq, Real.norm_eq_abs] using hfinal

end
end TiltedIsing.Impl.Transfer
end
