-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.UVProjectionMass
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Tactic.FunProp

/-! # Cutoff convergence of the fixed-period Fourier projections -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51

private theorem projectionV2_sub (L : ℝ) {f m : ℕ}
    (q : Fin f → ℝ × ℝ) (p : Fin m → ℝ × ℝ) (μ ν : MeasuresV2 (f + m))
    (hμ : μ.variation univ < ⊤) (hν : ν.variation univ < ⊤) :
    projectionV2 L q p (μ - ν) = projectionV2 L q p μ - projectionV2 L q p ν := by
  let k := Fin.addCases (motive := fun (_ : Fin (f + m)) => ℝ × ℝ) q p
  let phase (x : RelV2 (f + m)) := Complex.exp
    (Complex.I * ((∑ i, ((k i).1 * (posV2 x i).1 + (k i).2 * (posV2 x i).2) : ℝ) : ℂ))
  have hpos (i : Fin (f + m)) : Continuous (fun x : RelV2 (f + m) => posV2 x i) := by
    unfold posV2
    split
    · exact continuous_const
    · exact continuous_apply _
  have hphase : Continuous phase := by
    unfold phase
    fun_prop
  have hnorm (x : RelV2 (f + m)) : ‖phase x‖ = 1 := by
    unfold phase
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hInt (σ : MeasuresV2 (f + m)) (hσ : σ.variation univ < ⊤)
      (F : RelV2 (f + m) → ℝ) (hF : Continuous F)
      (hB : ∀ x, |F x| ≤ 1) : σ.Integrable F := by
    let : IsFiniteMeasure σ.variation := ⟨hσ⟩
    exact Integrable.of_bound hF.aestronglyMeasurable 1
      (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (hB x))
  have hre (σ : MeasuresV2 (f + m)) (hσ : σ.variation univ < ⊤) :
      σ.Integrable (fun x => (phase x).re) :=
    hInt σ hσ _ (by fun_prop) fun x => (Complex.abs_re_le_norm _).trans_eq (hnorm x)
  have him (σ : MeasuresV2 (f + m)) (hσ : σ.variation univ < ⊤) :
      σ.Integrable (fun x => (phase x).im) :=
    hInt σ hσ _ (by fun_prop) fun x => (Complex.abs_im_le_norm _).trans_eq (hnorm x)
  unfold projectionV2
  dsimp only
  split
  · change _ * ((∫ᵛ x, (phase x).re ∂•(μ - ν)) +
        Complex.I * (∫ᵛ x, (phase x).im ∂•(μ - ν))) = _
    rw [VectorMeasure.integral_sub_vectorMeasure (hre μ hμ) (hre ν hν),
      VectorMeasure.integral_sub_vectorMeasure (him μ hμ) (him ν hν)]
    change _ * ((∫ᵛ x, (phase x).re ∂•μ) - (∫ᵛ x, (phase x).re ∂•ν) +
      Complex.I * ((∫ᵛ x, (phase x).im ∂•μ) - (∫ᵛ x, (phase x).im ∂•ν))) =
      _ * ((∫ᵛ x, (phase x).re ∂•μ) + Complex.I * (∫ᵛ x, (phase x).im ∂•μ)) -
      _ * ((∫ᵛ x, (phase x).re ∂•ν) + Complex.I * (∫ᵛ x, (phase x).im ∂•ν))
    ring
  · simp

/-- At fixed period, convergence in the weighted variation gives convergence of
the signed Fourier test to the projection of the very same measure limit. -/
theorem tendsto_projectionV2_of_weightedVariation
    (D : AdaptedInfraredCutoffData) {c : ℝ} (hc : 0 ≤ c) (L : ℝ) {f m : ℕ}
    (q : Fin f → ℝ × ℝ) (p : Fin m → ℝ × ℝ)
    (W : ℤ → MeasuresV2 (f + m)) (T : MeasuresV2 (f + m))
    (hW : ∀ᶠ N : ℤ in atTop, (W N).variation univ < ⊤)
    (hLim : Tendsto (fun N => tvV2 D c L univ (W N - T)) atTop (𝓝 0)) :
    Tendsto (fun N => projectionV2 L q p (W N)) atTop (𝓝 (projectionV2 L q p T)) := by
  have hVar (μ : MeasuresV2 (f + m)) :
      μ.variation univ ≤ tvV2 D c L univ μ := by
    unfold tvV2
    rw [setLIntegral_univ, ← lintegral_one]
    exact lintegral_mono (one_le_weightV2 D hc L)
  have hDiff : ∀ᶠ N : ℤ in atTop, (W N - T).variation univ < ⊤ :=
    (hLim.eventually_lt_const ENNReal.zero_lt_top).mono fun N h =>
      (hVar (W N - T)).trans_lt h
  obtain ⟨N, hWN, hDN⟩ := (hW.and hDiff).exists
  have hT : T.variation univ < ⊤ := by
    rw [← sub_sub_cancel (W N) T]
    exact (Measure.le_iff'.mp VectorMeasure.variation_sub_le univ).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hWN, hDN⟩)
  let A := ‖(f.factorial : ℂ) * (L : ℂ)^2 / (L : ℂ)^(2*f)‖ₑ
  have hUpper : Tendsto (fun N => A * (2 * tvV2 D c L univ (W N - T))) atTop (𝓝 0) := by
    have hTwice : Tendsto (fun N => 2 * tvV2 D c L univ (W N - T)) atTop (𝓝 0) := by
      have hCont := (ENNReal.continuous_const_mul (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).tendsto 0
      simpa only [Function.comp_def, mul_zero] using hCont.comp hLim
    have hCont := (ENNReal.continuous_const_mul (enorm_ne_top : A ≠ ⊤)).tendsto 0
    simpa only [Function.comp_def, mul_zero] using hCont.comp hTwice
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpper
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hW] with N hN
  rw [← projectionV2_sub L q p _ _ hN hT]
  exact enorm_projectionV2_le_weightedVariation D hc L q p (W N - T)

end TiltedIsing.Impl.RG.Weak51
