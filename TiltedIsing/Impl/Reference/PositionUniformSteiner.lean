-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionUniformVariation
public import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerChart
import all TiltedIsing.Impl.Reference.PositionShellMassLimit
import Mathlib.Tactic

/-! # Spatial and summable reserves for a uniform receiving comparison -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

private theorem steinerWeight_le_of_largerExponent {G : Type*} [PseudoMetricSpace G]
    (κ η R : ℝ) (hη : 0 ≤ η) (hκη : η < κ) (hR : 0 ≤ R) (X : Finset G) :
    referenceUV_steinerWeight η X ≤
      (1+R^2)^2 * Real.exp (2*η*R) +
        Real.exp (-2*(κ-η)*R) * referenceUV_steinerWeight κ X := by
  let s := referenceUV_steinerLength X
  by_cases hs : s ≤ R
  · have hdiam : Metric.diam (X : Set G) ≤ R^2 := by
      apply Metric.diam_le_of_forall_dist_le (sq_nonneg R)
      intro x hx y hy
      have hh := (referenceUV_sqrt_dist_le_steinerLength hx hy).trans hs
      nlinarith [Real.sq_sqrt (dist_nonneg (x := x) (y := y)), mul_nonneg
        (sub_nonneg.mpr hh) (add_nonneg hR (Real.sqrt_nonneg (dist x y)))]
    apply le_trans ?_ (le_add_of_nonneg_right (by
      unfold referenceUV_steinerWeight
      positivity))
    unfold referenceUV_steinerWeight
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (Real.exp_le_exp.mpr (by exact mul_le_mul_of_nonneg_left hs (by positivity)))
      (Real.exp_pos _).le (sq_nonneg _)
  · apply le_trans ?_ (le_add_of_nonneg_left (by positivity))
    unfold referenceUV_steinerWeight
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
    have he := mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hs))
      (sub_nonneg.mpr hκη.le)
    change 2*η*s ≤ -2*(κ-η)*R + 2*κ*s
    linarith only [he, show (κ-η)*R = κ*R-η*R by ring, show (κ-η)*s = κ*s-η*s by ring,
      show -2*(κ-η)*R + 2*κ*s - 2*η*s = 2*((κ-η)*s-(κ-η)*R) by ring]

/-- Coefficientwise uniform variation limits and a common summable
Steiner envelope give a single period threshold for the complete
weighted comparison. Any strict spatial reserve pays the spatial tail. -/
theorem receivingSteinerSum_uniform_tendsto_of_envelope
    {I : Type*} {S : I → Type*} [∀ l, Fintype (S l)] [∀ l, Nonempty (S l)]
    {K : Set ℂ} (T : ℝ → ℝ) (hSide : ∀ᶠ L in atTop, 0 < T L) {κ η : ℝ} (hη : 0 ≤ η) (hκη : η < κ)
    (w M : I → ℝ≥0∞) (hM : (∑' l, M l) < ⊤)
    (U : ℝ → ℂ → ∀ l, VectorMeasure (S l → ℝ × ℝ) ℂ)
    (Y : ℂ → ∀ l, VectorMeasure (S l → ℝ × ℝ) ℂ)
    (hVar : ∀ l ε, 0 < ε → ∀ᶠ L in atTop, ∀ g ∈ K,
      w l * VectorMeasure.etvDist (U L g l) (Y g l) ≤ ε)
    (hStrong : ∀ᶠ L in atTop, ∀ g ∈ K, ∀ l, ∀ hT : 0 < T L,
      letI : Fact (0 < T L) := ⟨hT⟩
      w l * (∫⁻ x, referenceUV_torusSteinerWeight (T L) κ x ∂(U L g l - Y g l).variation) ≤ M l) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ L in atTop, ∀ g ∈ K, ∀ hT : 0 < T L,
      letI : Fact (0 < T L) := ⟨hT⟩
      (∑' l, w l * (∫⁻ x, referenceUV_torusSteinerWeight (T L) η x
        ∂(U L g l - Y g l).variation)) ≤ ε := by
  let F := (atTop : Filter ℝ) ×ˢ principal K
  let a (p : ℝ × ℂ) (l : I) :=
    if h : 0 < T p.1 then
      letI : Fact (0 < T p.1) := ⟨h⟩
      w l * (∫⁻ x, referenceUV_torusSteinerWeight (T p.1) η x ∂(U p.1 p.2 l - Y p.2 l).variation)
    else 0
  have hPos : ∀ᶠ p : ℝ × ℂ in F, 0 < T p.1 :=
    eventually_prod_principal_iff.mpr (hSide.mono fun _ h _ _ => h)
  have hB : ∀ᶠ p : ℝ × ℂ in F, ∀ l, ∀ hT : 0 < T p.1,
      letI : Fact (0 < T p.1) := ⟨hT⟩
      w l * (∫⁻ x, referenceUV_torusSteinerWeight (T p.1) κ x ∂(U p.1 p.2 l - Y p.2 l).variation) ≤ M l :=
    eventually_prod_principal_iff.mpr hStrong
  have hMono : ∀ᶠ p : ℝ × ℂ in F, ∀ l, a p l ≤ M l := by
    filter_upwards [hPos,hB] with p hp hB l
    letI : Fact (0 < T p.1) := ⟨hp⟩
    simp only [a, dite_eq_left hp]
    refine (mul_le_mul' le_rfl (lintegral_mono fun x => ?_)).trans (hB l hp)
    unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · exact referenceUV_steinerLength_nonneg _ (Finset.image_nonempty.mpr Finset.univ_nonempty)
  have hRow (l : I) : Tendsto (fun p => a p l) F (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    have hHalf : 0 < ε / 2 := ENNReal.half_pos hε.ne'
    have hExp : Tendsto (fun x : ℝ => Real.exp (-2*(κ-η)*x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (by linarith : -2*(κ-η) < 0)).2 tendsto_id)
    have hTail : Tendsto (fun x : ℝ => ENNReal.ofReal (Real.exp (-2*(κ-η)*x)) * M l) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, ENNReal.ofReal_zero, zero_mul] using ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hExp)
        (Or.inr ((ENNReal.le_tsum l).trans_lt hM).ne)
    obtain ⟨R, hR, hSmall⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (ENNReal.tendsto_nhds_zero.mp hTail (ε/2) hHalf)).exists
    let A := ENNReal.ofReal ((1+R^2)^2 * Real.exp (2*η*R))
    have hA : A ≠ ⊤ := ENNReal.ofReal_ne_top
    have hV : Tendsto (fun p : ℝ × ℂ => w l * VectorMeasure.etvDist (U p.1 p.2 l) (Y p.2 l)) F (𝓝 0) :=
      ENNReal.tendsto_nhds_zero.mpr fun _ h => eventually_prod_principal_iff.mpr (hVar l _ h)
    have hAV : Tendsto (fun p : ℝ × ℂ => A * (w l * VectorMeasure.etvDist (U p.1 p.2 l) (Y p.2 l))) F (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a := A) hV (Or.inr hA)
    filter_upwards [hPos, hB, ENNReal.tendsto_nhds_zero.mp hAV (ε/2) hHalf] with p hp hb hv
    letI : Fact (0 < T p.1) := ⟨hp⟩
    let μ := (U p.1 p.2 l - Y p.2 l).variation
    let b := ENNReal.ofReal (Real.exp (-2*(κ-η)*R))
    let W := referenceUV_torusSteinerWeight (I := S l) (T p.1) κ
    simp only [a, dite_eq_left hp]
    calc
      _ ≤ w l * (∫⁻ x, A + b * W x ∂μ) := by
        refine mul_le_mul' le_rfl (lintegral_mono fun x => ?_)
        unfold A b W referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_add (by positivity)]
        · exact ENNReal.ofReal_le_ofReal (steinerWeight_le_of_largerExponent κ η R hη hκη hR _)
        · unfold referenceUV_steinerWeight
          positivity
      _ = A * (w l * VectorMeasure.etvDist (U p.1 p.2 l) (Y p.2 l)) +
          b * (w l * (∫⁻ x, W x ∂μ)) := by
        rw [lintegral_add_left measurable_const, lintegral_const,
          lintegral_const_mul _ (referenceUV_torusSteinerWeight_measurable _ _), mul_add]
        unfold VectorMeasure.etvDist μ
        congr 1 <;> ac_rfl
      _ ≤ ε := ((add_le_add hv (mul_le_mul' le_rfl (hb l hp))).trans
        (add_le_add le_rfl hSmall)).trans_eq (ENNReal.add_halves ε)
  have hSum := tendsto_massSum_zero_of_envelope a M hM hMono hRow
  intro ε hε
  filter_upwards [eventually_prod_principal_iff.mp (ENNReal.tendsto_nhds_zero.mp hSum ε hε)] with L hL g hg hT
  simpa only [a, dite_eq_left hT] using hL g hg

end TiltedIsing.Impl.Reference.Packet7R1
