-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLocalReadoutCentralLift
public import TiltedIsing.Impl.RG.ReferencePlanarWidthSteinerComparison
import TiltedIsing.Impl.RG.ReferencePlanarWeightMonotone
import Mathlib.Tactic

/-! # Local moments of the fixed-cutoff measures

A uniform Steiner reserve upgrades the fixed-band variation convergence
to convergence of the constant and first-displacement tests used in the
local readout of GMT20 (6.37).
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- The close contribution for the local tests can be paid directly from
total variation, with a factor linear in the diameter cutoff. -/
theorem referencePlanar_localMoment_sub_le_of_variation_and_steiner
    {I : Type*} [Fintype I] [Nonempty I]
    (T P : VectorMeasure (I → ℝ × ℝ) ℂ)
    (F : (I → ℝ × ℝ) → ℝ) (hTF : T.Integrable F) (hPF : P.Integrable F)
    (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x))
    (κ R B : ℝ) (hκ : 0 ≤ κ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hvar : (T-P).variation univ ≠ ⊤)
    (hweight : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(T.variation + P.variation)) ≤
      ENNReal.ofReal B) :
    ‖referenceTorus_localMoment T F - referenceTorus_localMoment P F‖ ≤
      (1+R) * ((T-P).variation univ).toReal + Real.exp (-2*κ*√R)*B := by
  apply referencePlanar_localMoment_sub_le_of_close_and_steiner T P F hTF hPF
    κ R _ B hκ hR (by positivity) hB hF _ hweight
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (1 + R)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem
        (show MeasurableSet {x : I → ℝ × ℝ | ∀ i j, dist (x i) (x j) ≤ R} by
          simp only [Set.ofPred_forall]
          exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
            measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const)]
      with x hx
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ((hF x).trans (add_le_add_right ?_ 1))
    apply Metric.diam_le_of_forall_dist_le hR
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact hx i j
  · rw [lintegral_const, ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + R),
      ENNReal.ofReal_toReal hvar]
    exact mul_le_mul' le_rfl (Measure.restrict_apply_le _ _)

/-- The mass and displacement tests are dominated by the planar Steiner weight. -/
theorem referencePlanar_localTest_enorm_le_steinerWeight
    {I : Type*} [Fintype I] [Nonempty I]
    (F : (I → ℝ × ℝ) → ℝ)
    (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x))
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    ‖F x‖ₑ ≤ referencePlanar_steinerWeight κ x := by
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := Finset.univ_nonempty.image x
  have hset : (X : Set (ℝ × ℝ)) = Set.range x := by simp [X]
  rw [← ofReal_norm, referencePlanar_steinerWeight]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
  have hf := hF x
  rw [← hset] at hf
  calc
    ‖F x‖ ≤ 1 + Metric.diam (X : Set (ℝ × ℝ)) := hf
    _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ)))^2 := by
      nlinarith [Metric.diam_nonneg (s := (X : Set (ℝ × ℝ)))]
    _ ≤ _ := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (by positivity [referenceUV_steinerLength_nonneg X hX]))

/-- Uniform Steiner control upgrades variation convergence to convergence
of local readouts, including unbounded displacement tests. -/
theorem referencePlanar_localMoment_tendsto_of_variation_and_steiner
    {I : Type*} [Fintype I] [Nonempty I]
    (T : ℕ → VectorMeasure (I → ℝ × ℝ) ℂ) (P : VectorMeasure (I → ℝ × ℝ) ℂ)
    (F : (I → ℝ × ℝ) → ℝ) (hFm : Measurable F)
    (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x))
    (κ B : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B)
    (hvar : Tendsto (fun k => (T k-P).variation univ) atTop (𝓝 0))
    (hweight : ∀ᶠ k in atTop,
      (∫⁻ x, referencePlanar_steinerWeight κ x ∂((T k).variation + P.variation)) ≤
        ENNReal.ofReal B) :
    Tendsto (fun k => referenceTorus_localMoment (T k) F) atTop
      (𝓝 (referenceTorus_localMoment P F)) := by
  have hW := referencePlanar_localTest_enorm_le_steinerWeight F hF κ hκ.le
  have hInt (μ : VectorMeasure (I → ℝ × ℝ) ℂ)
      (hμ : (∫⁻ x, referencePlanar_steinerWeight κ x ∂μ.variation) ≤ ENNReal.ofReal B) :
      μ.Integrable F :=
    ⟨hFm.aestronglyMeasurable, (lintegral_mono hW).trans_lt (hμ.trans_lt ENNReal.ofReal_lt_top)⟩
  have ht : Tendsto (fun k => ((T k-P).variation univ).toReal) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hvar
  have hExp : Tendsto (fun R : ℝ => Real.exp (-2*κ*√R)*B) atTop (𝓝 0) := by
    simpa only [zero_mul, neg_mul, neg_neg, Function.comp_apply] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((Real.tendsto_sqrt_atTop.const_mul_atTop (show 0 < 2*κ by positivity)))).mul_const B
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨R, hR, htail⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (hExp.eventually (Iio_mem_nhds (show 0 < ε/2 by positivity)))).exists
  have hclose : ∀ᶠ k in atTop, (1+R)*((T k-P).variation univ).toReal < ε/2 :=
    (show Tendsto (fun k => (1+R)*((T k-P).variation univ).toReal) atTop (𝓝 0) by
      simpa only [mul_zero] using ht.const_mul (1+R)).eventually (Iio_mem_nhds (by positivity))
  filter_upwards [hweight, hclose, hvar.eventually (Iio_mem_nhds ENNReal.zero_lt_top)]
    with k hk hc hv
  have hs := hk
  rw [lintegral_add_measure] at hs
  rw [dist_eq_norm]
  exact (referencePlanar_localMoment_sub_le_of_variation_and_steiner (T k) P F
    (hInt _ ((le_add_right le_rfl).trans hs)) (hInt _ ((le_add_left le_rfl).trans hs))
    hF κ R B hκ.le hR hB (ne_of_lt hv) hk).trans_lt (by linarith)

/-- At any fixed finite band and coupling order, the local readouts of the
periodized coefficients approach their planar counterparts. The
eventual torus moment bound gives the needed reserve on both measures. -/
theorem referencePlanar_p115_localMoment_tendsto_of_torusSteiner
    {r f : ℕ} [Nonempty (Fin (r+0))]
    (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ) (hh : 0 ≤ h)
    (hM : h + (n : ℤ) ≤ M) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin 0)
    (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ) (hFm : Measurable F)
    (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x))
    (κ B : ℝ) (hκ : 0 < κ) (hB : 0 ≤ B) :
    let P := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α h n j
    let T (k : ℕ) :=
      referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
        (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
        (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
          (div_pos (referencePlanar_side_pos k) hw) hw) Fin.elim0 α M h n j
    (∀ᶠ k in atTop, ∫⁻ x, referencePlanar_torusSteinerWeight k κ x ∂(T k).variation ≤
      ENNReal.ofReal B) →
    Tendsto (fun k => referenceTorus_localMoment (T k) F) atTop
      (𝓝 (referenceTorus_localMoment P F)) := by
  intro P T htorus
  let : Nonempty (Fin f ⊕ Fin 0) := ⟨j⟩
  let a := κ / Fintype.card (Fin f ⊕ Fin 0)
  have ha : 0 < a := by dsimp [a]; positivity
  have hak : a ≤ κ := div_le_self hκ.le (by exact_mod_cast Fintype.card_pos)
  have hP : ∫⁻ x, referencePlanar_steinerWeight a x ∂P.variation ≤ ENNReal.ofReal B :=
    (lintegral_mono fun x => referencePlanar_steinerWeight_mono_parameter κ a hak x).trans
      (referencePlanar_widthCoefficient_steinerWeight_lintegral_le w hw M h n hh hM
        Fin.elim0 α j κ hκ.le _ htorus)
  have hvar := referencePlanar_widthCoefficient_tendsto (r := r) w hw M h n hM Fin.elim0 α j
  have hv : Tendsto (fun k => (T k-P).variation univ) atTop (𝓝 0) :=
    hvar.congr fun k => by rw [← neg_sub, VectorMeasure.variation_neg]
  apply referencePlanar_localMoment_tendsto_of_variation_and_steiner T P F hFm hF
    a (4*B+B) ha (by positivity) hv
  obtain ⟨_, _, _, _, _, _, hpot⟩ := referencePlanar_widthTorusPotential_bounds w 0 hw le_rfl
  filter_upwards [htorus, referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk hkw
  let t := referencePlanar_side k / w
  have ht : 0 < t := div_pos (referencePlanar_side_pos k) hw
  let : Fact (0 < t) := ⟨ht⟩
  let : Fact (0 < w*t) := ⟨mul_pos hw ht⟩
  have hc := referencePlanar_torusCoefficient_centralSteinerMass_le (r := r)
    (w*t) (mul_pos hw ht) _ (hpot t ht ((one_le_div hw).2 hkw)).continuous
    Fin.elim0 α M h n j κ hκ.le
  have hside : w*t = referencePlanar_side k := mul_div_cancel₀ _ hw.ne'
  have hq : (∫⁻ x, referencePlanar_steinerWeight a x ∂(T k).variation) ≤
      4 * ENNReal.ofReal B := by
    refine hc.trans (mul_le_mul' le_rfl ?_)
    simpa only [referencePlanar_torusSteinerWeight, hside] using hk
  rw [lintegral_add_measure, ENNReal.ofReal_add (by positivity) hB,
    ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ))]
  simpa using add_le_add hq hP

end TiltedIsing.Impl.RG
