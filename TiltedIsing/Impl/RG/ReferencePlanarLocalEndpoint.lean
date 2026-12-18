-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarLocalLimit
public import TiltedIsing.Impl.RG.ReferencePlanarWidthEndpointLimit
public import TiltedIsing.Impl.RG.ReferenceUVTorusEndpointSupport
import Mathlib.Tactic

/-! # Fixed-order local readouts at the matching scale -/

public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- At the matching scale the all-order torus estimate supplies the
moment reserve for every individual retained coefficient. -/
theorem referencePlanar_p115_matchingLocalMoment_tendsto
    {r f : ℕ} [Nonempty (Fin (r+0))]
    (w : ℝ) (hw : 0 < w) (N : ℕ) (hf : 2 ≤ f ∧ Even f)
    (α : Fin f → Bool × Bool) (F : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ)
    (hFm : Measurable F) (hF : ∀ x, ‖F x‖ ≤ 1 + Metric.diam (Set.range x)) :
    let j : Fin f ⊕ Fin 0 := finSumFinEquiv.symm ⟨0, by omega⟩
    let P := referencePlanar_widthCoefficient (r := r) w Fin.elim0 α 0 N j
    let T (k : ℕ) :=
      referenceUV_torusCoefficient (r := r) (w * (referencePlanar_side k / w))
        (mul_pos hw (div_pos (referencePlanar_side_pos k) hw))
        (referencePlanar_widthTorusPotential (referencePlanar_side k / w) w
          (div_pos (referencePlanar_side_pos k) hw) hw) Fin.elim0 α N 0 N j
    Tendsto (fun k => referenceTorus_localMoment (T k) F) atTop
      (𝓝 (referenceTorus_localMoment P F)) := by
  intro j P T
  obtain ⟨κ, hκ, H⟩ := referencePlanar_widthTorusComparison w hw
  let ε : ℝ := 1 / (64 * (√(1000 : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have he : √(1000 : ℝ) * ε ≤ 1 / 64 := by
    dsimp [ε]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 64)]
    linarith
  obtain ⟨ρ, _, γ, hγ, K, hK, d, hd, HT⟩ := H ε hε he
  let a := (ENNReal.ofReal γ)^r * ENNReal.ofReal ((referenceUV_fermionFugacity ε 0)^f)
  have ha : a ≠ 0 := by
    have hA : 0 < referenceUV_fermionFugacity ε 0 := by
      simp [referenceUV_fermionFugacity, inv_pos.mpr hε]
    exact mul_ne_zero (pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr hγ)))
      (ne_of_gt (ENNReal.ofReal_pos.mpr (pow_pos hA _)))
  have hat : a ≠ ⊤ := by dsimp only [a]; finiteness
  let B := a⁻¹ * ENNReal.ofReal (K+d)
  have hBt : B ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) ENNReal.ofReal_ne_top
  apply referencePlanar_p115_localMoment_tendsto_of_torusSteiner w hw N 0 N le_rfl
    (by simp) α j F hFm hF κ B.toReal hκ ENNReal.toReal_nonneg
  rw [ENNReal.ofReal_toReal hBt]
  filter_upwards [referencePlanar_side_tendsto.eventually_ge_atTop w] with k hk
  let t := referencePlanar_side k / w
  have ht : 0 < t := div_pos (referencePlanar_side_pos k) hw
  let : Fact (0 < t) := ⟨ht⟩
  let : Fact (0 < w*t) := ⟨mul_pos hw ht⟩
  have hs : w*t = referencePlanar_side k := mul_div_cancel₀ _ hw.ne'
  have hside : 1 ≤ w*t := by rw [hs]; exact referencePlanar_one_le_side k
  have hb := ((HT t ht ((one_le_div hw).2 hk) hside N γ hγ.le le_rfl).1 0 N
    le_rfl (by simp)).2
  have hc := referenceUV_torusEndpointCoefficient_weightedVariation_le hf
    (w*t) (mul_pos hw ht) _ N N r κ ε ρ (ENNReal.ofReal γ) (ENNReal.ofReal (K+d))
    hb Fin.elim0 α
  simp only [pow_zero, mul_one] at hc
  have hc' := mul_le_mul' (le_refl a⁻¹) hc
  rw [← mul_assoc, show a⁻¹*a = 1 from ENNReal.inv_mul_cancel ha hat, one_mul] at hc'
  simpa only [referencePlanar_torusSteinerWeight, hs] using hc'

end TiltedIsing.Impl.RG
