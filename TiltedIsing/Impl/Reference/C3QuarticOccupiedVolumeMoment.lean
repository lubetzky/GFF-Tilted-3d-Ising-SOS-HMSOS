-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3QuarticOccupiedVolumeCarrier
import TiltedIsing.Impl.RG.ReferencePlanarLimitTransfer
import Mathlib.Tactic

/-! # Moment bounds for occupied coefficients in the period limit -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The plane coefficient inherits the position moment of the finite-period
coefficients by total-variation convergence and bounded truncation. -/
theorem packet7C3_positionMoment_le_of_variation_tendsto
    {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℝ → VectorMeasure X ℂ) (ν : VectorMeasure X ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hν : Tendsto (fun L => (μ L - ν).variation univ) atTop (𝓝 0))
    (hμ : ∀ᶠ L in atTop, Integrable (fun x => 1 + ‖x‖^2) (μ L).variation ∧
      (∫ x, (1 + ‖x‖^2) ∂(μ L).variation) ≤ B) :
    Integrable (fun x => 1 + ‖x‖^2) ν.variation ∧
      (∫ x, (1 + ‖x‖^2) ∂ν.variation) ≤ B := by
  let W (x : X) := ENNReal.ofReal (1 + ‖x‖^2)
  let E (n : ℕ) := {x : X | ‖x‖ ≤ (n : ℝ)}
  have hF : Continuous (fun x : X => 1 + ‖x‖^2) :=
    continuous_const.add (continuous_norm.pow 2)
  have hW : Measurable W := ENNReal.continuous_ofReal.measurable.comp hF.measurable
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le continuous_norm.measurable measurable_const
  have hMono : Monotone E := by
    intro n m h x hx
    change ‖x‖ ≤ (m : ℝ)
    exact le_trans hx (by exact_mod_cast h)
  have hCover : ⋃ n, E n = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hBound (n : ℕ) : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ x ∈ E n, W x ≤ K := by
    refine ⟨ENNReal.ofReal (1 + (n : ℝ)^2), ENNReal.ofReal_ne_top, fun x hx => ?_⟩
    exact ENNReal.ofReal_le_ofReal (add_le_add_right (pow_le_pow_left₀ (norm_nonneg x) hx 2) 1)
  let period (n : ℕ) := (n : ℝ)
  have hPeriod : Tendsto period atTop atTop := tendsto_natCast_atTop_atTop
  have hν' : Tendsto (fun n => (ν - μ (period n)).variation univ) atTop (𝓝 0) := by
    refine (hν.comp hPeriod).congr' (Eventually.of_forall fun n => ?_)
    change (μ (period n) - ν).variation univ = (ν - μ (period n)).variation univ
    rw [← neg_sub (μ (period n)) ν, VectorMeasure.variation_neg]
  have hpos (m : Measure X) : ∀ᵐ x ∂m, (0 : ℝ) ≤ 1 + ‖x‖^2 :=
    Eventually.of_forall fun x => add_nonneg zero_le_one (sq_nonneg ‖x‖)
  have hBudget : ∀ᶠ n in atTop, (∫⁻ x, W x ∂(μ (period n)).variation) ≤ ENNReal.ofReal B := by
    filter_upwards [hPeriod.eventually hμ] with n hn
    rw [← ofReal_integral_eq_lintegral_ofReal hn.1 (hpos _)]
    exact ENNReal.ofReal_le_ofReal hn.2
  have hLim := referencePlanar_lintegral_variation_le_of_tendsto
    (μ ∘ period) ν hν' W hW (fun _ => W) E hE hMono hCover hBound
    (fun _ => Eventually.of_forall fun _ _ _ => le_rfl) (ENNReal.ofReal B) hBudget
  have hInt := (lintegral_ofReal_ne_top_iff_integrable hF.aestronglyMeasurable (hpos ν.variation)).mp
    (hLim.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hInt, (ENNReal.ofReal_le_ofReal_iff hB).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt (hpos _)]
  exact hLim

/-- Reserve-weighted mass bounds each individual labelled coefficient,
including degrees that enter the finite exterior carrier only at later periods. -/
theorem packet7C3OccupiedVertex_positionMoment_le_of_budget
    (v : Packet7C3UnboundedOccupiedVertex → ℝ)
    (A γ B : ℝ) (hA : 0 < A) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hMass : ∀ D : ℕ, (∑' x : Packet7C3OccupiedVertex D,
      ENNReal.ofReal (A^x.1.val.val) * ENNReal.ofReal (γ^(x.2.2+1)) *
        ENNReal.ofReal (v ⟨⟨x.1.val.val,x.1.property⟩,x.2⟩)) ≤ ENNReal.ofReal B)
    (x : Packet7C3UnboundedOccupiedVertex) :
    v x ≤ B / (A^x.1.val * γ^(x.2.2+1)) := by
  let D := x.1.val
  let y : Packet7C3OccupiedVertex D := ⟨⟨⟨D,Nat.lt_succ_self D⟩,x.1.property⟩,x.2⟩
  have h := (ENNReal.le_tsum (f := fun u : Packet7C3OccupiedVertex D =>
    ENNReal.ofReal (A^u.1.val.val) * ENNReal.ofReal (γ^(u.2.2+1)) *
      ENNReal.ofReal (v ⟨⟨u.1.val.val,u.1.property⟩,u.2⟩)) y).trans (hMass D)
  change ENNReal.ofReal (A^x.1.val) * ENNReal.ofReal (γ^(x.2.2+1)) *
    ENNReal.ofReal (v x) ≤ ENNReal.ofReal B at h
  rw [← ENNReal.ofReal_mul (pow_nonneg hA.le _), ← ENNReal.ofReal_mul (by positivity)] at h
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm]
  exact (ENNReal.ofReal_le_ofReal_iff hB).mp h

end TiltedIsing.Impl.Reference
