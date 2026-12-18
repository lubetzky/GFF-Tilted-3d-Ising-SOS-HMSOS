-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVCoefficientLimit
public import Mathlib.MeasureTheory.VectorMeasure.TotalVariation
import Mathlib.Tactic

/-! # Combining geometric cutoff removal with the uniform volume limit

All estimates use total variation on the same signed coefficient
measures. A geometric UV estimate uniform in the parameter passes to
the planar finite-cutoff measures via the fixed-cutoff volume limit.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

private theorem four_step_etvDist_le {X : Type*} [MeasurableSpace X]
    (A B C D E : VectorMeasure X ℂ) :
    VectorMeasure.etvDist A E ≤ VectorMeasure.etvDist A B +
      (VectorMeasure.etvDist B C + (VectorMeasure.etvDist C D + VectorMeasure.etvDist D E)) :=
  (VectorMeasure.etvDist_triangle A B E).trans (add_le_add le_rfl
    ((VectorMeasure.etvDist_triangle B C E).trans
      (add_le_add le_rfl (VectorMeasure.etvDist_triangle C D E))))

/-- The two limits are uniform over the parameter whenever the
finite-cutoff volume convergence and the geometric UV error are
uniform over it. The plane approximants inherit a geometric rate. -/
theorem uniform_volume_limit_of_geometric {Width Side X : Type*} [MeasurableSpace X]
    {l : Filter Side} [l.NeBot]
    (W : Width → Side → ℕ → VectorMeasure X ℂ)
    (U : Width → Side → VectorMeasure X ℂ)
    (P : Width → ℕ → VectorMeasure X ℂ)
    (A θ : ℝ≥0∞) (hA : A ≠ ⊤) (hθ : θ < 1)
    (hUV : ∀ w L N, VectorMeasure.etvDist (W w L N) (U w L) ≤ A*θ^N)
    (hperiod : ∀ N (η : ℝ≥0∞), 0 < η →
      ∀ᶠ L in l, ∀ w, VectorMeasure.etvDist (P w N) (W w L N) ≤ η) :
    ∃ V : Width → VectorMeasure X ℂ,
      (∀ w N, VectorMeasure.etvDist (P w N) (V w) ≤ (2*A)*(1-θ)⁻¹*θ^N) ∧
      ∀ η : ℝ≥0∞, 0 < η → ∀ᶠ L in l, ∀ w, VectorMeasure.etvDist (U w L) (V w) ≤ η := by
  classical
  have hper (w N) : Tendsto (fun L => VectorMeasure.etvDist (P w N) (W w L N)) l (𝓝 0) :=
    ENNReal.tendsto_nhds_zero.mpr fun η hη => (hperiod N η hη).mono fun L hL => hL w
  have hAdj (w : Width) (N : ℕ) : VectorMeasure.etvDist (P w (N+1)) (P w N) ≤ (2*A)*θ^N := by
    let d := A*θ^N
    have hleft (L : Side) : VectorMeasure.etvDist (W w L (N+1)) (U w L) ≤ d := by
      refine (hUV w L (N+1)).trans ?_
      rw [pow_succ]
      exact mul_le_mul' le_rfl (mul_le_of_le_one_right' hθ.le)
    have hb (L : Side) : VectorMeasure.etvDist (P w (N+1)) (P w N) ≤
        VectorMeasure.etvDist (P w (N+1)) (W w L (N+1)) +
          (d+d) + VectorMeasure.etvDist (P w N) (W w L N) := by
      refine (four_step_etvDist_le (P w (N+1)) (W w L (N+1)) (U w L) (W w L N) (P w N)).trans ?_
      rw [VectorMeasure.etvDist_comm (U w L) (W w L N),
      VectorMeasure.etvDist_comm (W w L N) (P w N)]
      exact (add_le_add le_rfl (add_le_add (hleft L) (add_le_add (hUV w L N) le_rfl))).trans_eq
        (by ac_rfl)
    have hlim : Tendsto (fun L => VectorMeasure.etvDist (P w (N+1)) (W w L (N+1)) +
        (d+d) + VectorMeasure.etvDist (P w N) (W w L N)) l (𝓝 (d+d)) := by
      simpa only [zero_add, add_zero] using
        ((hper w (N+1)).add (tendsto_const_nhds (x := d+d))).add (hper w N)
    exact (le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hb)).trans_eq
      (by rw [← two_mul]; unfold d; rw [mul_assoc])
  have hcut (w : Width) (N : ℕ) :
      (∫⁻ _x, (1 : ℝ≥0∞) ∂(P w (N+1) - P w N).variation) ≤ (2*A)*θ^N := by
    rw [lintegral_one]
    exact hAdj w N
  have hfinite : 2*A ≠ ⊤ := ENNReal.mul_ne_top (by finiteness) hA
  have hchoose (w : Width) : ∃ V, ∀ N,
      VectorMeasure.etvDist (P w N) V ≤ (2*A)*(1-θ)⁻¹*θ^N := by
    obtain ⟨V,hV⟩ := referenceUV_weightedCoefficient_limit_of_cutoff_increments (P w)
      (fun _ => (1 : ℝ≥0∞)) (fun _ => le_rfl) (2*A) θ hfinite hθ (hcut w)
    refine ⟨V,fun N => ?_⟩
    have hl := hV N
    rw [lintegral_one] at hl
    rw [VectorMeasure.etvDist_comm]
    exact hl.trans_eq (by ac_rfl)
  choose V hV using hchoose
  refine ⟨V,hV,?_⟩
  intro η hη
  let B := (2*A)*(1-θ)⁻¹
  have hB : B ≠ ⊤ := by
    unfold B
    apply ENNReal.mul_ne_top hfinite
    rw [← ENNReal.tsum_geometric]
    exact (tsum_geometric_lt_top.mpr hθ).ne
  have hgeom := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hθ
  have hsmall : Tendsto (fun N : ℕ => A*θ^N + B*θ^N) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul hgeom (Or.inr hA)).add
        (ENNReal.Tendsto.const_mul hgeom (Or.inr hB))
  have hη' : 0 < η/2 := ENNReal.div_pos hη.ne' (by norm_num)
  obtain ⟨N, hN⟩ := (hsmall.eventually (gt_mem_nhds hη')).exists
  filter_upwards [hperiod N (η/2) hη'] with L hL w
  calc
    VectorMeasure.etvDist (U w L) (V w) ≤
        VectorMeasure.etvDist (U w L) (W w L N) +
          (VectorMeasure.etvDist (W w L N) (P w N) + VectorMeasure.etvDist (P w N) (V w)) :=
      (VectorMeasure.etvDist_triangle _ _ _).trans
        (add_le_add le_rfl (VectorMeasure.etvDist_triangle _ _ _))
    _ ≤ A*θ^N + (η/2 + B*θ^N) := by
      rw [VectorMeasure.etvDist_comm (U w L) (W w L N),
      VectorMeasure.etvDist_comm (W w L N) (P w N)]
      exact add_le_add (hUV w L N) (add_le_add (hL w) (hV w N))
    _ = (A*θ^N+B*θ^N)+η/2 := by ac_rfl
    _ ≤ η := (add_le_add hN.le le_rfl).trans_eq (ENNReal.add_halves η)

end TiltedIsing.Impl.Reference
