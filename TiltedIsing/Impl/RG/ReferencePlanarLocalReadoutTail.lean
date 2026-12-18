-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWeightedDifference
public import TiltedIsing.Impl.RG.ReferencePlanarSteinerComparison
import Mathlib.Tactic

/-! # Far part of the O4(iii) local comparison

GMT20 (6.37) and Appendix B use the constant and displacement tests in
the local readout. The far part of their comparison follows from a
common positive Steiner reserve for the two lifted measures.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG

/-- For the local mass and slope tests, only the difference on close lifts
needs a separate comparison. The far part is bounded by the individual
weighted variations and the stated stretched exponential. -/
theorem referencePlanar_localMoment_sub_le_of_close_and_steiner
    {I : Type*} [Fintype I] [Nonempty I]
    (μT μP : VectorMeasure (I → ℝ × ℝ) ℂ)
    (f : (I → ℝ × ℝ) → ℝ) (hT : μT.Integrable f) (hP : μP.Integrable f)
    (κ R Bclose Btail : ℝ) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (hclose₀ : 0 ≤ Bclose) (htail₀ : 0 ≤ Btail)
    (hf : ∀ x, ‖f x‖ ≤ 1 + Metric.diam (Set.range x))
    (hclose : (∫⁻ x in {x | ∀ i j, dist (x i) (x j) ≤ R}, ‖f x‖ₑ
      ∂(μT - μP).variation) ≤ ENNReal.ofReal Bclose)
    (htail : (∫⁻ x, referencePlanar_steinerWeight κ x ∂(μT.variation + μP.variation)) ≤
      ENNReal.ofReal Btail) :
    ‖referenceTorus_localMoment μT f - referenceTorus_localMoment μP f‖ ≤
      Bclose + Real.exp (-2 * κ * √R) * Btail := by
  classical
  let close : Set (I → ℝ × ℝ) := {x | ∀ i j, dist (x i) (x j) ≤ R}
  have hm : MeasurableSet close := by
    have he : close = ⋂ i : I, ⋂ j : I, {x | dist (x i) (x j) ≤ R} := by
      ext x
      simp [close]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
      measurableSet_le ((measurable_pi_apply i).dist (measurable_pi_apply j)) measurable_const
  let q := Real.exp (-2 * κ * √R)
  have hq : 0 < q := Real.exp_pos _
  have hfar (x : I → ℝ × ℝ) (hx : x ∈ closeᶜ) :
      ‖f x‖ₑ ≤ ENNReal.ofReal q * referencePlanar_steinerWeight κ x := by
    have hn : ¬ ∀ i j, dist (x i) (x j) ≤ R := hx
    push_neg at hn
    obtain ⟨i, j, hij⟩ := hn
    let X := Finset.univ.image x
    have hX : (X : Set (ℝ × ℝ)) = Set.range x := by ext y; simp [X]
    have hlen : √R ≤ referenceUV_steinerLength X :=
      (Real.sqrt_le_sqrt hij.le).trans (referenceUV_sqrt_dist_le_steinerLength
        (Finset.mem_image_of_mem x (Finset.mem_univ i))
        (Finset.mem_image_of_mem x (Finset.mem_univ j)))
    have he : 1 ≤ q * Real.exp (2 * κ * referenceUV_steinerLength X) := by
      dsimp only [q]
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hκ (sub_nonneg.mpr hlen)])
    have hd : 0 ≤ Metric.diam (X : Set (ℝ × ℝ)) := Metric.diam_nonneg
    rw [← ofReal_norm, referencePlanar_steinerWeight, ← ENNReal.ofReal_mul hq.le]
    apply ENNReal.ofReal_le_ofReal
    unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
    change ‖f x‖ ≤ q * ((1 + Metric.diam (X : Set (ℝ × ℝ)))^2 *
      Real.exp (2 * κ * referenceUV_steinerLength X))
    calc
      _ ≤ 1 + Metric.diam (X : Set (ℝ × ℝ)) := hX ▸ hf x
      _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ)))^2 :=
        by nlinarith [sq_nonneg (Metric.diam (X : Set (ℝ × ℝ)))]
      _ ≤ _ := by rw [mul_left_comm]; exact le_mul_of_one_le_right (by positivity) he
  apply referenceTorus_localMoment_sub_le_of_weightedVariation μT μP f (fun x => ‖f x‖)
    (Bclose + q * Btail) (by positivity) hT hP (fun _ => le_rfl)
  simp_rw [ofReal_norm]
  rw [← lintegral_add_compl _ hm, ENNReal.ofReal_add hclose₀ (by positivity),
    ENNReal.ofReal_mul hq.le]
  apply add_le_add hclose
  refine (setLIntegral_mono' hm.compl hfar).trans ?_
  rw [lintegral_const_mul _ (referencePlanar_steinerWeight_measurable κ)]
  apply mul_le_mul' le_rfl
  exact (lintegral_mono' (Measure.restrict_le_self.trans VectorMeasure.variation_sub_le)
    le_rfl).trans htail

/-- A uniform finite-cutoff estimate for the local difference survives
ultraviolet removal when both weighted variation errors vanish. -/
theorem referencePlanar_localMoment_sub_le_of_cutoffBounds
    {X : Type*} [MeasurableSpace X]
    (μT μP : VectorMeasure X ℂ) (T P : ℕ → VectorMeasure X ℂ)
    (f w : X → ℝ) (hf : ∀ x, ‖f x‖ ≤ w x)
    (hT : μT.Integrable f) (hP : μP.Integrable f)
    (hTF : ∀ n, (T n).Integrable f) (hPF : ∀ n, (P n).Integrable f)
    (aT aP : ℕ → ℝ) (hTa : ∀ n, 0 ≤ aT n) (hPa : ∀ n, 0 ≤ aP n)
    (haT : Tendsto aT atTop (𝓝 0)) (haP : Tendsto aP atTop (𝓝 0))
    (hWT : ∀ n, (∫⁻ x, ENNReal.ofReal (w x) ∂(T n-μT).variation) ≤ ENNReal.ofReal (aT n))
    (hWP : ∀ n, (∫⁻ x, ENNReal.ofReal (w x) ∂(P n-μP).variation) ≤ ENNReal.ofReal (aP n))
    (B : ℝ) (hB : ∀ n, ‖referenceTorus_localMoment (T n) f -
      referenceTorus_localMoment (P n) f‖ ≤ B) :
    ‖referenceTorus_localMoment μT f - referenceTorus_localMoment μP f‖ ≤ B := by
  have hlim (ν : VectorMeasure X ℂ) (W : ℕ → VectorMeasure X ℂ)
      (hν : ν.Integrable f) (hW : ∀ n, (W n).Integrable f)
      (a : ℕ → ℝ) (ha₀ : ∀ n, 0 ≤ a n) (ha : Tendsto a atTop (𝓝 0))
      (hvar : ∀ n, (∫⁻ x, ENNReal.ofReal (w x) ∂(W n-ν).variation) ≤ ENNReal.ofReal (a n)) :
      Tendsto (fun n => referenceTorus_localMoment (W n) f) atTop
        (𝓝 (referenceTorus_localMoment ν f)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun n => dist_nonneg) (fun n => ?_) ha
    rw [dist_eq_norm]
    exact referenceTorus_localMoment_sub_le_of_weightedVariation (W n) ν
      f w (a n) (ha₀ n) (hW n) hν hf (hvar n)
  have ht := hlim μT T hT hTF aT hTa haT hWT
  have hp := hlim μP P hP hPF aP hPa haP hWP
  exact le_of_tendsto (ht.sub hp).norm (Eventually.of_forall hB)

end TiltedIsing.Impl.RG
