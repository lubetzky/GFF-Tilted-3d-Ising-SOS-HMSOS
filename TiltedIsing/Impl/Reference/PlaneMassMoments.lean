-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLabelSum
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Tactic

/-! # Displacement moments from the planar Steiner mass -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The planar Steiner weight of a finite position tuple dominates every
pairwise squared displacement when its spatial exponent is nonnegative. -/
theorem steinerTupleWeight_pair_sq_le {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) (i j : I) :
    ‖x i - x j‖ ^ 2 ≤ referenceUV_steinerTupleWeight κ x := by
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact ⟨x i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
  have hi : x i ∈ X := Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
  have hj : x j ∈ X := Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  have hdist : ‖x i - x j‖ ≤ Metric.diam (X : Set (ℝ × ℝ)) := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hi hj
  have hdiam : 0 ≤ Metric.diam (X : Set (ℝ × ℝ)) := Metric.diam_nonneg
  have hlen : 0 ≤ referenceUV_steinerLength X :=
    referenceUV_steinerLength_nonneg X hX
  have hexp : 1 ≤ Real.exp (2 * κ * referenceUV_steinerLength X) := by
    calc
      1 = Real.exp 0 := by simp
      _ ≤ Real.exp (2 * κ * referenceUV_steinerLength X) :=
        Real.exp_le_exp.mpr (by positivity)
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
  calc
    ‖x i - x j‖ ^ 2 ≤ Metric.diam (X : Set (ℝ × ℝ)) ^ 2 := by
      exact (sq_le_sq₀ (norm_nonneg _) hdiam).2 hdist
    _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 := by nlinarith
    _ ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 *
        Real.exp (2 * κ * referenceUV_steinerLength X) := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hexp
          (sq_nonneg (1 + Metric.diam (X : Set (ℝ × ℝ))))

/-- The planar Steiner weight is at least one. -/
theorem steinerWeight_one_le {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (x : I → ℝ × ℝ) :
    1 ≤ referencePlanar_steinerWeight κ x := by
  classical
  let X := Finset.univ.image x
  have hX : X.Nonempty := by
    obtain ⟨i₀⟩ := ‹Nonempty I›
    exact ⟨x i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, rfl⟩⟩
  have hdiam : 0 ≤ Metric.diam (X : Set (ℝ × ℝ)) := Metric.diam_nonneg
  have hlen : 0 ≤ referenceUV_steinerLength X := referenceUV_steinerLength_nonneg X hX
  have hpoly : 1 ≤ (1 + Metric.diam (X : Set (ℝ × ℝ))) ^ 2 := by nlinarith
  have hexp : 1 ≤ Real.exp (2 * κ * referenceUV_steinerLength X) :=
    Real.one_le_exp (mul_nonneg (mul_nonneg (by norm_num) hκ) hlen)
  unfold referencePlanar_steinerWeight
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
  exact one_le_mul_of_one_le_of_one_le hpoly hexp

/-- Finite planar Steiner mass implies finite total variation. -/
theorem variation_univ_lt_top_of_steinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ x ∂U.variation < ⊤) :
    U.variation Set.univ < ⊤ := by
  calc
    U.variation Set.univ = ∫⁻ x, (1 : ℝ≥0∞) ∂U.variation := by simp
    _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ x ∂U.variation :=
      lintegral_mono fun x => steinerWeight_one_le κ hκ x
    _ < ⊤ := hMass

/-- Finite Steiner-weighted variation of a planar row supplies all its
second displacement moments. This is the moment input needed by the
quadratic and slope branches of the plane trim. -/
theorem integrable_pair_sq_of_steinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ x ∂U.variation < ⊤)
    (i j : I) :
    Integrable (fun x : I → ℝ × ℝ => ‖x i - x j‖ ^ 2) U.variation := by
  have hWeightMeas : Measurable (referencePlanar_steinerWeight (I := I) κ) :=
    referencePlanar_steinerWeight_measurable κ
  have hWeightInt : Integrable
      (fun x : I → ℝ × ℝ => referenceUV_steinerTupleWeight κ x) U.variation := by
    have hWeightAEM : AEMeasurable (referencePlanar_steinerWeight (I := I) κ) U.variation :=
      hWeightMeas.aemeasurable
    have hToReal := integrable_toReal_of_lintegral_ne_top hWeightAEM (ne_of_lt hMass)
    have hEq (x : I → ℝ × ℝ) :
        (referencePlanar_steinerWeight κ x).toReal = referenceUV_steinerTupleWeight κ x := by
      rw [referencePlanar_steinerWeight]
      exact ENNReal.toReal_ofReal (by
        unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
        positivity)
    exact hToReal.congr (Filter.Eventually.of_forall hEq)
  have hMeas : Measurable (fun x : I → ℝ × ℝ => ‖x i - x j‖ ^ 2) := by
    fun_prop
  have hbound (x : I → ℝ × ℝ) :
      ‖‖x i - x j‖ ^ 2‖ ≤ referenceUV_steinerTupleWeight κ x := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact steinerTupleWeight_pair_sq_le κ hκ x i j
  exact hWeightInt.mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The same mass also makes every first displacement moment integrable; this is the domination
needed to differentiate the quadratic plane readout term by term. -/
theorem integrable_pair_norm_of_steinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ : ℝ) (hκ : 0 ≤ κ) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ x ∂U.variation < ⊤)
    (i j : I) :
    Integrable (fun x : I → ℝ × ℝ => ‖x i - x j‖) U.variation := by
  have hFinite := variation_univ_lt_top_of_steinerMass κ hκ U hMass
  letI : IsFiniteMeasure U.variation := ⟨hFinite⟩
  have hSq := integrable_pair_sq_of_steinerMass κ hκ U hMass i j
  have hDom : Integrable
      (fun x : I → ℝ × ℝ => (1 : ℝ) + ‖x i - x j‖ ^ 2) U.variation :=
    (integrable_const (1 : ℝ)).add hSq
  have hMeas : Measurable (fun x : I → ℝ × ℝ => ‖x i - x j‖) := by fun_prop
  have hbound (x : I → ℝ × ℝ) :
      ‖‖x i - x j‖‖ ≤ (1 : ℝ) + ‖x i - x j‖ ^ 2 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x i - x j‖ - (1 / 2 : ℝ))]
  exact hDom.mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The squared displacement bound in the engineering coordinates used by the plane mass. -/
theorem steinerTupleWeight_scaled_pair_sq_le {I : Type*} [Fintype I] [Nonempty I]
    (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 < r) (x : I → ℝ × ℝ) (i j : I) :
    r ^ 2 * ‖x i - x j‖ ^ 2 ≤ referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
  have h := steinerTupleWeight_pair_sq_le κ hκ (fun k => r • x k) i j
  have hsub : r • x i - r • x j = r • (x i - x j) := by rw [smul_sub]
  rw [hsub, norm_smul, Real.norm_of_nonneg hr.le] at h
  simpa only [mul_pow] using h

/-- Finite scaled Steiner mass implies finite total variation. -/
theorem variation_univ_lt_top_of_scaledSteinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ r : ℝ) (hκ : 0 ≤ κ) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂U.variation < ⊤) :
    U.variation Set.univ < ⊤ := by
  calc
    U.variation Set.univ = ∫⁻ x, (1 : ℝ≥0∞) ∂U.variation := by simp
    _ ≤ ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂U.variation :=
      lintegral_mono fun x => steinerWeight_one_le κ hκ (fun i => r • x i)
    _ < ⊤ := hMass

/-- Finite weighted mass at scaled plane positions implies integrable squared displacement at the
unscaled positions, with the engineering factor absorbed by `r⁻²`. -/
theorem integrable_pair_sq_of_scaledSteinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 < r) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂U.variation < ⊤)
    (i j : I) :
    Integrable (fun x : I → ℝ × ℝ => ‖x i - x j‖ ^ 2) U.variation := by
  have hWeightMeas : Measurable
      (fun x : I → ℝ × ℝ => referencePlanar_steinerWeight κ (fun k => r • x k)) := by
    exact (referencePlanar_steinerWeight_measurable κ).comp (by fun_prop)
  have hWeightInt : Integrable
      (fun x : I → ℝ × ℝ => referenceUV_steinerTupleWeight κ (fun k => r • x k)) U.variation := by
    have hToReal := integrable_toReal_of_lintegral_ne_top hWeightMeas.aemeasurable (ne_of_lt hMass)
    have hEq (x : I → ℝ × ℝ) :
        (referencePlanar_steinerWeight κ (fun k => r • x k)).toReal =
          referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
      rw [referencePlanar_steinerWeight]
      exact ENNReal.toReal_ofReal (by
        unfold referenceUV_steinerTupleWeight referenceUV_steinerWeight
        positivity)
    exact hToReal.congr (Filter.Eventually.of_forall hEq)
  have hMeas : Measurable (fun x : I → ℝ × ℝ => ‖x i - x j‖ ^ 2) := by fun_prop
  have hpoint (x : I → ℝ × ℝ) :
      ‖x i - x j‖ ^ 2 ≤ (r ^ 2)⁻¹ * referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
    have hScaled := steinerTupleWeight_scaled_pair_sq_le κ r hκ hr x i j
    have hprod : ‖x i - x j‖ ^ 2 * r ^ 2 ≤
        referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
      rw [mul_comm]
      exact hScaled
    have hdiv := (le_div_iff₀ (sq_pos_of_pos hr)).2 hprod
    rw [div_eq_mul_inv, mul_comm] at hdiv
    exact hdiv
  have hbound (x : I → ℝ × ℝ) :
      ‖‖x i - x j‖ ^ 2‖ ≤ (r ^ 2)⁻¹ * referenceUV_steinerTupleWeight κ (fun k => r • x k) := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpoint x
  exact (hWeightInt.const_mul ((r ^ 2)⁻¹)).mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

/-- The scaled Steiner mass also supplies the corresponding first displacement moment. -/
theorem integrable_pair_norm_of_scaledSteinerMass {I : Type*} [Fintype I] [Nonempty I]
    (κ r : ℝ) (hκ : 0 ≤ κ) (hr : 0 < r) (U : VectorMeasure (I → ℝ × ℝ) ℂ)
    (hMass : ∫⁻ x, referencePlanar_steinerWeight κ (fun i => r • x i) ∂U.variation < ⊤)
    (i j : I) :
    Integrable (fun x : I → ℝ × ℝ => ‖x i - x j‖) U.variation := by
  have hFinite := variation_univ_lt_top_of_scaledSteinerMass κ r hκ U hMass
  letI : IsFiniteMeasure U.variation := ⟨hFinite⟩
  have hSq := integrable_pair_sq_of_scaledSteinerMass κ r hκ hr U hMass i j
  have hDom : Integrable
      (fun x : I → ℝ × ℝ => (1 : ℝ) + ‖x i - x j‖ ^ 2) U.variation :=
    (integrable_const (1 : ℝ)).add hSq
  have hMeas : Measurable (fun x : I → ℝ × ℝ => ‖x i - x j‖) := by fun_prop
  have hbound (x : I → ℝ × ℝ) :
      ‖‖x i - x j‖‖ ≤ (1 : ℝ) + ‖x i - x j‖ ^ 2 := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (‖x i - x j‖ - (1 / 2 : ℝ))]
  exact hDom.mono' hMeas.aestronglyMeasurable
    (Filter.Eventually.of_forall hbound)

end TiltedIsing.Impl.Reference.Packet7R1
