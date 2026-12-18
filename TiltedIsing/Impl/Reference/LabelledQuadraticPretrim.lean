-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.LabelledNorm
public import TiltedIsing.Impl.Reference.LabelledQuadraticFirstTrim
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Tactic

/-! # Pinned quadratic Taylor measures in pretrim units -/

public section

open MeasureTheory
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- Place the displacement on the moving field, with the first field pinned at zero. -/
@[expose] def nativeQuadraticJetPin (y : ℝ × ℝ) : (Fin 2 ⊕ Fin 0) → ℝ × ℝ :=
  Sum.elim ![0,y] Fin.elim0

private theorem nativeQuadraticJetPin_measurableEmbedding :
    MeasurableEmbedding nativeQuadraticJetPin := by
  apply Continuous.measurableEmbedding
  · apply continuous_pi
    rintro (i | i)
    · fin_cases i
      · exact continuous_const
      · exact continuous_id
    · exact Fin.elim0 i
  · intro x y h
    exact congrFun h (.inl 1)

private theorem torusWeight_pair (T κ : ℝ) [Fact (0 < T)]
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ x = ENNReal.ofReal
      (referenceUV_steinerEdgeWeight κ (referenceUV_toSquareTorus T (x (.inl 1)))
        (referenceUV_toSquareTorus T (x (.inl 0)))) := by
  classical
  let a := referenceUV_toSquareTorus T (x (.inl 1))
  let b := referenceUV_toSquareTorus T (x (.inl 0))
  have h : Finset.univ.image (fun i => referenceUV_toSquareTorus T (x i)) = {a,b} := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      rcases i with i | i
      · fin_cases i
        · exact Or.inr rfl
        · exact Or.inl rfl
      · exact Fin.elim0 i
    · rintro (rfl | rfl)
      · exact ⟨.inl 1,rfl⟩
      · exact ⟨.inl 0,rfl⟩
  rw [referenceUV_torusSteinerWeight, referenceUV_steinerTupleWeight, h, referenceUV_steinerWeight,
    referenceUV_steinerLength_pair, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair,
    referenceUV_steinerEdgeWeight]

private theorem pin_weight_le (T κ : ℝ) [Fact (0 < T)] (hκ : 0 ≤ κ) (y : ℝ × ℝ) :
    referenceUV_torusSteinerWeight T κ (nativeQuadraticJetPin y) ≤
      ENNReal.ofReal (referenceUV_steinerEdgeWeight κ y 0) := by
  rw [torusWeight_pair]
  apply ENNReal.ofReal_le_ofReal
  have h : ‖referenceUV_toSquareTorus T y‖ ≤ ‖y‖ := by
    rw [Prod.norm_def, Prod.norm_def]
    exact max_le_max (QuotientAddGroup.norm_mk_le_norm (m := y.1))
      (QuotientAddGroup.norm_mk_le_norm (m := y.2))
  simp only [referenceUV_steinerEdgeWeight, nativeQuadraticJetPin, Sum.elim_inl,
    Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm, sub_zero]
  rw [show referenceUV_toSquareTorus T 0 = 0 by
    simp [referenceUV_toSquareTorus], sub_zero]
  gcongr

private theorem pin_lintegral_le (S κ s : ℝ) [Fact (0 < S)] (hκ : 0 ≤ κ)
    (ν : VectorMeasure (ℝ × ℝ) ℂ) :
    (∫⁻ x, referenceUV_torusSteinerWeight S κ (s • x)
        ∂(ν.map nativeQuadraticJetPin).variation) ≤
      ∫⁻ y, ENNReal.ofReal (referenceUV_steinerEdgeWeight κ (s • y) 0) ∂ν.variation := by
  rw [nativeQuadraticJetPin_measurableEmbedding.variation_map,
    nativeQuadraticJetPin_measurableEmbedding.lintegral_map]
  apply lintegral_mono
  intro y
  have hy : s • nativeQuadraticJetPin y = nativeQuadraticJetPin (s • y) := by
    funext i
    rcases i with i | i
    · fin_cases i <;> simp [nativeQuadraticJetPin]
    · exact Fin.elim0 i
  change referenceUV_torusSteinerWeight S κ (s • nativeQuadraticJetPin y) ≤ _
  rw [hy]
  exact pin_weight_le S κ hκ (s • y)

/-- Each added derivative costs half the incoming radius, which pays the
inverse radius from its displacement. -/
theorem nativeQuadraticJetPin_mass_le
    (T κ ρ r : ℝ) [Fact (0 < T)] [Fact (0 < r*T)] [Fact (0 < (r/2)*T)]
    (hr : 0 < r) (hκ : 0 < κ)
    (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (k p : ℕ) (m : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℝ) (hm : Measurable m)
    (dirs out : Fin 2 → List (Fin 2)) (horder : ordinaryJetOrder out = ordinaryJetOrder dirs + p) :
    let u (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_squareCellLift T
      (referenceUV_toSquareTorus T (x (.inl 1)) - referenceUV_toSquareTorus T (x (.inl 0)))
    let ν := referencePlanar_p115_taylorJetMeasure k μ u m
    (∀ x, ‖m x‖ ≤ ‖u x‖^p) →
    ordinaryJetMass T κ ρ (r/2) (r/2) out (ν.map nativeQuadraticJetPin) ≤
      ENNReal.ofReal ((1/2 : ℝ)^p * (((2*p).factorial : ℝ) / (κ/2)^(2*p))) *
        ordinaryJetMass T κ ρ (r/2) r dirs μ := by
  intro u ν hmom
  let i : Fin 2 ⊕ Fin 0 := .inl 1
  let j : Fin 2 ⊕ Fin 0 := .inl 0
  have hmoment := selectedOrdinaryQuadraticJet_scaled_moment_le T κ r hr hκ i j μ k p m hm hmom
  have hspatial := (pin_lintegral_le ((r/2)*T) κ (r/2) hκ.le ν).trans hmoment
  unfold ordinaryJetMass
  simp only [horder, pow_add]
  refine (mul_le_mul' le_rfl hspatial).trans_eq ?_
  conv_lhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  conv_rhs => rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hrp : (r/2)^p * r⁻¹^p = (1/2 : ℝ)^p := by
    rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ hr.ne']
  calc
    _ = (ρ^2 * (Real.sqrt (r/2))^2 * (r/2)^ordinaryJetOrder dirs / (r/2)^2) *
          (((r/2)^p * r⁻¹^p) * (((2*p).factorial : ℝ) / (κ/2)^(2*p))) := by ring
    _ = _ := by rw [hrp]; ring

/-- Transport to the full coefficient space preserves the ordered bilinear test. -/
theorem nativeQuadraticJetPin_pair
    (ν : VectorMeasure (ℝ × ℝ) ℂ) (c L T : ℝ) (a : ℂ)
    (read : Alg (irDim c L) →ₗ[ℂ] ℂ) (β : Fin 2 → Bool × Bool)
    (dirs : Fin 2 → List (ℝ × ℝ)) :
    let B := ContinuousLinearMap.mul ℝ ℂ
    (∫ᵛ x, nativeOrdinaryLabelledRetainedRead c L T a read β dirs (x ∘ Sum.inl)
        ∂[B; ν.map nativeQuadraticJetPin]) =
      ∫ᵛ y, nativeOrdinaryLabelledRetainedRead c L T a read β dirs ![0,y] ∂[B; ν] := by
  intro B
  rw [nativeQuadraticJetPin_measurableEmbedding.integral_map_vectorMeasure]
  rfl

end TiltedIsing.Impl.Reference.Packet7R1
