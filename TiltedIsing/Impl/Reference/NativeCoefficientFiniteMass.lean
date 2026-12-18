-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeCoefficientLift
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticeScaledRow
import TiltedIsing.Impl.Reference.LatticeTorusReconstruction
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePhysicalRow
import Mathlib.Tactic

/-! # Finite mass of the native coefficient lift at fixed period -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG GMT20Parameters Packet7R1

private theorem torusSteinerWeight_zeroExponent_le {I : Type*} [Fintype I]
    (T : ℝ) [Fact (0 < T)] (x : I → ℝ × ℝ) :
    referenceUV_torusSteinerWeight T 0 x ≤
      ENNReal.ofReal ((1 + Metric.diam (Set.univ : Set (ReferenceUVSquareTorus T)))^2) := by
  classical
  unfold referenceUV_torusSteinerWeight referenceUV_steinerTupleWeight referenceUV_steinerWeight
  simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ (add_nonneg zero_le_one Metric.diam_nonneg)
    (add_le_add_right (Metric.diam_mono (Set.subset_univ _)
      (isCompact_univ : IsCompact (Set.univ : Set (ReferenceUVSquareTorus T))).isBounded) _) 2

/-- At fixed positive period the per-leg sampling estimate gives finite
lattice mass from an absolutely summable continuum variation budget.
The full torus diameter controls the polynomial spatial factor with a
constant independent of the row degree. The degree budget on the input
pays for the sampling cost before summing the labels. -/
theorem packet7C3NativeCoefficientLift_finiteMass_of_variation
    {I : Type*} (G : AdaptedInfraredCutoffData) (j : ℕ) (n : I → ℕ)
    (T ρ : ℝ) (dirs : ∀ a, Fin (n a + 1) → List (Fin 2))
    (μ : ∀ a, VectorMeasure (Fin (n a + 1) → ℝ × ℝ) ℂ)
    [∀ a, IsFiniteMeasure (μ a).variation] (B : ℝ≥0)
    (hT : 0 < infraredScale G.shell j * T)
    (hrows : ∀ x : ℝ × ℝ,
      (∑' z : ℤ × ℤ, ENNReal.ofReal (referenceUV_steinerEdgeWeight 0
        (infraredScale G.shell j • x) (infraredScale G.shell j • rgIntegerDisplacement z)) *
        ‖packet7C3NativeP G j (x - rgIntegerDisplacement z)‖ₑ) ≤ (B : ℝ≥0∞))
    (hpin : ∀ a, ∀ᵐ x ∂(μ a).variation, x 0 = 0) :
    let r := infraredScale G.shell j
    let E a := ENNReal.ofReal (((B : ℝ) * ρ)^(n a+1) * (Real.sqrt r)^(n a+1) *
        r^(ordinaryJetOrder (dirs a)) / r^2)
    (∑' a, E a * (μ a).variation Set.univ) < ⊤ →
    nativeJetFamilyMassAt (fun a => n a + 1) T 0 ρ r r dirs
      (packet7C3NativeCoefficientLift G j n μ) < ⊤ := by
  intro r E hBudget
  let periodPositive : Fact (0 < r*T) := ⟨hT⟩
  let e := (nativeUVC3PositionEquiv (packet7C3Parameters G)
    (packet7InitialRadius G / 2) (packet7C3PositionScale_pos G)).symm
  let ν a := (μ a).map (fun x => e ∘ x)
  let finiteRows (a : I) : IsFiniteMeasure (ν a).variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_map_le
  have hνpin (a : I) : ∀ᵐ x ∂(ν a).variation, x 0 = 0 :=
    referencePlanar_positionMap_pin e 0 (μ a) (hpin a)
  let C := ENNReal.ofReal ((1 + Metric.diam (Set.univ : Set (ReferenceUVSquareTorus (r*T))))^2)
  refine (packet7C3NativeCoefficientLift_mass_le G j n T 0 ρ r dirs μ B le_rfl hrows hνpin).trans_lt ?_
  refine (ENNReal.tsum_le_tsum (g := fun a => C * (E a * (μ a).variation Set.univ))
    fun a => ?_).trans_lt ?_
  · have hV : (ν a).variation Set.univ ≤ (μ a).variation Set.univ := by
      have hm : Measurable (fun x : Fin (n a+1) → ℝ × ℝ => e ∘ x) :=
        Measurable.of_eval fun i => e.continuous.measurable.comp (measurable_pi_apply i)
      refine ((Measure.le_iff.mp VectorMeasure.variation_map_le _ MeasurableSet.univ)
        : (ν a).variation Set.univ ≤ _).trans_eq ?_
      rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]
    change E a * (∫⁻ x, referenceUV_torusSteinerWeight (r*T) 0 (fun i => r • x i)
      ∂(ν a).variation) ≤ _
    calc
      _ ≤ E a * ∫⁻ _ : Fin (n a+1) → ℝ × ℝ, C ∂(ν a).variation :=
        mul_le_mul' le_rfl (lintegral_mono fun _ => torusSteinerWeight_zeroExponent_le (r*T) _)
      _ = C * (E a * (ν a).variation Set.univ) := by rw [lintegral_const]; ac_rfl
      _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl hV)
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBudget

/-- Each pinned finite continuum row has absolutely summable P-composed
coefficients on the integer-address lattice. This is the rowwise
summability premise in the selected retained Fourier identity. -/
theorem packet7C3NativePComposition_summable_of_pinned
    (G : AdaptedInfraredCutoffData) (j n : ℕ)
    (μ : VectorMeasure (Fin (n + 1) → ℝ × ℝ) ℂ) [IsFiniteMeasure μ.variation]
    (hpin : ∀ᵐ x ∂μ.variation, x 0 = 0) :
    Summable (fun y : RGAnchoredPositionTuple n => ‖packet7C3NativePComposition G j μ y‖) := by
  obtain ⟨B, hB, κ, hκ, H⟩ := nativeUVC3_f54ScaledRow_bound
  let periodPositive : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let r := infraredScale G.shell j
  have hWeighted := packet7C3NativePComposition_torusWeight_le G j n r 1 0 le_rfl B
    (H G j 0 le_rfl hκ.le) μ hpin
  let C := ENNReal.ofReal ((1 + Metric.diam (Set.univ : Set (ReferenceUVSquareTorus 1)))^2)
  have hμ : (∫⁻ x, referenceUV_torusSteinerWeight 1 0 (fun i => r • x i) ∂μ.variation) < ⊤ := by
    refine (lintegral_mono (g := fun _ => C) fun _ => torusSteinerWeight_zeroExponent_le 1 _).trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  apply tsum_enorm_ne_top_iff_summable_norm.mp
  apply ne_of_lt
  refine ((ENNReal.tsum_le_tsum fun y => ?_).trans hWeighted).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hB.lt_top) hμ)
  exact le_mul_of_one_le_left' (referenceUV_torusSteinerWeight_one_le 1 0 le_rfl _)

end TiltedIsing.Impl.Reference
