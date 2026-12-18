-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionTorusTrimMass
import TiltedIsing.Impl.Reference.PositionPlaneConnectedTrim
import TiltedIsing.Impl.Reference.SquareChartSourceDegree
import Mathlib.Tactic

/-! # Finite mass for the actual uncontracted torus rows -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The shared torus carry is summable with the existing degree and
spatial weights. The two scalar field conversions cost their product
in the pretrim norm. -/
theorem nativePositionTorusCarry_trimmedMass_le
    {I : Type*} {f : I → ℕ} {m : ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (trim : ∀ i, NativePositionTrim (f i) m (dirs i))
    (hf : ∀ i, 0 < f i) (hEven : ∀ i, Even (f i))
    (T κ ρ R : ℝ) [Fact (0 < T)] [Fact (0 < R*T)] [Fact (0 < (R/2)*T)]
    (hκ : 0 < κ) (hρ : 0 ≤ ρ) (hR : 0 < R) (d ζ : ℂ)
    (hDiv : ‖ζ⁻¹ * d‖ ≤ 2)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin m) → ℝ × ℝ) ℂ)
    (hU : ∀ i, IsFiniteMeasure (U i).variation) :
    nativeJetFamilyMass (fun l : NativePositionTrimFamilyLabel trim => f l.1)
      T κ ρ (R/2) (R/2) (fun l => (trim l.1).directions l.2)
      (nativePositionTrimFamily trim (nativePositionTrimGeometryT T R hR) ζ
        (fun i => d^(f i/2) • U i)) ≤
        (32 : ℝ≥0∞) * ENNReal.ofReal (nativePositionTorusTrimCost κ) *
          nativeJetFamilyMass f T κ ρ R R dirs U := by
  have hFinite (i : I) : IsFiniteMeasure ((d^(f i/2)) • U i).variation := by
    let := hU i
    rw [VectorMeasure.variation_smul]
    infer_instance
  have hTrim := nativePositionTrimFamily_torus_mass_le trim hf T κ ρ R hR hκ hρ ζ
    (fun i => d^(f i/2) • U i) hFinite
  simp only [smul_smul, ← mul_pow] at hTrim
  let D := ζ⁻¹ * d
  let a := ρ * Real.sqrt (‖D‖/2)
  have ha : 0 ≤ a := mul_nonneg hρ (Real.sqrt_nonneg _)
  have haρ : a ≤ ρ := by
    have hs : Real.sqrt (‖D‖/2) ≤ 1 := (Real.sqrt_le_left (by norm_num)).2 (by linarith)
    exact mul_le_of_le_one_right hρ hs
  have hCarry : nativeJetFamilyMass f T κ ρ (R/2) R dirs (fun i => D^(f i/2) • U i) ≤
      4 * nativeJetFamilyMass f T κ ρ R R dirs U := by
    unfold nativeJetFamilyMass
    rw [← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro i
    rw [nativeJetMass_smul_eq]
    unfold nativeJetMass
    rw [← ofReal_norm, norm_pow, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_comm (‖D‖^(f i/2))]
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    apply ENNReal.ofReal_le_ofReal
    refine (nativePositionPretrim_weight_le (f i) m (ordinaryJetOrder (dirs i))
      (hEven i) ρ R hρ hR D).trans ?_
    change (4/R^2 * R^m) * ((a * Real.sqrt R)^(f i) * R^(ordinaryJetOrder (dirs i))) ≤ _
    rw [mul_pow]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha haρ _) (by positivity)) (by positivity)) (by positivity)).trans_eq ?_
    rw [pow_add]
    ring
  refine hTrim.trans ((mul_le_mul' le_rfl hCarry).trans_eq ?_)
  rw [show (32 : ℝ≥0∞) = 8*4 by norm_num]
  ac_rfl

end TiltedIsing.Impl.Reference.Packet7R1
