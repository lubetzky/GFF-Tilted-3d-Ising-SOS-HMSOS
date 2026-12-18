-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitDisplacementTightness
import TiltedIsing.Impl.Transfer.PhysicalReconstructionTailPlane

/-! # Limiting HMSOS displacement moments

§6.3.1 [`sec:hmsos-reconstruction`]. The layer-cake integral extracts a uniform temperature
factor from the two exponential bounds on integer displacements.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

/-- The two source tail terms imply all positive moments, with a single
temperature decay rate and a prefactor depending on the moment order. -/
theorem hmsosDisplacement_moments_of_limit_tail
    (C c p : ℝ) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ β : ℝ, 1 ≤ β →
      ∀ μ : ProbabilityMeasure ℤ,
        (∀ r : ℕ, 1 ≤ r → (μ : Measure ℤ) {a | (r : ℤ) ≤ |a|} ≤
          ENNReal.ofReal (C * Real.exp (-c * β * r) +
            C * Real.exp (-c * witnessBudget β * r))) →
        Integrable (fun a : ℤ => |(a : ℝ)| ^ p) (μ : Measure ℤ) ∧
        (∫ a : ℤ, |(a : ℝ)| ^ p ∂(μ : Measure ℤ)) ≤
          Cp * Real.exp (-(c / 4) * witnessBudget β) := by
  let kernel (t : ℝ) := t ^ (p - 1) * Real.exp (-(c / 4) * t)
  let I := ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (kernel t)
  have hk : IntegrableOn kernel (Set.Ioi (0 : ℝ)) := by
    simpa only [kernel, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p - 1) (b := c / 4)
        (by linarith) one_pos (by positivity))
  have hk0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] kernel := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hI : I ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable hk0).mpr hk
  refine ⟨1 + p * (2 * C) * I.toReal, by positivity, ?_⟩
  intro β hβ μ htail
  let f (a : ℤ) : ℝ := |(a : ℝ)|
  let b := 2 * C * Real.exp (-(c / 4) * witnessBudget β)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hf : Measurable f := measurable_of_countable _
  have hf0 (a : ℤ) : 0 ≤ f a := abs_nonneg _
  have hm := lintegral_rpow_eq_lintegral_meas_le_mul (μ : Measure ℤ)
    (Eventually.of_forall hf0) hf.aemeasurable hp
  have hB : 1 ≤ witnessBudget β := by
    unfold witnessBudget witnessPowerScale
    exact (Real.one_le_rpow hβ (by norm_num)).trans (Nat.le_ceil _)
  have hβB : witnessBudget β ≤ 2 * β := by
    unfold witnessBudget witnessPowerScale
    rw [← Real.sqrt_eq_rpow]
    have hs : Real.sqrt β ≤ β := by
      have hs₀ := Real.sqrt_nonneg β
      have hsq := Real.sq_sqrt (show 0 ≤ β by linarith)
      nlinarith
    have hc := Nat.ceil_lt_add_one (Real.sqrt_nonneg β)
    linarith
  have hreal (t : ℝ) (ht : 0 < t) :
      (μ : Measure ℤ) {a | t ≤ f a} ≤
        ENNReal.ofReal (b * Real.exp (-(c / 4) * t)) := by
    let r := ⌈t⌉₊
    have hr : 1 ≤ r := Nat.one_le_ceil_iff.mpr ht
    have htr : t ≤ (r : ℝ) := Nat.le_ceil _
    have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have he : {a : ℤ | t ≤ f a} = {a : ℤ | (r : ℤ) ≤ |a|} := by
      ext a
      change t ≤ |(a : ℝ)| ↔ (r : ℤ) ≤ |a|
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, ← Nat.ceil_le,
        Int.ofNat_le]
    rw [he]
    apply (htail r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    have hbr : witnessBudget β + t ≤ 4 * β * r := by
      have hz := mul_nonneg (sub_nonneg.mpr hβ) (sub_nonneg.mpr hrR)
      nlinarith [mul_le_mul_of_nonneg_right hβB (show 0 ≤ (r : ℝ) by positivity),
        mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hrR)]
    have hwr : witnessBudget β + t ≤ 2 * witnessBudget β * r := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hrR)]
    have h1 : Real.exp (-c * β * r) ≤
        Real.exp (-(c / 4) * witnessBudget β + -(c / 4) * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hbr hc.le, mul_pos (mul_pos hc (by linarith : 0 < β))
        (show 0 < (r : ℝ) by positivity)]
    have h2 : Real.exp (-c * witnessBudget β * r) ≤
        Real.exp (-(c / 4) * witnessBudget β + -(c / 4) * t) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hwr hc.le, mul_pos (mul_pos hc (by linarith : 0 < witnessBudget β))
        (show 0 < (r : ℝ) by positivity)]
    rw [Real.exp_add] at h1 h2
    exact (add_le_add (mul_le_mul_of_nonneg_left h1 hC.le)
      (mul_le_mul_of_nonneg_left h2 hC.le)).trans_eq (by dsimp [b]; ring)
  have hbound :
      (∫⁻ a, ENNReal.ofReal (f a ^ p) ∂(μ : Measure ℤ)) ≤
        ENNReal.ofReal p * (ENNReal.ofReal b * I) := by
    rw [hm]
    apply mul_le_mul_right _ (ENNReal.ofReal p)
    unfold I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    calc
      _ ≤ ENNReal.ofReal (b * Real.exp (-(c / 4) * t)) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left (hreal t ht) _
      _ = ENNReal.ofReal b * ENNReal.ofReal (kernel t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hb (Real.exp_pos _).le), ← ENNReal.ofReal_mul hb]
        congr 1
        dsimp [kernel]
        ring
  have hfmeas : AEStronglyMeasurable (fun a => f a ^ p) (μ : Measure ℤ) := by
    fun_prop
  have hfnonneg : 0 ≤ᵐ[(μ : Measure ℤ)] fun a => f a ^ p :=
    Eventually.of_forall fun a => Real.rpow_nonneg (hf0 a) _
  have htop : ENNReal.ofReal p * (ENNReal.ofReal b * I) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hfmeas hfnonneg).mp
      (ne_top_of_le_ne_top htop hbound), ?_⟩
  change (∫ a, f a ^ p ∂(μ : Measure ℤ)) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hfnonneg hfmeas]
  have h := (ENNReal.toReal_mono htop hbound)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hb] at h
  dsimp [b] at h
  nlinarith [Real.exp_pos (-(c / 4) * witnessBudget β)]

end
end TiltedIsing.Impl.Transfer
end
