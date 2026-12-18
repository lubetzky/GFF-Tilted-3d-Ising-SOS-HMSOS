-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.SosPhysicalLocalLimitTails
import TiltedIsing.Impl.Transfer.PhysicalReconstructionTailPlane

/-! # Limiting SOS displacement moments

§6.4 [`sec:sos-physical-limit`]. The tail is summed only for the limiting law.
Both terms retain a temperature-dependent factor after extracting a
fixed exponential decay in the displacement.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory Filter
open TiltedIsing.Impl.Lozenge
open scoped ENNReal
noncomputable section

/-- Nonnegative magnitude of the two successive physical displacements. -/
def sosPhysicalDisplacementMagnitude (p : SosPhysicalTriple) (z : HexCoord) : ℕ :=
  (p 1 z - p 2 z).natAbs + (p 0 z - p 1 z).natAbs

theorem sosPhysicalDisplacementMagnitude_measurable (z : HexCoord) :
    Measurable (fun p : SosPhysicalTriple => sosPhysicalDisplacementMagnitude p z) := by
  have hnat : Measurable Int.natAbs := measurable_of_countable _
  refine (hnat.comp ?_).add (hnat.comp ?_)
  · fun_prop
  · fun_prop

private theorem sosPhysicalDisplacementTailBound_le
    (β C c : ℝ) (hβ : 1 ≤ β) (hC : 0 ≤ C) (hc : 0 ≤ c)
    (r : ℕ) (hr : 1 ≤ r) :
    sosPhysicalDisplacementTailBound β C c r ≤
      (2 * C * Real.exp (-(c / 2) * β ^ ((2 : ℝ) / 5))) * Real.exp (-(c / 2) * r) := by
  let x := β ^ ((2 : ℝ) / 5)
  have hx : 1 ≤ x := Real.one_le_rpow hβ (by norm_num)
  have hxB : x ≤ Real.sqrt β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hβ (by norm_num)
  have hrr : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h1 : x + r ≤ 2 * x * r := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hrr)]
  have h2 : x + r ≤ 2 * max (Real.sqrt β) (r : ℝ) := by
    linarith [hxB.trans (le_max_left (Real.sqrt β) (r : ℝ)), le_max_right (Real.sqrt β) (r : ℝ)]
  have he1 : Real.exp (-c * x * r) ≤ Real.exp (-(c / 2) * x + -(c / 2) * r) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h1 hc]
  have he2 : Real.exp (-c * max (Real.sqrt β) (r : ℝ)) ≤
      Real.exp (-(c / 2) * x + -(c / 2) * r) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left h2 hc]
  rw [Real.exp_add] at he1 he2
  exact (add_le_add (mul_le_mul_of_nonneg_left he1 hC)
    (mul_le_mul_of_nonneg_left he2 hC)).trans_eq (by ring)

/-- The exact limiting tail gives the temperature-uniform moment
bound of §6.4 [`sec:sos-physical-limit`] for every positive real exponent. -/
theorem sosPhysicalDisplacement_moments_of_limit_tail
    (C c p : ℝ) (hC : 0 < C) (hc : 0 < c) (hp : 0 < p) :
    ∃ Cp : ℝ, 0 < Cp ∧ ∀ β : ℝ, 1 ≤ β →
      ∀ μ : ProbabilityMeasure SosPhysicalTriple,
        (∀ r : ℕ, 1 ≤ r → (μ : Measure SosPhysicalTriple) (sosPhysicalDisplacementTailEvent 0 r) ≤
          ENNReal.ofReal (sosPhysicalDisplacementTailBound β C c r)) →
        Integrable (fun a => (sosPhysicalDisplacementMagnitude a 0 : ℝ) ^ p)
          (μ : Measure SosPhysicalTriple) ∧
        (∫ a, (sosPhysicalDisplacementMagnitude a 0 : ℝ) ^ p ∂(μ : Measure SosPhysicalTriple)) ≤
          Cp * Real.exp (-(c / 2) * β ^ ((2 : ℝ) / 5)) := by
  let kernel (t : ℝ) := t ^ (p - 1) * Real.exp (-(c / 2) * t)
  let I := ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (kernel t)
  have hk : IntegrableOn kernel (Set.Ioi (0 : ℝ)) := by
    simpa only [kernel, Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := p - 1) (b := c / 2)
        (by linarith) one_pos (by positivity))
  have hk0 : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] kernel := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_pos _).le
  have hI : I ≠ ∞ :=
    (lintegral_ofReal_ne_top_iff_integrable hk.aestronglyMeasurable hk0).mpr hk
  refine ⟨1 + p * (2 * C) * I.toReal, by positivity, ?_⟩
  intro β hβ μ htail
  let f (a : SosPhysicalTriple) : ℝ := sosPhysicalDisplacementMagnitude a 0
  let b := 2 * C * Real.exp (-(c / 2) * β ^ ((2 : ℝ) / 5))
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hf : Measurable f :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (sosPhysicalDisplacementMagnitude_measurable 0)
  have hf0 (a : SosPhysicalTriple) : 0 ≤ f a := Nat.cast_nonneg _
  have hm := lintegral_rpow_eq_lintegral_meas_le_mul (μ : Measure SosPhysicalTriple)
    (Eventually.of_forall hf0) hf.aemeasurable hp
  have hreal (t : ℝ) (ht : 0 < t) :
      (μ : Measure SosPhysicalTriple) {a | t ≤ f a} ≤
        ENNReal.ofReal (b * Real.exp (-(c / 2) * t)) := by
    let r := ⌈t⌉₊
    have hr : 1 ≤ r := Nat.one_le_ceil_iff.mpr ht
    have he : {a : SosPhysicalTriple | t ≤ f a} = sosPhysicalDisplacementTailEvent 0 r := by
      ext a
      change t ≤ (sosPhysicalDisplacementMagnitude a 0 : ℝ) ↔
        ⌈t⌉₊ ≤ sosPhysicalDisplacementMagnitude a 0
      exact (Nat.ceil_le (a := t)).symm
    rw [he]
    apply (htail r hr).trans (ENNReal.ofReal_le_ofReal ?_)
    apply (sosPhysicalDisplacementTailBound_le β C c hβ hC.le hc.le r hr).trans
    apply mul_le_mul_of_nonneg_left _ hb
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Nat.le_ceil t) (by linarith))
  have hbound :
      (∫⁻ a, ENNReal.ofReal (f a ^ p) ∂(μ : Measure SosPhysicalTriple)) ≤
        ENNReal.ofReal p * (ENNReal.ofReal b * I) := by
    rw [hm]
    apply mul_le_mul_right _ (ENNReal.ofReal p)
    unfold I
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    calc
      _ ≤ ENNReal.ofReal (b * Real.exp (-(c / 2) * t)) * ENNReal.ofReal (t ^ (p - 1)) :=
        mul_le_mul_left (hreal t ht) _
      _ = ENNReal.ofReal b * ENNReal.ofReal (kernel t) := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hb (Real.exp_pos _).le), ← ENNReal.ofReal_mul hb]
        congr 1
        dsimp [kernel]
        ring
  have hfmeas : AEStronglyMeasurable (fun a => f a ^ p) (μ : Measure SosPhysicalTriple) := by
    fun_prop
  have hfnonneg : 0 ≤ᵐ[(μ : Measure SosPhysicalTriple)] fun a => f a ^ p :=
    Eventually.of_forall fun a => Real.rpow_nonneg (hf0 a) _
  have htop : ENNReal.ofReal p * (ENNReal.ofReal b * I) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hfmeas hfnonneg).mp
      (ne_top_of_le_ne_top htop hbound), ?_⟩
  change (∫ a, f a ^ p ∂(μ : Measure SosPhysicalTriple)) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae hfnonneg hfmeas]
  have h := (ENNReal.toReal_mono htop hbound)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hb] at h
  dsimp [b] at h
  nlinarith [Real.exp_pos (-(c / 2) * β ^ ((2 : ℝ) / 5))]

end
end TiltedIsing.Impl.Transfer
end
