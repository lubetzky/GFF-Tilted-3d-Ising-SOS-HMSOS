-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeSeedTrimmedMass
public import TiltedIsing.Impl.Reference.NativeLagRows
import TiltedIsing.Impl.Reference.NativeUVUniformProbe
import TiltedIsing.Impl.Reference.NativeComplexDiscUV
import TiltedIsing.Impl.Reference.PlaneBirthCarry
import all TiltedIsing.Impl.Reference.FreeRun
import Mathlib.Tactic

/-! # The mass of the local subtraction in the moving UV seed -/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3 TiltedIsing.Impl.RG.Weak51
open TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The free part of a moving insertion, combined with the same
zero-transfer subtraction used by the calibrated history, has a local
atom of activity-linear mass. Its pinned coefficient is independent of
the sampled transfer. -/
theorem selectedNativeUVTransfer_trimAtom_mass
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ}
    {s : {x : ℝ // 0 < x}} (P : VacuumPacketOneMember W support s b) (κ ρ : ℝ) (hρ : 0 < ρ) :
    ∃ d C : ℝ, 0 < d ∧ 0 < C ∧
    ∀ i : W.weights × DressedSourceParameter s.val b,
      let D := packet7C3SelectedChart P i
      ∀ᶠ L : ℝ in atTop, ∀ g ∈ ball (0 : ℂ) d, ∀ w : ℤˣ,
      let T := packet7InitialRadius D/2*L
      ∀ [Fact (0 < (1 : ℝ)*T)],
      let γ := ((packet7C3ComplexOutgoingDensity D g 0 w)⁻¹ * (nativeDivisor D g 0)⁻¹ -
        nativeFiniteDensity D g w L 0) * nativeSourceUnitAtomAmplitude D g 0
      nativeJetMass T κ ρ 1 1 (fun _ : Fin 2 => [])
        (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 1) → ℝ × ℝ) γ) ≤ ENNReal.ofReal (C*‖g‖) := by
  obtain ⟨d₁, A, hd₁, hA, hProbe⟩ := selectedNativeUVInteraction_probe_le_on_disc P
  obtain ⟨d₂, hd₂, hGuard⟩ := selectedNativeUVRestart_initialColumn_guards P
  let x := s.val / (4 * (1 + b*s.val))
  have hx : 0 < x := by dsimp [x]; positivity [s.property, P.hb]
  let C := ρ^2 * (2*A*(x*s.val)⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity [s.property]
  refine ⟨min d₁ d₂, C, lt_min hd₁ hd₂, hC, ?_⟩
  intro i D
  let c := packet7InitialRadius D
  let σ := c/2
  let p := packet7C3Parameters D
  have hσ : 0 < σ := packet7InitialRadius_half_pos D
  have hxσ : x ≤ σ := (packet7C3SelectedChart_gaussianWidth_mem_compact P i).2.1
  have hsΔ : s.val ≤ p.sqrtDisc := packet7C3SelectedChart_sqrtDisc_ge P i
  filter_upwards [hProbe i, eventually_zeroMode_mem D, eventually_gt_atTop (0 : ℝ)] with
    L hProbeL hn hL
  intro g hg w T _ γ
  obtain ⟨H, hUV, hH⟩ := hProbeL g (ball_subset_ball (min_le_left ..) hg) w
  obtain ⟨hdiv, _, hcal⟩ := hGuard i w g (ball_subset_ball (min_le_right ..) hg)
  let ζ := nativeDivisor D g 0
  let cal := (packet7C3ComplexOutgoingDensity D g 0 w)⁻¹
  let U := nativeSourceUnit D g w L 0
  let probe := nativeSourceProbe c L (0, 0) w w H
  let q : ℂ := ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹
  have hfree : (p.Z : ℂ)⁻¹ •
      localQuadratic c L (fun v => if v = w then 1 else 0) (fun _ => (0, 0)) =
      ζ⁻¹ • U := by
    have hZ : p.Z = 1 := packet7C3_bareField_eq_one D
    have hζ : ζ ≠ 0 := hdiv
    change (p.Z : ℂ)⁻¹ • _ = ζ⁻¹ • (ζ • localQuadratic c L
      (fun v => if v = w then 1 else 0) (fun _ => (0, 0)))
    rw [hZ, Complex.ofReal_one, inv_one, smul_smul, inv_mul_cancel₀ hζ]
  have hDensity : nativeFiniteDensity D g w L 0 = cal * (ζ⁻¹ + ζ⁻¹*probe) := by
    rw [nativeFiniteDensity, nativeCalibratedInsertion,
      nativeSourceRestart_eq_free_add_of_uvInteractionLimit _ _ _ _ (packet7InitialRadius_pos D) hL w hUV,
      hfree, map_smul, map_add, map_smul, nativeOutgoingProbe_unit w hL hn 0 hdiv, smul_eq_mul,
      smul_eq_mul, mul_one]
    rfl
  have hAmp : ζ⁻¹ * nativeSourceUnitAtomAmplitude D g 0 = q := by
    rw [nativeSourceUnitAtomAmplitude_divisor_cancel D g 0 hdiv]
    have hσcast : (σ : ℂ) = (c : ℂ)/2 := by
      change ((c/2 : ℝ) : ℂ) = _
      push_cast
      rfl
    rw [Complex.ofReal_inv, ← hσcast]
    change (((σ^3 * p.sqrtDisc : ℝ) : ℂ)⁻¹) * (σ : ℂ)^2 =
      ((σ*p.sqrtDisc : ℝ) : ℂ)⁻¹
    push_cast
    have hσ₀ : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
    have hΔ₀ : (p.sqrtDisc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.sqrtDisc_pos.ne'
    field_simp
  have hγ : γ = -(cal * probe * q) := by
    change (cal * ζ⁻¹ - nativeFiniteDensity D g w L 0) * nativeSourceUnitAtomAmplitude D g 0 = _
    rw [hDensity, ← hAmp]
    ring
  have hq : ‖q‖ ≤ (x*s.val)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (mul_pos hσ p.sqrtDisc_pos).le]
    exact (inv_le_inv₀ (mul_pos hσ p.sqrtDisc_pos) (mul_pos hx s.property)).mpr
      (mul_le_mul hxσ hsΔ s.property.le hσ.le)
  have hγnorm : ‖γ‖ ≤ 2 * (A*‖g‖) * (x*s.val)⁻¹ := by
    rw [hγ, norm_neg, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul hcal hH (norm_nonneg _) (by norm_num)) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hq (by positivity [hA]))
  rw [nativeJetMass_markedPairAtom _ _ _ _ _ zero_lt_one, ← ofReal_norm,
    ← ENNReal.ofReal_mul (sq_nonneg ρ)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ρ^2 * (2 * (A*‖g‖) * (x*s.val)⁻¹) :=
      mul_le_mul_of_nonneg_left hγnorm (sq_nonneg ρ)
    _ = _ := by dsimp only [C]; ring

end TiltedIsing.Impl.Reference.Packet7R1
