-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryNativeWordIndex
public import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticVariation
import TiltedIsing.Impl.RG.ReferencePlanarIncomingMass

/-! # Spatial convergence of the compensated native words -/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock

/-- For a fixed bare plane input, period dependence of the native
compensated word is confined to its kinetic subtraction. Its variation
against the quadratic torus weight tends to the matched plane value. -/
theorem nativeCenteredZeroMeasure_withPlaneBare_torusVariation_tendsto
    (D : AdaptedInfraredCutoffData) (g z : ℂ)
    (U : ∀ f : ℕ, 2 ≤ f → (Fin f → Bool × Bool) → ℕ → VM f 0)
    (p : NativeCenteredZeroIndex) :
    let t := packet7InitialRadius D/2
    let Q := packet7C3Parameters D
    let a : ℂ := (Real.sqrt (t^3*Q.sqrtDisc) : ℂ)⁻¹
    let Side := {L : ℝ // 0 < L}
    let μ (L : Side) := nativeCenteredC3KineticCoefficient Q t (t*L.val) 0 z a
    let ν (v : ℤˣ) := (volume.withDensityᵥ (shellInverseFourierInterpolation
      (fun q => a^2 * (t : ℂ)^3 * nativeCenteredKineticSymbol Q 2 0 z v q))).map
      nativeCenteredKineticPositions
    let F (L : Side) := nativeCenteredZeroMeasure z (g/(Q.discriminant : ℂ)) U (μ L) p
    let G := nativeCenteredZeroMeasure z (g/(Q.discriminant : ℂ)) U ν p
    Tendsto (fun L : Side =>
      letI : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
      ∫⁻ y, referenceUV_torusSteinerWeight (t*L.val) 0 y ∂(F L - G).variation)
      (comap Subtype.val atTop) (𝓝 0) := by
  intro t Q a Side μ ν F G
  cases p with
  | inl p =>
    have h (L : Side) : F L = G := rfl
    simp only [h, sub_self, VectorMeasure.variation_zero, lintegral_zero_measure]
    exact tendsto_const_nhds
  | inr v =>
    obtain ⟨κ,hκ,H⟩ := nativeCenteredC3KineticCoefficient_auxiliaryWeightedLimit Q t
      (packet7InitialRadius_half_pos D)
    have hT : Tendsto (fun L : Side => t*L.val) (comap Subtype.val atTop) atTop :=
      (tendsto_const_mul_atTop_of_pos (packet7InitialRadius_half_pos D)).2 tendsto_comap
    have h := (H z v).2.2.comp hT
    have h' := ENNReal.Tendsto.const_mul (a := ‖(-(1+z)⁻¹ : ℂ)‖ₑ) h
      (Or.inr enorm_ne_top)
    have hPlane : Tendsto (fun L : Side => ∫⁻ y, referencePlanar_steinerWeight 0 y
        ∂((-(1+z)⁻¹) • μ L v - (-(1+z)⁻¹) • ν v).variation)
        (comap Subtype.val atTop) (𝓝 0) := by
      simp only [← smul_sub, VectorMeasure.variation_smul, lintegral_smul_measure,
        ENNReal.smul_def, smul_eq_mul]
      simpa only [enorm_eq_nnnorm, mul_zero, Function.comp_apply, μ, ν, a, Q] using h'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hPlane
      (fun _ => zero_le) (fun L => ?_)
    let : Fact (0 < t*L.val) := ⟨mul_pos (packet7InitialRadius_half_pos D) L.property⟩
    let : Nonempty (Fin (nativeCenteredZeroDegree (.inr v)) ⊕ Fin 0) :=
      ⟨.inl ⟨0, by change 0 < 2; omega⟩⟩
    exact lintegral_mono (referencePlanar_torusSteinerWeight_le_planar _ 0 le_rfl)

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
