-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.PhysicalInterfaceContact
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Frozen-contact temperature weights

The proof of Proposition 6.19 [`prop:physical-interface-law`] fixes the perturbation at the target inverse temperature
while varying only the coefficient of the excess area. These definitions and
estimates keep those two parameters separate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge
open scoped ENNReal

noncomputable section

/-- A physical-root weight with the contact functional frozen at `β₀`, while
`t` varies only the coefficient of the excess area. -/
def physicalInterfaceFrozenContactWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β₀ t : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (-t * ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) +
      (interfaceContactFunctional U.family β₀
        (interfacePhysicalContactWorld U hn φ)).U
          (interfacePhysicalContactFaces U hn φ hφ I.1.periodicSurface)))

/-- At `t=β₀`, the frozen weight is exactly the source perturbed physical
weight. -/
theorem physicalInterfaceFrozenContactWeight_at_parameter {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β₀ : ℝ)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceFrozenContactWeight U β₀ β₀ hn φ hφ I =
      interfacePerturbedWeight U β₀ hn φ hφ I.1 := rfl

/-- The frozen-contact weight at a comparison temperature is dominated by
the unperturbed weight at `t-εβ₀`, with the area-only prefactor from the
source contact variation estimate. -/
theorem physicalInterfaceFrozenContactWeight_le {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (β₀ t : ℝ)
    (hβ₀ : U.threshold ≤ β₀)
    {n Θ₁ Θ₂ : ℕ+} (hn : 3 ≤ (n : ℕ))
    (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
    (I : PhysicalInterfaceRoot n Θ₁ Θ₂) :
    physicalInterfaceFrozenContactWeight U β₀ t hn φ hφ I ≤
      ENNReal.ofReal (Real.exp
        ((U.normC * Real.exp (-U.normc * β₀)) * torusArea n Θ₁ Θ₂)) *
        ENNReal.ofReal (Real.exp
          (-(t - U.normC * Real.exp (-U.normc * β₀)) *
            ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂))) := by
  unfold physicalInterfaceFrozenContactWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  let ε := U.normC * Real.exp (-U.normc * β₀)
  have hcontact := physicalInterfaceContactEnergy_bound U β₀ hβ₀ hn φ hφ
    I.1.periodicSurface
  have hcontact' :
      (interfaceContactFunctional U.family β₀
        (interfacePhysicalContactWorld U hn φ)).U
          (interfacePhysicalContactFaces U hn φ hφ I.1.periodicSurface) ≤
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) * ε := by
    exact (le_abs_self _).trans hcontact
  have henergy : (TiltedIsing.isingEnergy n I.1.1 : ℝ) =
      ((TiltedIsing.isingEnergy n I.1.1 : ℝ) - torusArea n Θ₁ Θ₂) +
        torusArea n Θ₁ Θ₂ := by ring
  rw [henergy] at hcontact'
  dsimp [ε] at hcontact' ⊢
  nlinarith [hcontact']

end
end TiltedIsing.Impl.Transfer
