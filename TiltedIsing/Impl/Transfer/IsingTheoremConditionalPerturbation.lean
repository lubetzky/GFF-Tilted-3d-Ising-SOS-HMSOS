-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.IsingTheoremConditionalCutoff

/-! # Identification of the Ising interaction on the K4 carrier -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open scoped ENNReal

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Ising TiltedIsing.Impl.Lozenge

/-- Realization of the infinite-height contour correction as the contact
functional on matching cylinders, Proposition 6.24 [`prop:ising-admissible-perturbation`]. The same object
`U` works on every sector, with the cylinder identifications carried
by `InterfacePerturbation`. -/
def IsingContactRealization {C₀ : ℕ} (U : InterfacePerturbation C₀) : Prop :=
  ∃ β₀ : ℝ, ∀ β ≥ β₀,
    ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
      (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂)
      (I : PhysicalInterfaceRoot n Θ₁ Θ₂),
      (interfaceContactFunctional U.family β
        (interfacePhysicalContactWorld U hn φ)).U
        (interfacePhysicalContactFaces U hn φ hφ I.1.periodicSurface) =
          physicalRootClusterPotential β I

/-- The admissible-contact clause of Proposition 6.24 [`prop:ising-admissible-perturbation`]. Applying the interface RG-input theorem is a subsequent
step of the source proof. -/
def IsingAdmissibleContactStatement : Prop :=
  ∃ (C₀ : ℕ) (U : InterfacePerturbation C₀), IsingContactRealization U

/-- A constant energy shift cancels from the normalized Gibbs law. -/
private theorem gibbsLaw_sub_constant {α γ : Type*} [MeasurableSpace γ]
    (S : Set α) (E : α → ℝ) (obs : α → γ) (β A : ℝ) :
    TiltedIsing.gibbsLaw S (fun a => E a - A) obs β =
      TiltedIsing.gibbsLaw S E obs β := by
  let k := ENNReal.ofReal (Real.exp (β * A))
  have hk0 : k ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hktop : k ≠ ∞ := ENNReal.ofReal_ne_top
  have hw (a : S) : ENNReal.ofReal (Real.exp (-β * (E a - A))) =
      k * ENNReal.ofReal (Real.exp (-β * E a)) := by
    rw [show -β * (E a - A) = β * A + -β * E a by ring, Real.exp_add,
      ENNReal.ofReal_mul (Real.exp_nonneg _)]
  ext B hB
  simp only [TiltedIsing.gibbsLaw, Measure.smul_apply, smul_eq_mul,
    Measure.sum_apply _ hB, hw, mul_assoc, ENNReal.tsum_mul_left]
  rw [ENNReal.mul_inv (Or.inl hk0) (Or.inl hktop)]
  calc
    _ = k⁻¹ * (k * _) := by ac_rfl
    _ = _ := ENNReal.inv_mul_cancel_left hk0 hktop

/-- On the source's contact realization, subtracting the torus area
from the energy gives the same normalized column-magnetization law. -/
theorem interfacePerturbedRootedHeightLaw_eq_isingSingleSurfaceHeightLaw
    {C₀ : ℕ} {U : InterfacePerturbation C₀} (hU : IsingContactRealization U) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀,
      ∀ (n Θ₁ Θ₂ : ℕ+) (hn : 3 ≤ (n : ℕ))
        (φ : TorusTiling n Θ₁ Θ₂) (hφ : φ ∈ gammaCompatible n Θ₁ Θ₂),
        interfacePerturbedRootedHeightLaw U β hn φ hφ =
          isingSingleSurfaceHeightLaw β n Θ₁ Θ₂ := by
  obtain ⟨β₀, hβ₀⟩ := hU
  refine ⟨β₀, fun β hβ n Θ₁ Θ₂ hn φ hφ => ?_⟩
  unfold interfacePerturbedRootedHeightLaw isingSingleSurfaceHeightLaw
  have hE : interfacePerturbedPhysicalEnergy U β hn φ hφ =
      fun I : PhysicalInterfaceRoot n Θ₁ Θ₂ =>
        (TiltedIsing.isingEnergy n I.1.1 : ℝ) - physicalRootClusterPotential β I / β := by
    funext I
    unfold interfacePerturbedPhysicalEnergy
    rw [hβ₀ β hβ n Θ₁ Θ₂ hn φ hφ I]
  rw [hE, ← gibbsLaw_sub_constant _ _ _ _ (torusArea n Θ₁ Θ₂)]
  congr 1
  funext I
  ring

end TiltedIsing.Impl.Transfer
end
