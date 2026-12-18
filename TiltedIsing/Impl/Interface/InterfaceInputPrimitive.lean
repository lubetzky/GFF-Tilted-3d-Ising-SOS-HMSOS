-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceInputMarks
public import TiltedIsing.Impl.Interface.InterfacePositiveBudgetStatement
public import TiltedIsing.Impl.Interface.ProjectionReferenceArea

/-! # Positive primitive completion for the perturbed interface

The actual history weight and primitive partition sum used by
Proposition 4.15 [`prop:interface-perturbed-positive-completion`]. The
history carrier retains its three stages, bubble-free admissibility, and
independent existential slab witnesses. Contact labels are evaluated on
the matching's physical cylinder, with providing identifications
between presentations of that cylinder.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

/-- Positive Boltzmann weight of one actual complete three-stage history,
including the admissible contact perturbation on its physical interface
(Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-/
noncomputable def interfaceInputPerturbedHistoryWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp
    (-t * X.excess +
      (interfaceContactFunctional U.family t (interfacePhysicalContactWorld U hn M)).U
        (interfacePhysicalContactFaces U hn M hM X.periodicInterface)))

/-- Positive primitive completion on the unbounded complete-history fiber
for one actual matching sector. This is the pre-canonical sum: positivity
comes from the literal exponential weights, before signed coefficient
expansion (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]).
-/
noncomputable def interfaceInputPositivePrimitiveCompletion {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : ℝ≥0∞ :=
  ∑' X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ,
    interfaceInputPerturbedHistoryWeight U t hn M hM X.1

/-- Exponential factorization of a primitive history into the unperturbed
three-stage Boltzmann weight and its contact factor. -/
theorem interfaceInputPerturbedHistoryWeight_factor {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    interfaceInputPerturbedHistoryWeight U t hn M hM X =
      ENNReal.ofReal (Real.exp (-t * X.excess)) *
        ENNReal.ofReal (Real.exp
          ((interfaceContactFunctional U.family t (interfacePhysicalContactWorld U hn M)).U
            (interfacePhysicalContactFaces U hn M hM X.periodicInterface))) := by
  have hA : 0 ≤ Real.exp (-t * X.excess) := (Real.exp_pos _).le
  rw [interfaceInputPerturbedHistoryWeight, ← ENNReal.ofReal_mul hA]
  congr 1
  rw [← Real.exp_add]

/-- For each actual complete three-stage history, the positive primitive
weight is the physical image weight on the corresponding unbounded
interface. The only normalization conversion is the reference-area identity
for a monotone periodic surface (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]). -/
theorem interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : TorusTiling n Θ₁ Θ₂) (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂ φ hφ) :
    interfaceInputPerturbedHistoryWeight U t hn M hM X.1 =
      interfacePerturbedWeight U t hn M hM
        ⟨X.1.interface, X.1.interfaceAdmissible⟩ := by
  have hareaZ : TiltedIsing.isingEnergy n φ.1 = torusArea n Θ₁ Θ₂ :=
    interfaceMonotoneReference_area φ hφ
  have harea : (TiltedIsing.isingEnergy n φ.1 : ℝ) = torusArea n Θ₁ Θ₂ := by
    exact_mod_cast hareaZ
  unfold interfaceInputPerturbedHistoryWeight interfacePerturbedWeight
  have henergy :
      X.1.excess =
        (TiltedIsing.isingEnergy n X.1.interface : ℝ) -
          (TiltedIsing.isingEnergy n φ.1 : ℝ) := rfl
  rw [henergy, harea]
  congr 2

end
end TiltedIsing.Impl.Interface
end

/-!
## Source statements

* `interfaceInputPerturbedHistoryWeight` uses the actual excess of all three stages and the
  physical-contact functional on the history's reconstructed interface, matching the positive
  primitive weight in Proposition 4.15 [`prop:interface-perturbed-positive-completion`].
* `interfaceInputPositivePrimitiveCompletion` sums over the existing unbounded complete-history
  fiber; its members retain the actual bubble-free three-stage carrier and existential slab
  witnesses. It is the positive pre-canonical completion from Proposition 4.15 [`prop:interface-perturbed-positive-completion`].
* `interfaceInputPerturbedHistoryWeight_factor` separates the ordinary history Boltzmann factor
  and the positive exponential contact factor. This factorization is the input to the signed mark
  expansion, whose exact marks are defined in `InterfaceInputMarks.lean`.
* `interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight` identifies each actual complete
  three-stage history weight with the physical image weight on its reconstructed bubble-free
  interface. The only conversion is `interfaceMonotoneReference_area`; this is the pointwise
  weight-preservation clause for the prescribed-sector identification at Proposition 4.15 [`prop:interface-perturbed-positive-completion`].
-/
