-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeRealizationEventual
public import TiltedIsing.Impl.Transfer.InterfaceJointEncoderProbability

/-! # Realizability under the actual joint law

The sampled tiling in the diagonal joint law realizes its own base patch
(§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Transfer TiltedIsing.Impl.Lozenge
open MeasureTheory
open scoped Classical ENNReal
open scoped TiltedIsing.Impl.Interface.InterfaceDiscreteMeasurable

/-- The realizability field holds for the actual joint law along any
period sequence eventually indexed by its natural-number index. -/
theorem interfaceKernelLaw_realizable_actualJointLaw {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (margin : ℕ) (θ₁ θ₂ : ℝ)
      (Θ : ℕ+ → ℕ+ × ℕ+) (N : ℕ → ℕ+),
      (∀ᶠ n in Filter.atTop, (N n : ℕ) = n) →
      ∀ A r, interfaceKernelLawGood A r → ∀ᶠ n in Filter.atTop,
        ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ (N n) : Measure InterfaceJointLimitConfiguration),
          ∃ q : InterfaceKernelLawRealization U β margin A r
            ((interfaceKernelLawPatch margin A r).restrict p.2), (q.n : ℕ) = n := by
  obtain ⟨β₁, hβ₁⟩ := interfaceKernelLaw_diagonal_realizable_eventually U
  obtain ⟨β₂, hβ₂⟩ := interfaceJointLaw_coe_of_large_beta U
  refine ⟨max β₁ β₂, ?_⟩
  intro β hβ margin θ₁ θ₂ Θ N hN A r hg
  filter_upwards [hN, hβ₁ β ((le_max_left _ _).trans hβ) margin A r hg,
    Filter.eventually_ge_atTop 3] with n hn hreal hn3
  have hN3 : 3 ≤ (N n : ℕ) := by omega
  rw [hβ₂ β ((le_max_right _ _).trans hβ) θ₁ θ₂ Θ (N n) hN3]
  let B : Set (interfaceKernelLawPatch margin A r → InterfaceKernelLawV) :=
    {b | ∃ q : InterfaceKernelLawRealization U β margin A r b, (q.n : ℕ) = n}
  have hB : MeasurableSet B := (Set.to_countable B).measurableSet
  have hE : MeasurableSet {p : InterfaceJointLimitConfiguration |
      ∃ q : InterfaceKernelLawRealization U β margin A r
        ((interfaceKernelLawPatch margin A r).restrict p.2), (q.n : ℕ) = n} :=
    hB.preimage ((Finset.measurable_restrict _).comp measurable_snd)
  unfold interfaceJointMeasure
  rw [Measure.ae_sum_iff]
  intro M
  apply Measure.ae_smul_measure
  apply (ae_map_iff (measurable_interfaceJointEncode U β M).aemeasurable hE).mpr
  apply Filter.Eventually.of_forall
  intro X
  have h := hreal (N n) (Θ (N n)).1 (Θ (N n)).2 hn
    (interfacePairEquiv (N n) (Θ (N n)).1 (Θ (N n)).2 ⟨M, X⟩)
  simp only [interfaceDiagonalEncode, Equiv.symm_apply_apply] at h
  exact h

end TiltedIsing.Impl.Interface
