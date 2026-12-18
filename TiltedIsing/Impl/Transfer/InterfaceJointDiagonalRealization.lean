-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InterfaceJointDiagonalWindow
import TiltedIsing.Impl.Interface.InterfaceKernelLawBridgeActualRealization

/-! # Physical patch realizations for the actual joint laws -/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open MeasureTheory Filter
open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open scoped Classical ENNReal InterfaceDiscreteMeasurable

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
At each fixed good window, the sampled patch is eventually realized at
the physical period of the finite-volume joint law. Equality of observation
laws for two realizations of the same patch is the conditional proof input.
The conclusion is the kernel-lift field with the consumer's period `n + 1`.
-/
theorem interfaceJointLaw_kernelLift_of_comparison {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (θ₁ θ₂ : ℝ) (Θ : ℕ+ → ℕ+ × ℕ+)
      (margin : ℕ → ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ),
      interfaceKernelLawGood A r →
      (∀ b (q q' : InterfaceKernelLawRealization U β (margin r) A r b),
        interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q') →
      ∀ᶠ n : ℕ in atTop,
        ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration),
          interfaceKernelLawKt U β (margin r) n.succ A r
              ((interfaceKernelLawPatch (margin r) A r).restrict p.2) =
            interfaceKernelLawK U β (margin r) A r
              ((interfaceKernelLawPatch (margin r) A r).restrict p.2) := by
  obtain ⟨β₀, hreal⟩ := interfaceKernelLaw_realizable_actualJointLaw U
  refine ⟨β₀, fun β hβ θ₁ θ₂ Θ margin A r hg hc => ?_⟩
  have hN : ∀ᶠ n : ℕ in atTop, (n.toPNat' : ℕ) = n := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    simp [hn]
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (hreal β hβ (margin r) θ₁ θ₂ Θ Nat.toPNat' hN A r hg)
  filter_upwards [eventually_ge_atTop b] with n hn
  have h := hb n.succ (hn.trans (Nat.le_succ _))
  change ∀ᵐ p ∂(interfaceJointLaw U β θ₁ θ₂ Θ n.succPNat : Measure InterfaceJointLimitConfiguration),
    ∃ q : InterfaceKernelLawRealization U β (margin r) A r
      ((interfaceKernelLawPatch (margin r) A r).restrict p.2), (q.n : ℕ) = n.succ at h
  filter_upwards [h] with p hp
  change interfaceKernelLawFiniteMeasure U β (margin r) n.succ A r _ =
    interfaceKernelLawMeasure U β (margin r) A r _
  rw [interfaceKernelLawFiniteMeasure, interfaceKernelLawMeasure,
    dite_eq_left hp, dite_eq_left ⟨hp.choose⟩, hc _ hp.choose (Classical.choice ⟨hp.choose⟩)]

/--
Statement (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]).
In each sufficiently large torus, the reference tiling itself is a physical
realization of its encoded patch. The normalizer is finite at sufficiently
large inverse temperature. The same-patch comparison identifies the selected
period kernel with the observation of the restricted law on this tiling.
-/
theorem interfaceJointWindowKt_eq_actualRestricted_of_comparison {C₀ : ℕ}
    (U : InterfacePerturbation C₀) :
    ∃ β₀ : ℝ, ∀ β ≥ β₀, ∀ (margin : ℕ) (A : Finset (ℤ × ℤ)) (r : ℕ),
      interfaceKernelLawGood A r →
      (∀ b (q q' : InterfaceKernelLawRealization U β margin A r b),
        interfaceKernelLawRealizationLaw q = interfaceKernelLawRealizationLaw q') →
      ∀ᶠ n : ℕ in atTop, ∀ (a c : ℕ+) (hn : 3 ≤ (n.succPNat : ℕ))
        (M : RootingVolumeTorusTiling n.succPNat a c),
        let m := n.succPNat
        let enl := interfaceWitnessEnlargement U β M
        let T := A.image (fun x => quotientHex (diagonalLattice m a c) (blackVertex x))
        interfaceKernelLawKt U β margin n.succ A r
          ((interfaceKernelLawPatch margin A r).restrict (interfaceJointBaseField M)) =
          (interfaceRestrictedMeasure U β hn M enl (flatTorusProjection m a c 0) r T).map
            (fun G => interfaceKernelLawPhysicalSites enl G A) := by
  obtain ⟨β₀, hfinite⟩ := interfacePerturbedKernelSummability U
  refine ⟨β₀, fun β hβ margin A r hg hc => ?_⟩
  have hceil : ⌈3 * (r : ℝ)⌉ = 3 * (r : ℤ) := by
    exact_mod_cast (Int.ceil_intCast (3 * (r : ℤ)))
  filter_upwards [eventually_ge_atTop (6 * r + 11)] with n hn a c hn3 M
  have hsmall : 2 * (⌈3 * (r : ℝ)⌉ + 5) < (n.succPNat : ℤ) := by
    rw [hceil]
    change _ < ((n + 1 : ℕ) : ℤ)
    omega
  let q : InterfaceKernelLawRealization U β margin A r
      ((interfaceKernelLawPatch margin A r).restrict (interfaceJointBaseField M)) :=
    ⟨n.succPNat, a, c, hn3, M, rfl, interfaceKernelLaw_observation_bound_of_good A r hg,
      hsmall, by
        apply hfinite β hβ hn3 M.1 M.2
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        simpa [interfacePositiveBudgetReferencePatch] using hp'⟩
  exact (interfaceJointWindowKt_eq_of_realization_comparison q rfl
    (fun q' _ => hc _ q' q)).trans (interfaceJointWindowRealizationLaw_toMeasure q)

end TiltedIsing.Impl.Transfer
