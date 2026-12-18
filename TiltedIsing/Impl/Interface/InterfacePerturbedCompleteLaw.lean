-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfacePerturbedReconstructionKernelNode

/-! # The complete conditional history law is the window kernel at `W =` the full patch

Proposition 6.21 [`prop:interface-perturbed-conditional-locality`]. The complete perturbed interface
conditional history is the law, on all complete three-stage histories `X` over the reference
surface `φ`, with weights `exp(-β E(X) + U(I_X) - U(φ))`, observed through its complete geometric
groups. This module defines that law directly on histories and identifies it with the window
kernel of `interfacePerturbedRestrictedKernelOfFiniteSum` at `W =` the full reference patch with
every label retained. The identification needs the enlargement to stay inside the patch.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Sos.EnlargedGas
open scoped Classical ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+} {φ : PeriodicTorusSurface n Θ₁ Θ₂}
  {hφ : IsMonotoneSurface φ.1}

local notation "Atom" => @InterfaceProposedGroupHistory n Θ₁ Θ₂ φ hφ
local notation "Face" => QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)

/-- The weight of a complete history, with the relative contact potential on the physical contact
faces of its periodic interface (§6.5.2 [`sec:interface-perturbed-conditional-reconstruction`]). -/
def interfacePerturbedCompleteHistoryWeight {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ≥0∞ :=
  ENNReal.ofReal (interfacePerturbedRelativeHistoryWeight U β (interfacePhysicalContactWorld U hn M)
    keep (interfacePhysicalContactFaces U hn M hM X.periodicInterface)
    (interfacePhysicalContactFaces U hn M hM φ) X.excess)

/-- The complete geometric groups of a complete history that are visible from an observation set. -/
def interfacePerturbedCompleteObservation
    (enlarge : Finset Atom → Finset Face) (visible : Finset Face → Prop)
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : Finset (Finset (Finset Atom)) :=
  (interfacePerturbedRegroupedComponents
    (interfaceBudgetDecomposeCollection (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) X
      (interfacePositiveBudget_historyFootprintsInReference X)).1 enlarge).filter
    (fun G => visible (mixedFamilyPattern enlarge G))

/-- With every enlarged pattern inside the full reference patch, the window histories at `W =` the
full patch are in bijection with all complete histories. -/
def interfacePerturbedCompleteHistoryEquiv
    (enlarge : Finset Atom → Finset Face)
    (hen : ∀ B, enlarge B ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) :
    InterfacePerturbedWindowHistories enlarge (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≃
      CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ :=
  (Equiv.subtypeUnivEquiv (fun S => fun G _ => by
      intro q hq
      obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hq
      exact hen B hB)).trans
    ((interfaceBudgetCompatibleCollectionHistoryEquiv
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)).trans
      (Equiv.subtypeUnivEquiv interfacePositiveBudget_historyFootprintsInReference))

/-- The window weight at `W =` the full patch is the complete-history weight. -/
theorem interfacePerturbedWindowWeight_complete {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face)
    (hen : ∀ B, enlarge B ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
    (S : InterfacePerturbedWindowHistories enlarge
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)) :
    interfacePerturbedWindowWeight U β hn M hM keep enlarge
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S =
      interfacePerturbedCompleteHistoryWeight U β hn M hM keep
        (interfacePerturbedCompleteHistoryEquiv enlarge hen S) := rfl

/-- The observation of the window history is the observation of the complete history. -/
theorem interfacePerturbedWindowObservation_complete
    (enlarge : Finset Atom → Finset Face) (visible : Finset Face → Prop)
    (hen : ∀ B, enlarge B ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
    (S : InterfacePerturbedWindowHistories enlarge
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)) :
    interfacePerturbedWindowObservation enlarge visible S =
      interfacePerturbedCompleteObservation enlarge visible
        (interfacePerturbedCompleteHistoryEquiv enlarge hen S) := by
  unfold interfacePerturbedWindowObservation interfacePerturbedCompleteObservation
  have h := interfaceBudgetDecomposeCompose_collection
    (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) S.1
  congr 2
  exact (congrArg Subtype.val h).symm

/-- `interfacePerturbedRestrictedKernelOfFiniteSum` at `W =` the full reference patch, with the
labels retained by `keep`, is the normalized law of the complete geometric groups of the complete
histories, observed through `visible`. Pointwise: the mass of an observation `S` is the total
weight of the complete histories observing `S` divided by the total weight. -/
theorem interfacePerturbedRestrictedKernel_complete_apply {C₀ : ℕ} (U : InterfacePerturbation C₀)
    (β : ℝ) (hn : 3 ≤ (n : ℕ)) (M : TorusTiling n Θ₁ Θ₂)
    (hM : M ∈ gammaCompatible n Θ₁ Θ₂)
    (keep : U.family.Label (interfacePhysicalContactWorld U hn M) → Prop)
    (enlarge : Finset Atom → Finset Face) (visible : Finset Face → Prop)
    (hen : ∀ B, enlarge B ⊆ interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ)
    (hfinite : interfaceWeightedHistorySum (φ := φ) (hφ := hφ) U β hn M hM keep
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) ≠ ∞)
    (S : Finset (Finset (Finset Atom))) :
    interfacePerturbedRestrictedKernelOfFiniteSum U β hn M hM keep enlarge
        (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) visible hfinite S =
      (∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          interfacePerturbedCompleteHistoryWeight U β hn M hM keep X)⁻¹ *
        ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
          if S = interfacePerturbedCompleteObservation enlarge visible X
          then interfacePerturbedCompleteHistoryWeight U β hn M hM keep X else 0 := by
  let e := interfacePerturbedCompleteHistoryEquiv (φ := φ) (hφ := hφ) enlarge hen
  have hZ : (∑' T, interfacePerturbedWindowWeight U β hn M hM keep enlarge
      (interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ) T) =
      ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
        interfacePerturbedCompleteHistoryWeight U β hn M hM keep X :=
    e.tsum_eq (fun X => interfacePerturbedCompleteHistoryWeight U β hn M hM keep X)
  simp only [interfacePerturbedRestrictedKernelOfFiniteSum, PMF.map_apply, PMF.normalize_apply]
  rw [hZ, ← ENNReal.tsum_mul_left]
  rw [← e.tsum_eq (fun X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ =>
    (∑' Y : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ,
      interfacePerturbedCompleteHistoryWeight U β hn M hM keep Y)⁻¹ *
        if S = interfacePerturbedCompleteObservation enlarge visible X
        then interfacePerturbedCompleteHistoryWeight U β hn M hM keep X else 0)]
  refine tsum_congr (fun T => ?_)
  rw [interfacePerturbedWindowObservation_complete enlarge visible hen T,
    interfacePerturbedWindowWeight_complete U β hn M hM keep enlarge hen T]
  split_ifs
  · exact mul_comm _ _
  · simp

end
end TiltedIsing.Impl.Interface

/-!
## Statement — complete conditional history law (Proposition 6.21 [`prop:interface-perturbed-conditional-locality`])

* `interfacePerturbedCompleteHistoryWeight`: the weight `exp(-β E(X) + U(I_X) - U(φ))` of a complete
  history (relative contact potential, labels kept by `keep`); `X.excess` is the three-stage excess.
* `interfacePerturbedCompleteObservation`: the regrouped complete geometric groups of `X`
  (decomposition of `X` into its component collection over the full patch, enlarged by `enlarge`,
  overlaps regrouped) that are visible from the observation set.
* `interfacePerturbedCompleteHistoryEquiv`: window histories at `W` = full reference patch ≃ all
  complete histories. Premise `hen : ∀ B, enlarge B ⊆ patch`: the enlargement (the six-class witness
  of the source) stays in the physical reference patch. This premise is NOT in the source text; it
  is what makes the window restriction vacuous at `W` = patch. If the witness can leave the patch the
  complete law must be defined directly on histories (as the weight and observation above) and the
  kernel at `W` = patch is a different, restricted law.
* `interfacePerturbedRestrictedKernel_complete_apply` (PROVEN, axioms `[propext, Classical.choice,
  Quot.sound]`): under `hen` and the finiteness hypothesis already required by the kernel
  constructor, the kernel at `W` = patch gives each observation `S` the mass
  `Z⁻¹ * ∑' X, if S = observation X then weight X else 0`, `Z` the total complete weight.
Quantifier order follows `interfacePerturbedRestrictedKernel_of_positive_budget`.
-/
