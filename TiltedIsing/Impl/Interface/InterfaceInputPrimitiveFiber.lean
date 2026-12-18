-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.InterfaceInputPrimitive
public import TiltedIsing.Impl.Transfer.PhysicalInterfaceCompleteHistoryEquiv

/-! # The positive primitive sum on the prescribed sector is the image weight

Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: "On the prescribed sector it equals `Z^{[d],U}_{t,Γ}(φ)` of `eq:interface-image-weight` with `t` in place of `β`". `InterfaceInputPrimitive` proves the weight identity history by history; the physical
matching fiber is in weight-preserving bijection with the complete histories over the physical image
reference (`physicalInterfaceMatchingFiberCompleteHistoryEquiv`), so the two sums agree.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Sos
  TiltedIsing.Impl.Transfer
open scoped ENNReal
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- Every complete history over a periodic reference has its base footprints in the full physical
reference patch: they consist of reference faces (`interfaceBaseAssignedFootprint_subset`). -/
theorem completeInterfaceHistory_footprintsIn_referencePatch
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    X.FootprintsIn
      ((interfacePositiveBudgetReferencePatch n Θ₁ Θ₂ φ : Finset _) :
        Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) := by
  intro C
  rw [interfacePositiveBudgetReferencePatch_coe]
  apply Set.image_mono
  intro q hq
  obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
  exact interfaceBaseAssignedFootprint_subset X.lower X.verticalDefects d hqd

/-- The positive primitive sum on the physical sector of a rooted torus tiling is the perturbed
image weight `Z^U_{t,Γ}`: sum over the complete-history fiber over the physical image reference,
reindexed to the three-step image fiber of the matching (Proposition 4.15 [`prop:interface-perturbed-positive-completion`]). -/
theorem interfaceInputPositivePrimitiveCompletion_eq_imageWeight {C₀ : ℕ}
    (U : InterfacePerturbation C₀) (t : ℝ) (hn : 3 ≤ (n : ℕ))
    (M : RootingVolumeTorusTiling n Θ₁ Θ₂) :
    interfaceInputPositivePrimitiveCompletion
        (φ := sosPhysicalImageReference M) U t hn M.1 M.2
        (sosPhysicalImageReference_monotone M) =
      interfaceImageWeight U t hn M.1 M.2 := by
  classical
  unfold interfaceInputPositivePrimitiveCompletion
  have hfoot := fun X : CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
      (sosPhysicalImageReference_monotone M) =>
    completeInterfaceHistory_footprintsIn_referencePatch X
  -- all complete histories lie in the patch, so the subtype sum is the full sum
  have h1 : (∑' X : InterfacePositiveBudgetUnboundedHistoryFiber n Θ₁ Θ₂
        (sosPhysicalImageReference M) (sosPhysicalImageReference_monotone M),
      interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 X.1) =
      ∑' X : CompleteInterfaceHistory n Θ₁ Θ₂ (sosPhysicalImageReference M)
        (sosPhysicalImageReference_monotone M),
        interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 X := by
    exact (Equiv.subtypeUnivEquiv (fun X => hfoot X)).tsum_eq
      (fun X => interfaceInputPerturbedHistoryWeight U t hn M.1 M.2 X)
  rw [h1]
  rw [← (physicalInterfaceMatchingFiberCompleteHistoryEquiv M).tsum_eq]
  rw [interfaceImageWeight_eq]
  refine tsum_congr fun J => ?_
  have hw := interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight
    (φ := sosPhysicalImageReference M) (hφ := sosPhysicalImageReference_monotone M)
    U t hn M.1 M.2
    ⟨physicalInterfaceMatchingFiberCompleteHistoryEquiv M J,
      hfoot (physicalInterfaceMatchingFiberCompleteHistoryEquiv M J)⟩
  rw [hw]
  exact (physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight U t hn M J).symm

end
end TiltedIsing.Impl.Interface
end

/-!
## Statement — `interfaceInputPositivePrimitiveCompletion_eq_imageWeight`

Source: Proposition 4.15 [`prop:interface-perturbed-positive-completion`]: "On the
prescribed sector it equals `Z^{[d],U}_{t,Γ}(φ)` of `eq:interface-image-weight` (eq. (4.5) [`eq:interface-image-weight`]) with `t`
in place of `β`."

```lean
theorem interfaceInputPositivePrimitiveCompletion_eq_imageWeight {C₀ : ℕ}
 (U: InterfacePerturbation C₀) (t: ℝ) (hn: 3 ≤ (n: ℕ))
 (M: RootingVolumeTorusTiling n Θ₁ Θ₂):
 interfaceInputPositivePrimitiveCompletion
 (φ := sosPhysicalImageReference M) U t hn M.1 M.2
 (sosPhysicalImageReference_monotone M) =
 interfaceImageWeight U t hn M.1 M.2
```

Quantifier order and constants: `U`, `t` (any real), `n, Θ₁, Θ₂`, `hn`, `M` fixed; the identity holds in
`ℝ≥0∞`, with no constants and no large-`β` hypothesis (finiteness is a separate step). The sector is the
prescribed physical sector of the rooted tiling `M`, with reference the physical image reference
`sosPhysicalImageReference M`. Premises: none beyond the stated binders. Proof: the subtype of histories
with footprints in the reference patch is all of the carrier
(`completeInterfaceHistory_footprintsIn_referencePatch`); the weight-preserving equivalence
`physicalInterfaceMatchingFiberCompleteHistoryEquiv` reindexes the history sum to the matching-fiber sum;
the pointwise identity `interfaceInputPerturbedHistoryWeight_eq_imageFiberWeight` and
`physicalInterfaceMatchingFiberCompleteHistoryEquiv_weight` identify the summands.
-/
