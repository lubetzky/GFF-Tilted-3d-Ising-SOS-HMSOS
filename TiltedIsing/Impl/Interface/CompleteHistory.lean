-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Interface.BaseComponents
public import TiltedIsing.Impl.Interface.FiberPartition
public import TiltedIsing.Impl.Sos.SosHistoryFiber
public import TiltedIsing.Impl.Interface.ReplacementPatchCarrier

/-! # Complete three-stage histories

The unordered defect data at §3.3.3 [`sec:interface-components`]; the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`].
The lower history and every one-step defect use the carriers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Interface
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Sos
noncomputable section

variable (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
  (hφ : IsMonotoneSurface φ.1)

/-- A complete interface history, §3.3.3 [`sec:interface-components`]: its actual lower
history and unordered separated third-stage states, with the admissible
interface they reconstruct. Slab size is existential, and no finite
transition range is imposed. The last field records the inverse-step
fiber condition; all no-bubble tests remain on the actual configuration. -/
structure CompleteInterfaceHistory where
  lower : twoStepHistory n Θ₁ Θ₂ φ hφ
  verticalDefects : Finset (AxisTorusDefect n Θ₁ Θ₂ 2 lower.finalSurface)
  verticalNonempty : ∀ d ∈ verticalDefects, d.support.Nonempty
  verticalSeparated : AxisDefectFamilySeparated verticalDefects
  interface : Cube → Bool
  interfaceAdmissible : ∃ M : ℕ,
    interface ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M ∧
      TiltedIsing.IsBubbleFree n Θ₁ Θ₂ M interface
  interfaceIsPatch : interface = combineAxisDefectFamily n Θ₁ Θ₂ 2
    lower.finalSurface verticalDefects verticalSeparated
  verticalTetris : tetris 2 interface = lower.finalSurface

variable {n Θ₁ Θ₂ φ hφ}

/-- All old base-component footprints lie in the physical reference
patch `W`, the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. Physical face orbits keep occupied-side labels. -/
def CompleteInterfaceHistory.FootprintsIn
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂))) : Prop :=
  ∀ C : (interfaceBaseOverlapGraph X.lower X.verticalDefects).ConnectedComponent,
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      (interfaceBaseFootprintComponents X.lower X.verticalDefects C).1 ⊆ W

/-- The total exact excess of a three-stage history, the proof of Proposition 3.28 [`prop:interface-perturbed-history-budget`]. -/
def CompleteInterfaceHistory.excess (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) : ℝ :=
  (TiltedIsing.isingEnergy n X.interface : ℝ) - TiltedIsing.isingEnergy n φ.1

/-- Telescoping identifies this excess with the lower and vertical
stage excesses, without a numerical estimate. -/
theorem CompleteInterfaceHistory.excess_eq_stages
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ) :
    X.excess = X.lower.excess +
      ((TiltedIsing.isingEnergy n X.interface : ℝ) -
        TiltedIsing.isingEnergy n X.lower.finalSurface) := by
  unfold CompleteInterfaceHistory.excess twoStepHistory.excess
  ring

/-- A base object's whole assigned footprint lies in the patch whenever
the complete history's old footprints do. -/
theorem CompleteInterfaceHistory.assignedFootprint_subset
    (X : CompleteInterfaceHistory n Θ₁ Θ₂ φ hφ)
    (W : Set (QuotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂)))
    (hW : X.FootprintsIn W) (d : InterfaceBaseObject X.lower X.verticalDefects) :
    quotientOrientedFace (tiltedTorusQuotientCarrier n Θ₁ Θ₂) ''
      interfaceBaseAssignedFootprint X.lower X.verticalDefects d ⊆ W := by
  rintro q ⟨r, hr, rfl⟩
  apply hW ((interfaceBaseOverlapGraph X.lower X.verticalDefects).connectedComponentMk d)
  refine ⟨r, Set.mem_iUnion₂.mpr ⟨d, ?_, hr⟩, rfl⟩
  exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl

end
end TiltedIsing.Impl.Interface
