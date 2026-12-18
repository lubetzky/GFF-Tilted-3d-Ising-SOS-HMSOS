-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionShellPlacement
public import TiltedIsing.Impl.Reference.SelectedCenteredProjectedBudget
public import TiltedIsing.Impl.Reference.PositionShellTrim
import TiltedIsing.Impl.Reference.SelectedCenteredPairOrder
import Mathlib.Tactic

/-! # Shared positive-degree Wick subset labels for the shells -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

section

variable {r m : ℕ} {f src : Fin (r+1) → ℕ}

/-- Retained occurrences of a tuple of incoming words. Each discarded
black occurrence has a white partner. The retained word has positive
even degree. -/
structure NativePositionRetainedSubset (f : Fin (r+1) → ℕ)
    (β : ∀ i, Fin (f i) → Bool × Bool) where
  slots : ∀ i, Finset (Fin (f i))
  positive : 0 < ∑ i, (slots i).card
  even : Even (∑ i, (slots i).card)
  balanced :
    firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists slots)).val) .fastWhite =
    firstTreeRoleCount (referenceUV_torusPlacedRole β
      (Classical.choice (centeredProjected_placement_exists slots)).val) .fastBlack

variable {β : ∀ i, Fin (f i) → Bool × Bool}
variable (K : NativePositionRetainedSubset f β)

/-- The canonical placement used by the native Wick subset readout. -/
@[expose] noncomputable def NativePositionRetainedSubset.placement :=
  (Classical.choice (centeredProjected_placement_exists K.slots)).val

/-- Assign the contracted and retained roles by occurrence. -/
@[expose] noncomputable def NativePositionRetainedSubset.role :=
  referenceUV_torusPlacedRole β K.placement

/-- The number of contracted pairs. -/
@[expose] noncomputable def NativePositionRetainedSubset.pairs :=
  firstTreeRoleCount K.role .fastBlack

/-- The degree of the surviving Wick word. -/
@[expose] noncomputable def NativePositionRetainedSubset.degree :=
  firstTreeRoleCount K.role .external

theorem NativePositionRetainedSubset.degree_eq :
    K.degree = ∑ i, (K.slots i).card := by
  let p := Classical.choice (centeredProjected_placement_exists K.slots)
  simpa only [NativePositionRetainedSubset.degree, NativePositionRetainedSubset.role,
    NativePositionRetainedSubset.placement, Fintype.card_fin] using
    Fintype.card_congr (nativeCenteredExternalLabels β p.val p.property.1)

theorem NativePositionRetainedSubset.degree_pos : 0 < K.degree :=
  K.degree_eq.symm ▸ K.positive

theorem NativePositionRetainedSubset.degree_even : Even K.degree :=
  K.degree_eq.symm ▸ K.even

/-- The ordered black, white and exterior occurrence enumeration. -/
@[expose] noncomputable def NativePositionRetainedSubset.pick :
    Fin K.pairs ⊕ (Fin K.pairs ⊕ Fin K.degree) ≃ Σ i, Fin (f i) :=
  centeredProjectedWickSlot β K.placement K.balanced

/-- The Wick family retains the sign of the relabelling of the original
ordered incoming words. -/
@[expose] noncomputable def NativePositionRetainedSubset.occurrences :
    GaussianOccurrenceFamily (Fin (r+1)) (K.pairs+K.pairs+K.degree) :=
  firstTreeOccurrenceRelabel (jetKernelOneStepInputFamily f)
    (firstTreeBalancedRoleEnum K.role K.balanced)

/-- The surviving chirality and Grassmann type. -/
@[expose] noncomputable def NativePositionRetainedSubset.colors : Fin K.degree → Bool × Bool :=
  fun l => let p := K.pick (.inr (.inr l)); β p.1 p.2

/-- The surviving derivatives stay on the same occurrences. -/
@[expose] noncomputable def NativePositionRetainedSubset.directions
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) : Fin K.degree → List (Fin 2) :=
  fun l => let p := K.pick (.inr (.inr l)); dirs p.1 p.2

/-- The position coefficient of a retained subset, summed over the Wick
histories with the same ordered exterior word. A single vertex uses
the same formula with the empty spanning tree. The factor multiplying
each row is the rooted factorial and the supplied input field scaling.
For the ordinary logarithm use the additional reciprocal vertex count. -/
@[expose] noncomputable def NativePositionRetainedSubset.coefficient
    (geometry : NativePositionShellGeometry) (root : Fin (r+1))
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (keepSource : Fin m → Σ i, Fin (src i))
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor : ℂ) :
    VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ := by
  classical
  let A := K.occurrences
  let χ (l : Fin K.pairs) := (β (K.pick (.inl l)).1 (K.pick (.inl l)).2).1
  let ψ (l : Fin K.pairs) := (β (K.pick (.inr (.inl l))).1 (K.pick (.inr (.inl l))).2).1
  let anchor : Fin K.degree ⊕ Fin m := .inl ⟨0, K.degree_pos⟩
  let factor := orderFactor * (r.factorial : ℂ)⁻¹ * ∏ i, inputScale i ^ (f i / 2)
  exact ∑ H : JetKernelOneStepWickHistories A.blackVertex A.whiteVertex,
    nativePositionPlacedHistoryRow geometry A K.pick H root χ ψ dirs keepSource anchor U factor

/-- The outgoing labels and field types are independent of the
translation domain and the covariance. Only the resulting measures
depend on those data. -/
@[expose] noncomputable def NativePositionRetainedSubset.trim
    (dirs : ∀ i, Fin (f i) → List (Fin 2)) (hm : m ≤ 1) :
    NativePositionTrim K.degree m (K.directions dirs) :=
  nativePositionTrimOfPositive (K.directions dirs) K.degree_even K.degree_pos hm

/-- A normalized Taylor row on the common subset labels. -/
@[expose] noncomputable def NativePositionRetainedSubset.trimmedCoefficient
    (geometry : NativePositionShellGeometry) (trimGeometry : NativePositionTrimGeometry)
    (root : Fin (r+1)) (dirs : ∀ i, Fin (f i) → List (Fin 2))
    (keepSource : Fin m → Σ i, Fin (src i)) (hm : m ≤ 1)
    (U : ∀ i, VectorMeasure ((Fin (f i) ⊕ Fin (src i)) → ℝ × ℝ) ℂ)
    (inputScale : Fin (r+1) → ℂ) (orderFactor ζ : ℂ) (branch : (K.trim dirs hm).Branch) :
    VectorMeasure ((Fin K.degree ⊕ Fin m) → ℝ × ℝ) ℂ :=
  (ζ⁻¹ ^ (K.degree / 2)) •
    (K.trim dirs hm).measure trimGeometry
      (K.coefficient geometry root dirs keepSource U inputScale orderFactor) branch

end

end TiltedIsing.Impl.Reference.Packet7R1
