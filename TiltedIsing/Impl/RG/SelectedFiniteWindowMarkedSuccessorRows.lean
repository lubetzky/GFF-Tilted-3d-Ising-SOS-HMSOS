-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedContactPeriodSum
public import TiltedIsing.Impl.RG.SelectedFiniteWindowGroupedReceiving
public import TiltedIsing.Impl.RG.SelectedFiniteWindowMarkedTrimAggregateRead
public import TiltedIsing.Impl.RG.SelectedFiniteWindowPreparedFibreEnvelope
import all TiltedIsing.Impl.RG.SelectedReceiverAction
import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferBranchLabel

/-! # Signed one-mark successor rows in the common receiving labels -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
namespace MarkedSuccessor

open TiltedIsing.Impl.Reference Packet7R1

abbrev Cut := Σ r : ℕ, FiniteWindowFirstCutIndex r

@[expose] noncomputable def cut (p : Cut) := finiteWindowGroupedCut p.2.2.1 p.2.2.2

@[expose] def inputDirs (p : Cut) := fun k => selectedPlaneDirections ∘ (p.2.2.1 k).2

@[expose] noncomputable def trim (p : Cut) :=
  nativePositionTrimOfPositiveAtMostTwo ((cut p).directions (inputDirs p))
    (cut p).degree_even (cut p).degree_pos (show 1 ≤ 2 by decide)

abbrev Row := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 1

@[expose] noncomputable def degree : Row → ℕ :=
  Sum.elim (fun p => (cut p.1).degree) (nativePositionLocalWordLabels.degree 1)

@[expose] noncomputable def colors : ∀ p : Row, Fin (degree p) → Bool × Bool
  | .inl p => (cut p.1).colors
  | .inr l => nativePositionLocalWordLabels.colors 1 l

@[expose] noncomputable def dirs : ∀ p : Row, Fin (degree p) → List (Fin 2)
  | .inl p => (trim p.1).directions p.2
  | .inr l => nativePositionLocalWordLabels.directions 1 l

theorem dirs_length (p : Row) (l : Fin (degree p)) : (dirs p l).length ≤ 2 := by
  rcases p with ⟨p,b⟩ | p
  · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
      ((p.2.2.1 ((cut p).pick (.inr (.inr k))).1).2 ((cut p).pick (.inr (.inr k))).2)) b l
  · exact nativePositionLocalWordLabels_directions_length_le_two 1 p l

/-- The ordered receiving labels are shared by all cutoffs and periods. -/
@[expose] noncomputable def word (p : Row) : SelectedScalarInputWord :=
  ⟨⟨degree p, Sum.rec (fun p => (cut p.1).degree_even) (nativePositionLocalWordLabels.even 1) p,
    Sum.rec (fun p => (cut p.1).degree_pos) (nativePositionLocalWordLabels.positive 1) p⟩,
    fun l => (colors p l, receiverJet (dirs p l) (dirs_length p l))⟩

@[expose] noncomputable def label (col : Fin 1 → Fin 3) (p : Row) : SectorWord 1 :=
  ⟨(word p).1.val, (word p).2, col⟩

/-- The same retained cut is evaluated with the torus or plane shell geometry. -/
@[expose] noncomputable def raw (G : NativePositionShellGeometry) (U : SelectedPlaneWords)
    (col : Fin 1 → Fin 3) (p : Cut) : VM (cut p).degree 1 :=
  let alloc : Fin 1 → Fin (p.1+1) := fun _ => p.2.1
  let keep := finiteWindowAllocationSlots alloc
  (cut p).coefficient G 0 (inputDirs p) keep
    (fun k => U (p.2.2.1 k).1.val (finiteWindowAllocationDegree alloc k) (p.2.2.1 k).2
      (fun l => col (keep.symm ⟨k,l⟩))) (fun _ => 1) ((p.1+1 : ℂ)⁻¹)

/-- Keep the divided Taylor branches and restore the signed sum of the
local contacts as a Dirac mass at each ordered local label. -/
@[expose] noncomputable def row (G : NativePositionShellGeometry) (H : NativePositionTrimGeometry)
    (ζ : ℂ) (U : SelectedPlaneWords) (col : Fin 1 → Fin 3) : ∀ p : Row, VM (degree p) 1
  | .inl p => nativePositionTrimFamily trim H ζ (raw G U col) p
  | .inr l => VectorMeasure.dirac 0 (∑' p, finiteWindowMarkedContactAt G H ζ U col l p)

theorem directionPerm (p : Row) (l : Fin (degree p)) :
    (selectedPlaneDirections ((word p).2 l)).Perm (dirs p l) :=
  List.perm_iff_count.mpr (receiverJet_counts _ _ _)

theorem directionOrder (col : Fin 1 → Fin 3) (p : Row) :
    ordinaryJetOrder (selectedPlaneDirections ∘ (label col p).2.1) = ordinaryJetOrder (dirs p) :=
  Finset.sum_congr rfl fun l _ => (directionPerm p l).length_eq

end MarkedSuccessor
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
