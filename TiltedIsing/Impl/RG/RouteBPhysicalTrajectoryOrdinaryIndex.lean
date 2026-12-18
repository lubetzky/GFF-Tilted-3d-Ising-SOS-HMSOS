-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBPhysicalTrajectoryOrdinaryRows
import all TiltedIsing.Impl.RG.SelectedReceiverAction

/-! # The index of the staged ordinary plane step

The rows of `StagedOrdinaryGroupedPlaneStep` are the Taylor branches of the grouped ordinary cuts
and the restored Dirac contacts.  We name its index set, labels and rows, and restate the step as a
statement about the setwise sums of these rows (`stagedOrdinaryStep_iff`). -/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The grouped ordinary cuts. -/
abbrev OrdCutIndex := Σ r, FiniteWindowGroupedCutIndex r

/-- The retained subset of a grouped ordinary cut. -/
@[expose, reducible] noncomputable def ordCut (p : OrdCutIndex) := finiteWindowGroupedCut p.2.1 p.2.2

/-- The Taylor trim of a grouped ordinary cut. -/
@[expose, reducible] noncomputable def ordTrim (p : OrdCutIndex) :=
  (ordCut p).trim (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)

/-- The rows of the staged ordinary step: Taylor branches of cuts, and local labels. -/
abbrev OrdRowIndex := NativePositionTrimFamilyLabel ordTrim ⊕ NativePositionLocalLabel 0

/-- The field degree of a row. -/
@[expose] noncomputable def ordDeg : OrdRowIndex → ℕ :=
  Sum.elim (fun p => (ordCut p.1).degree) (nativePositionLocalWordLabels.degree 0)

/-- The colours of a row. -/
@[expose] noncomputable def ordColors : ∀ b : OrdRowIndex, Fin (ordDeg b) → Bool × Bool :=
  fun b => Sum.rec (motive := fun x => Fin (ordDeg x) → Bool × Bool)
    (fun p => (ordCut p.1).colors) (fun l => nativePositionLocalWordLabels.colors 0 l) b

/-- The derivative lists of a row. -/
@[expose] noncomputable def ordDirs : ∀ b : OrdRowIndex, Fin (ordDeg b) → List (Fin 2) :=
  fun b => Sum.rec (motive := fun x => Fin (ordDeg x) → List (Fin 2))
    (fun p => (ordTrim p.1).directions p.2) (fun l => nativePositionLocalWordLabels.directions 0 l) b

theorem ordDirs_length_le (b : OrdRowIndex) (l : Fin (ordDeg b)) : (ordDirs b l).length ≤ 2 := by
  rcases b with ⟨p, t⟩ | p
  · exact receiverCap (ordTrim p) (fun k => selectedPlaneDirections_length_le_two
      ((p.2.1 ((ordCut p).pick (.inr (.inr k))).1).2 ((ordCut p).pick (.inr (.inr k))).2)) t l
  · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l

/-- The sector word of a row. -/
@[expose] noncomputable def ordLab (b : OrdRowIndex) : SectorWord 0 :=
  ⟨ordDeg b, fun l => (ordColors b l, receiverJet (ordDirs b l) (ordDirs_length_le b l)), Fin.elim0⟩

/-- The rows of the staged ordinary step at the cut geometry `G`, outgoing divisor `ζ`, incoming
table `U` and restored seed `a`. -/
@[expose] noncomputable def ordRow (G : NativePositionShellGeometry) (ζ : ℂ) (U : SelectedPlaneWords)
    (a : NativePositionLocalLabel 0 → ℂ) : ∀ b : OrdRowIndex, VM (ordDeg b) 0 :=
  fun b => Sum.rec (motive := fun x => VM (ordDeg x) 0)
    (fun b => nativePositionTrimFamily ordTrim nativePositionTrimGeometryP ζ
      (fun p => finiteWindowGroupedOrdinaryCutAt G U p.2) b)
    (fun l => VectorMeasure.dirac 0 (a l)) b

theorem hasSum_iff_of_lab {S : Type*} (lab lab' : S → SectorWord 0) (hl : ∀ b, lab b = lab' b)
    (q : SectorWord 0) (F : (lab ⁻¹' {q}) → ℂ) (F' : (lab' ⁻¹' {q}) → ℂ)
    (hF : ∀ b : lab ⁻¹' {q}, F b = F' ⟨b.1, by rw [mem_preimage, ← hl]; exact b.2⟩) (x : ℂ) :
    HasSum F x ↔ HasSum F' x := by
  have h : lab = lab' := funext hl
  subst h
  have : F = F' := funext fun b => hF b
  subst this
  exact Iff.rfl

/-- The staged ordinary step in terms of the rows `ordRow`. -/
theorem stagedOrdinaryStep_iff (D : AdaptedInfraredCutoffData) (z ζ : ℂ) (j : ℕ)
    (U : SelectedPlaneWords) (a : NativePositionLocalLabel 0 → ℂ)
    (v : ∀ y : SectorWord 0, VM y.1 0) :
    StagedOrdinaryGroupedPlaneStep D z ζ j U a v ↔
      ∀ q E, MeasurableSet E → HasSum (fun b : ordLab ⁻¹' {q} =>
        (cast (congrArg (fun y : SectorWord 0 => VM y.1 0) b.property)
          (ordRow (nativePositionShellGeometryPAtRatio D j z) ζ U a b.val)) E) (v q E) := by
  unfold StagedOrdinaryGroupedPlaneStep
  dsimp only
  refine forall_congr' fun q => forall_congr' fun E => imp_congr_right fun hE => ?_
  refine hasSum_iff_of_lab _ _ ?_ q _ _ ?_ _
  · intro b
    rcases b with ⟨p, t⟩ | l <;> rfl
  · rintro ⟨⟨⟨p, t⟩ | l, h⟩⟩ <;> rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
