-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowStagedCap
import TiltedIsing.Impl.RG.SelectedFiniteWindowNeutralPreparedFibre
import TiltedIsing.Impl.RG.SelectedFiniteWindowAuxiliaryKineticCancellation
import TiltedIsing.Impl.Reference.PlaneContactsNeutral

/-! # Flavour neutrality of the signed grouped plane successor -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- The grouped plane step preserves flavour charge on the same signed
restored contacts and Taylor fibres. Neutral cuts force any contact
with a non-neutral output label to vanish after the kinetic subtraction. -/
theorem stagedOrdinaryGroupedPlaneStep_neutral_of_cutNeutrality
    (w : Window) (g : ℝ) (j : ℕ) (U : SelectedPlaneWords)
    (v : ∀ q : SectorWord 0, VM q.1 0) :
    let z := zAt w g j
    let z' := zAt w g (j+1)
    let ζ := 1+z'
    let I := Σ r, FiniteWindowGroupedCutIndex r
    let K (p : I) := finiteWindowGroupedCut p.2.1 p.2.2
    let Y (p : I) := finiteWindowGroupedOrdinaryCutAt (nativePositionShellGeometryPAtRatio w.D j z) U p.2
    let A (p : NativePositionLocalLabel 0) :=
      (∑' k, finiteWindowGroupedPlaneOrdinaryContact w.D z ζ j U p k) - finiteWindowKineticContacts z' 0 p
    (∀ p, PlaneFlavourNeutral w.D (K p).colors ∨ Y p = 0) →
    StagedOrdinaryGroupedPlaneStep w.D z ζ j U A v →
    ∀ q, PlaneFlavourNeutral w.D (Prod.fst ∘ q.2.1) ∨ v q = 0 := by
  intro z z' ζ I K Y A hCuts hStep
  let trim (p : I) := (K p).trim
    (fun i => selectedPlaneDirections ∘ (p.2.1 i).2) (nativePositionSourceDegree_le 0)
  let labels := nativePositionLocalWordLabels
  have hAtom (p : NativePositionLocalLabel 0) :
      PlaneFlavourNeutral w.D (labels.colors 0 p) ∨ A p = 0 := by
    by_cases hp : PlaneFlavourNeutral w.D (labels.colors 0 p)
    · exact Or.inl hp
    · refine Or.inr (finiteWindowAuxiliaryPlaneContact_sub_kinetic_eq_zero_of_noncanonical
        w g j U p hCuts ?_ ?_)
      · intro χ axis h
        apply hp
        rw [h]
        exact planeFlavourNeutral_localPairColors w.D χ
      · intro h
        apply hp
        rw [h]
        exact planeFlavourNeutral_localQuarticColors w.D
  let S := NativePositionTrimFamilyLabel trim ⊕ NativePositionLocalLabel 0
  let f : S → ℕ := Sum.elim (fun p => (K p.1).degree) (labels.degree 0)
  let colors : ∀ p : S, Fin (f p) → Bool × Bool
    | .inl p => (K p.1).colors
    | .inr l => labels.colors 0 l
  let d : ∀ p : S, Fin (f p) → List (Fin 2)
    | .inl p => (trim p.1).directions p.2
    | .inr l => labels.directions 0 l
  let hd : ∀ (p : S) (l : Fin (f p)), (d p l).length ≤ 2 := fun p l => by
    rcases p with ⟨p,t⟩ | p
    · exact receiverCap (trim p) (fun k => selectedPlaneDirections_length_le_two
        ((p.2.1 ((K p).pick (.inr (.inr k))).1).2 ((K p).pick (.inr (.inr k))).2)) t l
    · exact nativePositionLocalWordLabels_directions_length_le_two 0 p l
  let p (b : S) : SectorWord 0 :=
    ⟨f b, (fun l => (colors b l, receiverJet (d b l) (hd b l))), Fin.elim0⟩
  let row : ∀ b : S, VM (f b) 0
    | .inl b => nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y b
    | .inr l => VectorMeasure.dirac 0 (A l)
  have hNeutral (b : S) : PlaneFlavourNeutral w.D (Prod.fst ∘ (p b).2.1) ∨ row b = 0 := by
    rcases b with ⟨k,t⟩ | l
    · change PlaneFlavourNeutral w.D (K k).colors ∨
        nativePositionTrimFamily trim nativePositionTrimGeometryP ζ Y ⟨k,t⟩ = 0
      exact (hCuts k).imp_right (fun h => by simp [nativePositionTrimFamily, h, NativePositionTrim.measure_zero])
    · change PlaneFlavourNeutral w.D (labels.colors 0 l) ∨ VectorMeasure.dirac 0 (A l) = 0
      exact (hAtom l).imp_right (fun h => by simp [h])
  exact finiteWindowPreparedFibre_neutral_or_zero_of_setwise w.D p row v hNeutral hStep

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
