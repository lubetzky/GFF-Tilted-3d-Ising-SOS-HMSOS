-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.W4MarkedContactIdent
public import TiltedIsing.Impl.RG.SelectedReceiverAction
public import TiltedIsing.Impl.RG.SelectedReceiverMoments
public import TiltedIsing.Impl.RG.FiniteWindowTwoRunOccurrenceSums
import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # Local coefficient and source-count bridges for the selected receiver -/

@[expose] public section

open MeasureTheory
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
open TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open scoped BigOperators

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

/-- The selected receiving contact at the canonical two-leg marked label is the
sum of calibrated contact atoms, with each selected source colour and
chirality visible. -/
theorem receiverContact_markedPair_atoms (D : AdaptedInfraredCutoffData) (g : ℝ)
    (c : Fin 3 → Bool → ℂ) (j : ℕ) (col : Fin 1 → Fin 3) (ω : Bool) :
    receiverContact D g c j 2 1
        (fun k => (nativePositionLocalPairColors ω k, JetMultiIndex.zero)) col =
      VectorMeasure.dirac 0
        (∑ η : Bool, c (col 0) η / packet9InitialDensity D g (if η then 1 else -1) *
          (nativeDivisor D g j)⁻¹ *
          nativePositionPrescribedMarkedContacts D g (if η then 1 else -1) j
            (nativePositionLocalPairColors ω)) := by
  simp [receiverContact, nativePositionLocalPairColors]

/-- The ordered source-slot equivalence of a selected scalar shape accounts for
exactly two source slots across its positive field vertices. -/
theorem selectedP180Shape_sourceCount_total (d : SelectedP180ScalarShape) :
    ∑ i : Fin (d.r + 1), d.sources i = 2 := by
  simpa using (Fintype.card_congr d.sourceSlots).symm

/-- No positive field vertex of a selected scalar shape carries more than the
two source slots available to the whole shape. -/
theorem selectedP180Shape_sourceCount_le_two (d : SelectedP180ScalarShape)
    (i : Fin (d.r + 1)) : d.sources i ≤ 2 := by
  have h := Finset.single_le_sum (f := d.sources)
    (fun k _ => Nat.zero_le (d.sources k)) (Finset.mem_univ i)
  rw [selectedP180Shape_sourceCount_total d] at h
  exact h

/-- Each vertex named by one of the two source slots has positive source
capacity; together with the preceding bound its capacity is one or two. -/
theorem selectedP180SourceOrdinal_sourceCount_pos (d : SelectedP180ScalarShape)
    (s : Fin 2) : 0 < d.sources (d.sourceSlots s).1 := by
  have h := (d.sourceSlots s).2.isLt
  omega

/-- The two-source receiver has no Taylor subtraction or prescribed contact.
Incoming mass supplies the finite variation and second moments required by
the action identity. -/
theorem receiverAction_twoMarks_of_incomingMass (D : AdaptedInfraredCutoffData)
    (g κ : ℝ) (c : Fin 3 → Bool → ℂ) (V : State)
    (hκ : 0 < κ) (hMass : incomingMass D g κ V)
    (j f : ℕ) (he : Even f) (hf : 0 < f) (col : Fin 2 → Fin 3)
    (α : Fin f → Bool × Bool) (p : Slots f 2 → Plane) (hp : ∑ a, p a = 0) :
    receiverAction D (receiverWords D g c j (V j)) col α p =
      receiverAction D (prepared D g j (V j)) col α p := by
  have hInputs := receiverActionMassInputs_of_incomingMass D g κ V hκ hMass
  have hLocal : receiverLocalAction D (prepared D g j (V j)) col α p = 0 := by
    simp [receiverLocalAction, receiverAlt, receiverLocal]
  have hContact : receiverAction D (receiverContact D g c j) col α p = 0 := by
    have hAtom (β : ReceiverLegs f) : receiverContact D g c j f 2 β col = 0 := by
      simp [receiverContact]
    have hLeaf (β : ReceiverLegs f) (q : Slots f 2 → Plane) :
        receiverLeaf D (receiverContact D g c j f 2 β col)
          (selectedPlaneDirections ∘ β) q = 0 := by
      rw [hAtom]
      simp [receiverLeaf, planeLeafSymbolTerm, planeLeafReadout]
    unfold receiverAction receiverAlt
    simp only [hLeaf, mul_zero, Finset.sum_const_zero]
  apply receiverAction_of_contacts (he := he) (hf := hf) (hm := by omega)
    D g c j (V j) col α p hp
  · intro β
    exact (hInputs.1 j f 2 he hf (by omega) col β)
  · exact hInputs.2 j f 2 he hf (by omega) col
  · exact hLocal.trans hContact.symm

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
