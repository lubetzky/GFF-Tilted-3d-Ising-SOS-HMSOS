-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneLeafCollapse
public import TiltedIsing.Impl.Reference.PlaneTargetCoordinates
import Mathlib.Tactic

/-! # Flavour neutrality of the plane blocks

Step (b4-leaf).  The plane colours of a block determine the jet labels of its occurrences: the plane
colour of a jet label is a bijection (`planeColourOfLabel_injective`).  A plane block is flavour
neutral if the flavour charges of the jet labels of its colours cancel.  This is the plane form of
the flavour neutrality of the kernel `K_j`, required by the center-charge dictionary of the plane
readout (`wickCenterCharges_eq_retainedCharge`). -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The jet label whose plane colour is `c`. -/
@[expose] noncomputable def labelOfColour (D : AdaptedInfraredCutoffData) (c : Bool × Bool) :
    Fin 4 :=
  packet7C3SeedJetLabel D (if c.1 then 1 else -1) (!c.2)

theorem planeColourOfLabel_labelOfColour (D : AdaptedInfraredCutoffData) (c : Bool × Bool) :
    planeColourOfLabel D (labelOfColour D c) = c := by
  unfold planeColourOfLabel labelOfColour
  rw [seedJetLabel_chirality, seedJetLabel_colour]
  cases c with
  | mk a b => cases a <;> cases b <;> simp

theorem labelOfColour_planeColourOfLabel (D : AdaptedInfraredCutoffData) (a : Fin 4) :
    labelOfColour D (planeColourOfLabel D a) = a :=
  planeColourOfLabel_injective D (planeColourOfLabel_labelOfColour D _)

/-- A plane block is flavour neutral if the flavour charges of the jet labels of its colours cancel. -/
@[expose] def PlaneFlavourNeutral (D : AdaptedInfraredCutoffData) {f : ℕ}
    (col : Fin f → Bool × Bool) : Prop :=
  ∑ x, referenceFlavorCharge (labelOfColour D (col x)) = 0

section

variable {r q n : ℕ} {f : Fin (r + 1) → ℕ}

/-- Flavour neutrality of the plane blocks gives the flavour neutrality of the words of the
lattice family, for every flavour assignment matching the colours. -/
theorem hneutral_of_planeFlavourNeutral
    (D : AdaptedInfraredCutoffData)
    (A : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + (n + 1)))
    (pick : Fin q ⊕ (Fin q ⊕ Fin (n + 1)) ≃ Σ i, Fin (f i))
    (hwords : ∀ v, A.words v =
      List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩)))
    (σ : Equiv.Perm (Fin q)) (w : Fin q → Fin 2) (α : Fin (n + 1) → Fin 4)
    (col : ∀ v, Fin (f v) → Bool × Bool) (hflav : ∀ v, PlaneFlavourNeutral D (col v))
    (hmatch : ∀ v x, planeColourOfLabel D
        (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) = col v x)
    (v : Fin (r + 1)) :
    ∑ i, referenceFlavorCharge (routedSlotLabels σ w α ((A.words v).get i)) = 0 := by
  have h1 : ∀ x, routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩)) =
      labelOfColour D (col v x) := fun x => by
    rw [← hmatch v x, labelOfColour_planeColourOfLabel]
  have key : ∀ (L : List (Fin (q + q + (n + 1))))
      (hL : L = List.ofFn (fun x : Fin (f v) => slotEnum q (n + 1) (pick.symm ⟨v, x⟩))),
      ∑ i : Fin L.length, referenceFlavorCharge (routedSlotLabels σ w α (L.get i)) =
        ∑ x : Fin (f v), referenceFlavorCharge
          (routedSlotLabels σ w α (slotEnum q (n + 1) (pick.symm ⟨v, x⟩))) := by
    intro L hL
    subst hL
    simp only [List.get_ofFn]
    exact Fintype.sum_equiv (finCongr (by simp)) _ _ fun i => by simp
  rw [key _ (hwords v)]
  simp only [h1]
  exact hflav v

end

end TiltedIsing.Impl.Reference.Packet7R1
