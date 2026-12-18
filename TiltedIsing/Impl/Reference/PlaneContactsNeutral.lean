-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
public import TiltedIsing.Impl.Reference.PositionShellWithContacts
import Mathlib.Tactic

/-! # The local contact rows are flavour neutral or zero

Step (b4-datum), flavour charge conservation. The premise `hloc` of
`planeRowsNeutral_shellCoefficients` for the plane shell `nativePositionShellRowsP`: its local contact
rows are the Dirac atoms of the prescribed contacts `nativePositionPrescribedContacts`, which are
supported on the label whose colours are the chirality pair (marked contact) or the ordered quartic
(ordinary contact), and both have neutral flavour charge
(`planeColourCharge_true_add_false`). -/

public section

open Classical MeasureTheory

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The colours of the chirality pair of a marked contact are flavour neutral. -/
theorem planeFlavourNeutral_localPairColors (D : AdaptedInfraredCutoffData) (c : Bool) :
    PlaneFlavourNeutral D (nativePositionLocalPairColors c) := by
  unfold PlaneFlavourNeutral
  rw [Fin.sum_univ_two]
  exact planeColourCharge_true_add_false D c

/-- The colours of the ordered quartic contact are flavour neutral. -/
theorem planeFlavourNeutral_localQuarticColors (D : AdaptedInfraredCutoffData) :
    PlaneFlavourNeutral D nativePositionLocalQuarticColors := by
  unfold PlaneFlavourNeutral
  rw [Fin.sum_univ_four]
  have h1 := planeColourCharge_true_add_false D true
  have h2 := planeColourCharge_true_add_false D false
  unfold planeColourCharge at h1 h2
  simp only [nativePositionLocalQuarticColors, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Matrix.head_cons]
  linear_combination h1 + h2

/-- The prescribed local contacts vanish on the labels whose colours are not flavour neutral. -/
theorem nativePositionPrescribedContacts_eq_zero_of_not_neutral (D : AdaptedInfraredCutoffData)
    (g : ℂ) (w : ℤˣ) (j : ℕ) (m : Fin 2) (l : NativePositionLocalLabel m)
    (h : ¬ PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors m l)) :
    nativePositionPrescribedContacts D g w j m l = 0 := by
  revert l
  refine Fin.cases (motive := fun m => ∀ l : NativePositionLocalLabel m,
    ¬ PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors m l) →
      nativePositionPrescribedContacts D g w j m l = 0) ?_ ?_ m
  · intro l h
    rcases l with ⟨β, slope⟩ | β
    · rfl
    · change (if β = nativePositionLocalQuarticColors then
        ((packet7C3NativeOrdinaryHistory D g).localCoefficients j).quartic /
          ((packet7C3Parameters D).sqrtDisc : ℂ)^2 else 0) = 0
      rw [if_neg]
      rintro rfl
      exact h (planeFlavourNeutral_localQuarticColors D)
  · intro i β h
    change (if β = nativePositionLocalPairColors (decide (w = 1)) then
      nativeDivisor D g j * packet7C3ComplexOutgoingDensity D g j w /
        (((packet7InitialRadius D / 2) * (packet7C3Parameters D).sqrtDisc : ℝ) : ℂ)
      else 0) = 0
    rw [if_neg]
    rintro rfl
    exact h (planeFlavourNeutral_localPairColors D _)

/-- The local contact rows of the plane shell are flavour neutral or zero: the hypothesis `hloc` of
`planeRowsNeutral_shellCoefficients` for the prescribed contacts of `nativePositionShellRowsP`. -/
theorem planeRowsNeutral_prescribedContacts (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ)
    (j : ℕ) :
    PlaneRowsNeutral D nativePositionLocalWordLabels
      (nativePositionContactAtoms nativePositionLocalWordLabels
        (nativePositionPrescribedContacts D g w j)) := by
  intro m l
  by_cases h : PlaneFlavourNeutral D (nativePositionLocalWordLabels.colors m l)
  · exact Or.inl h
  · refine Or.inr ?_
    change VectorMeasure.dirac 0 (nativePositionPrescribedContacts D g w j m l) = 0
    rw [nativePositionPrescribedContacts_eq_zero_of_not_neutral D g w j m l h]
    exact VectorMeasure.dirac_zero

/-- One step of the plane shell with the prescribed contacts preserves the flavour neutrality
invariant, with no hypothesis on the contacts: `planeRowsNeutral_shellCoefficients` with
`planeRowsNeutral_prescribedContacts`.  The hypotheses are the finite variation of the incoming rows,
the invariant for the incoming rows, and the finite mass of the placed history densities of the
contracted tuples of neutral rows whose retained word is not neutral. -/
theorem planeRowsNeutral_shellRowsP {I : Fin 2 → Type*} (labels : NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (g : ℂ) (w : ℤˣ) (j : ℕ)
    (hz : ‖nativeStepRatio D g j‖ ≤ 1 / 2) (U : NativePositionWords labels)
    [hfin : ∀ m i, IsFiniteMeasure (U m i).variation] (hU : PlaneRowsNeutral D labels U)
    (hint : ∀ (m : Fin 2) (r : ℕ) (p : NativePositionShellTuple I m r)
      (K : NativePositionRetainedSubset (fun i => labels.degree _ (p i))
        (fun i => labels.colors _ (p i))),
      (∀ i, PlaneFlavourNeutral D (labels.colors _ (p i))) → ¬ PlaneFlavourNeutral D K.colors →
        PlaneHistoryMass D g j K 0 (fun i => labels.directions _ (p i))
          (fun i => U _ (p i))
          ((if m = 0 then ((r + 1 : ℕ) : ℂ)⁻¹ else 1) * (r.factorial : ℂ)⁻¹ *
            ∏ i, planeShellWickInputScale (nativeDivisor D g j) m i ^
              (labels.degree _ (p i) / 2))) :
    PlaneRowsNeutral D (nativePositionShellWordLabels labels nativePositionLocalWordLabels)
      (nativePositionShellRowsP labels nativePositionLocalWordLabels D g j U
        (nativePositionPrescribedContacts D g w (j + 1))) :=
  planeRowsNeutral_shellCoefficients labels nativePositionLocalWordLabels D g j hz
    nativePositionTrimGeometryP (nativeDivisor D g j)
    ((packet7C3NativeOrdinaryHistory D g).normalization j) U
    (nativePositionContactAtoms nativePositionLocalWordLabels
      (nativePositionPrescribedContacts D g w (j + 1))) hU
    (planeRowsNeutral_prescribedContacts D g w (j + 1)) hint

end TiltedIsing.Impl.Reference.Packet7R1
