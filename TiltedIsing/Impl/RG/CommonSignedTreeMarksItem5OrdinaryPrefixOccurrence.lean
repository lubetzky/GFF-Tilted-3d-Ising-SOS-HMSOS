-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5OrdinaryFieldOccurrence

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RootedBirthRequestMass

/-! # Occurrence recentering of ordinary inputs at every depth -/

public section

open scoped ENNReal

namespace TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix

open Item5RemainderSlot (trimOccurrenceMass)

variable {D : KernelChart}

private theorem trimOccurrenceMass_of_subsingleton (A : Item5AddressFamily)
    (hA : Subsingleton A.Ix) (F : Item5Cutoff)
    (w : List (Option ℕ) → List Item5WickLink → List (Pt × Pt) → ENNReal) (W : ENNReal)
    (i : A.Ix) : trimOccurrenceMass A F w W i = W * A.cutoffMass F w := by
  let _ : Unique A.Ix := ⟨⟨i⟩, fun a => hA.elim a i⟩
  rw [← tsum_trimOccurrenceMass_eq A F w W, tsum_fintype, Fintype.sum_unique]
  rfl

/-- The ordinary predecessor has a translation-invariant mass at each
transported occurrence, with the original tag and segment weight. -/
theorem translateRemainder_ordinary_mass (X : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ∀ i : (X.addressRemainder j p).Ix,
      trimOccurrenceMass (X.addressRemainder j (p.translateSources t)) F w W
        (X.translateRemainder t j p i) = trimOccurrenceMass (X.addressRemainder j p) F w W i := by
  induction j with
  | zero =>
    intro p w i
    have hu (p : Item5RemainderSlot) : Subsingleton (X.addressRemainder 0 p).Ix := by
      rw [addressRemainder]
      split <;> exact inferInstanceAs (Subsingleton Unit)
    rw [trimOccurrenceMass_of_subsingleton _ (hu _), trimOccurrenceMass_of_subsingleton _ (hu _)]
    exact congrArg (W * ·) (X.addressRemainder_zero_ordinary_recenter F τ keep l x t)
  | succ j ih =>
    intro p w i
    let A := X.addressRemainder j
    let G (p : Item5RemainderSlot) := X.addressField j p A
    let T := X.translateField j t (X.translateRemainder t j)
    have h := X.translateField_ordinary_mass_of_earlier j t A (X.translateRemainder t j)
      F w W l x ih
    exact Item5RemainderSlot.translateTrimAddresses_ordinary_mass D j (A := G) T l x F w W h i

/-- The same occurrence recentering applies to the chronological
ordinary change, including the inherited and ratio-marked carries. -/
theorem translateRemainderChange_ordinary_mass (X Y : Item5PrimitivePrefix D) (j : ℕ) (t : Pt)
    (F : Item5Cutoff) (τ : ℝ) (keep : List (Option ℕ) → Prop) (W : ENNReal)
    {n : ℕ} (l : Fin n → JetLeg) (x : Fin n → Pt) :
    let p : Item5RemainderSlot := ⟨[], n, l, x⟩
    let w := Item5AddressFamily.allSegmentsWeight D τ keep
    ∀ i : (X.addressRemainderChange Y j p).Ix,
      trimOccurrenceMass (X.addressRemainderChange Y j (p.translateSources t)) F w W
        (X.translateRemainderChange Y t j p i) =
        trimOccurrenceMass (X.addressRemainderChange Y j p) F w W i := by
  induction j with
  | zero =>
    intro p w i
    have hu (p : Item5RemainderSlot) : Subsingleton (X.addressRemainderChange Y 0 p).Ix :=
      inferInstanceAs (Subsingleton Unit)
    rw [trimOccurrenceMass_of_subsingleton _ (hu _), trimOccurrenceMass_of_subsingleton _ (hu _)]
    exact congrArg (W * ·) (X.addressRemainderChange_zero_ordinary_recenter Y F τ keep l x t)
  | succ j ih =>
    intro p w i
    let A := X.addressRemainder j
    let B := Y.addressRemainder j
    let C := X.addressRemainderChange Y j
    let G (p : Item5RemainderSlot) := X.addressFieldChange Y j p A B C
    let T := X.translateFieldChange Y j t (X.translateRemainder t j)
      (Y.translateRemainder t j) (X.translateRemainderChange Y t j)
    have h := X.translateFieldChange_ordinary_mass_of_earlier Y j t A B C (X.translateRemainder t j)
      (Y.translateRemainder t j) (X.translateRemainderChange Y t j) F w W l x
      (X.translateRemainder_ordinary_mass j t F τ keep W l x) ih
    exact Item5RemainderSlot.translateTrimAddresses_ordinary_mass D j (A := G) T l x F w W h i

end TiltedIsing.Impl.RG.Packet3.Item5PrimitivePrefix
