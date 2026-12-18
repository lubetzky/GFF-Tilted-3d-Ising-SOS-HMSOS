-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowPricedTrimFibre
public import TiltedIsing.Impl.Reference.PlaneRowsNeutral
import TiltedIsing.Impl.Reference.PlaneRowsZero

/-! # Flavour neutrality of signed prepared word fibres -/

public section

open MeasureTheory Set

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open TiltedIsing.Impl.Reference Packet7R1

/-- Grouping a signed ordinary table preserves flavour neutrality.
This applies to the seed and to rows with canonicalized derivative labels. -/
theorem finiteWindowPreparedFibre_neutral_or_zero_of_setwise
    {I : Type*} (D : AdaptedInfraredCutoffData) (p : I → SectorWord 0)
    (row : ∀ i, VM (p i).1 0) (v : ∀ q : SectorWord 0, VM q.1 0)
    (hRow : ∀ i, PlaneFlavourNeutral D (Prod.fst ∘ (p i).2.1) ∨ row i = 0)
    (hSum : ∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} => (cast (congrArg (fun z : SectorWord 0 => VM z.1 0)
        (show p i.val = q from i.property)) (row i.val)) E) (v q E)) :
    ∀ q, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ v q = 0 := by
  intro q
  by_cases hq : PlaneFlavourNeutral D (Prod.fst ∘ q.2.1)
  · exact Or.inl hq
  · right
    ext E hE
    have hZero (i : p ⁻¹' {q}) :
        (cast (congrArg (fun z : SectorWord 0 => VM z.1 0)
          (show p i.val = q from i.property)) (row i.val)) E = 0 := by
      obtain ⟨i,hi⟩ := i
      change p i = q at hi
      subst q
      have h := (hRow i).resolve_left hq
      simp [h]
    rw [← (hSum q E hE).tsum_eq, tsum_congr hZero, tsum_zero, VectorMeasure.zero_apply]

/-- Ordinary Taylor branches and restored atoms pass their flavour
neutrality to the next grouped receiving table. -/
theorem finiteWindowPreparedTrimFibre_neutral_or_zero_of_setwise
    {I C : Type*} {f : I → ℕ} {dirs : ∀ i, Fin (f i) → List (Fin 2)}
    (D : AdaptedInfraredCutoffData)
    (hd : ∀ i l, (dirs i l).length ≤ 2)
    (trim : ∀ i, NativePositionTrim (f i) 0 (dirs i))
    (β : ∀ i, Fin (f i) → Bool × Bool)
    (geometry : NativePositionTrimGeometry) (ζ : ℂ) (U : ∀ i, VM (f i) 0)
    (contact : C → SectorWord 0) (amp : C → ℂ)
    (v : ∀ q : SectorWord 0, VM q.1 0) :
    let p : NativePositionTrimFamilyLabel trim ⊕ C → SectorWord 0 :=
      Sum.elim (fun i => finiteWindowTrimBranchWord (trim i.1) (hd i.1) (β i.1) Fin.elim0 i.2) contact
    let row : ∀ i, VM (p i).1 0
      | .inl i => nativePositionTrimFamily trim geometry ζ U i
      | .inr i => VectorMeasure.dirac 0 (amp i)
    (∀ i, PlaneFlavourNeutral D (β i) ∨ U i = 0) →
    (∀ i, PlaneFlavourNeutral D (Prod.fst ∘ (contact i).2.1) ∨ amp i = 0) →
    (∀ q E, MeasurableSet E → HasSum
      (fun i : p ⁻¹' {q} => (cast (congrArg (fun z : SectorWord 0 => VM z.1 0)
        (show p i.val = q from i.property)) (row i.val)) E) (v q E)) →
    ∀ q, PlaneFlavourNeutral D (Prod.fst ∘ q.2.1) ∨ v q = 0 := by
  intro p row hTrim hContact hSum
  apply finiteWindowPreparedFibre_neutral_or_zero_of_setwise D p row v ?_ hSum
  rintro (⟨i,b⟩ | i)
  · change PlaneFlavourNeutral D (β i) ∨ nativePositionTrimFamily trim geometry ζ U ⟨i,b⟩ = 0
    rcases hTrim i with h | h
    · exact Or.inl h
    · right
      simp [nativePositionTrimFamily, h, NativePositionTrim.measure_zero]
  · change PlaneFlavourNeutral D (Prod.fst ∘ (contact i).2.1) ∨ VectorMeasure.dirac 0 (amp i) = 0
    exact (hContact i).imp_right (fun h => by simp [h])

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
