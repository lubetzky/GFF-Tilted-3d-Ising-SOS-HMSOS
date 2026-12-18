-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarObservation
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityKernel

/-! # Complete marked spin changes on embedded transverse windows

§6.3.1 [`sec:hmsos-reconstruction`]. The window here is transverse: the pullback retains
the whole infinite sorting column. Finiteness of the actual change set is
proved from the column ends. There is no vertical cutoff in the mark.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open TiltedIsing.Impl.Sos
open scoped Classical
noncomputable section

/-- Two sorting columns with the prescribed ends differ at only finitely
many levels. This does not require a quantitative height cutoff. -/
theorem hmsosColumnChanges_finite (ω ν : ℤ → Bool) (hω : HasEnds ω) (hν : HasEnds ν) :
    {z | ω z ≠ ν z}.Finite := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hω
  obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hν
  apply (Set.finite_Ico (min a c) (max b d)).subset
  intro z hz
  constructor
  · by_contra hn
    exact hz ((ha z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_left _ _))).trans
      (hc z (lt_of_lt_of_le (lt_of_not_ge hn) (min_le_right _ _))).symm)
  · by_contra hn
    exact hz ((hb z (le_trans (le_max_left _ _) (le_of_not_gt hn))).trans
      (hd z (le_trans (le_max_right _ _) (le_of_not_gt hn))).symm)

/-- Actual isolated spin changes on a finite transverse window form a
finite cube set, even though every whole sorting column is retained. -/
theorem hmsosEmbeddedChanges_finite {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) :
    {c | squareOfCube c ∈ S ∧ hmsosIsolatedSpinChange φ σ D c = true}.Finite := by
  classical
  have hx (x : Square) :
      {z | column σ.1 x z ≠ column (sosSpin φ.quotientHeight.val) x z}.Finite := by
    apply hmsosColumnChanges_finite _ _ (σ.2.2.1.1 x)
    refine ⟨⟨φ.quotientHeight.val x, ?_⟩, ⟨φ.quotientHeight.val x, ?_⟩⟩
    · intro z hz
      simp [column, fiber, setCubeCoord, sosSpin, hz]
    · intro z hz
      simp [column, fiber, setCubeCoord, sosSpin, not_lt.mpr hz]
  have hf : (⋃ x ∈ S,
      (fun z : ℤ => (x.1, x.2, z)) ''
        {z | column σ.1 x z ≠ column (sosSpin φ.quotientHeight.val) x z}).Finite :=
    S.finite_toSet.biUnion (fun x _ => (hx x).image _)
  apply hf.subset
  rintro c ⟨hc, hm⟩
  have hm' : σ.1 c ≠ sosSpin φ.quotientHeight.val c := by
    unfold hmsosIsolatedSpinChange at hm
    split_ifs at hm with hD
    exact of_decide_eq_true hm
  refine Set.mem_iUnion.mpr ⟨squareOfCube c, Set.mem_iUnion.mpr ⟨hc, ?_⟩⟩
  refine ⟨c.2.2, ?_, ?_⟩
  · simpa [column, fiber, setCubeCoord, squareOfCube] using hm'
  · rfl

/-- Pull back a complete marked defect to an embedded transverse sheet.
All its sorting heights are retained. This has the same period-independent
target as the planar observation map. -/
def hmsosEmbeddedPeriodicMark {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) : HmsosPlanarDefectMark :=
  (S.filter fun x => QuotientAddGroup.mk x ∈ D,
    (hmsosEmbeddedChanges_finite φ σ D S).toFinset)

/-- The full spin-change function of the datum agrees on the sheet
with the change-set mark, at every height. -/
theorem hmsosEmbeddedPeriodicMark_spinChange {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square)
    (c : Cube) (hc : squareOfCube c ∈ S) :
    decide (c ∈ (hmsosEmbeddedPeriodicMark φ σ D S).2) =
      hmsosIsolatedSpinChange φ σ D c := by
  simp only [hmsosEmbeddedPeriodicMark, Set.Finite.mem_toFinset, hc, true_and,
    Set.mem_setOf_eq, Bool.decide_eq_true]

/-- Projection recovers the whole quotient support when the sheet covers
it. The injectivity condition used for embedded windows is not needed
for this surjectivity half. -/
theorem hmsosEmbeddedPeriodicMark_support_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square)
    (hcover : ∀ v ∈ D, ∃ x ∈ S,
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = v) :
    (hmsosEmbeddedPeriodicMark φ σ D S).1.image
      (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D := by
  classical
  ext v
  simp only [hmsosEmbeddedPeriodicMark, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx
  · intro hv
    obtain ⟨x, hx, rfl⟩ := hcover v hv
    exact ⟨x, ⟨hx, hv⟩, rfl⟩

/-- Expansion of a finite planar mark into its full spin-change function.
This is an injective encoding; there is no restriction in sorting height. -/
def hmsosExpandPlanarMark (d : HmsosPlanarDefectMark) : Finset Square × (Cube → Bool) :=
  (d.1, fun c => decide (c ∈ d.2))

/-- The datum pulled back to the entire transverse sheet `S × ℤ`.
This formula is defined on every raw datum; the actual-state theorem
below identifies it with a finite planar change set. -/
def hmsosPullbackPeriodicDatum {n Θ₁ Θ₂ : ℕ+} (S : Finset Square)
    (d : HmsosLocalDefectDatum n Θ₁ Θ₂) : Finset Square × (Cube → Bool) :=
  (S.filter (fun x => QuotientAddGroup.mk x ∈ d.support),
    fun c => decide (squareOfCube c ∈ S) && d.spinChange c)

theorem hmsosEmbeddedPeriodicMark_expand {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) :
    hmsosExpandPlanarMark (hmsosEmbeddedPeriodicMark φ σ D S) =
      hmsosPullbackPeriodicDatum S ⟨D, hmsosIsolatedSpinChange φ σ D⟩ := by
  apply Prod.ext
  · rfl
  · funext c
    by_cases hc : squareOfCube c ∈ S
    · simpa only [hmsosExpandPlanarMark, hmsosPullbackPeriodicDatum, hc,
        decide_true, Bool.true_and] using hmsosEmbeddedPeriodicMark_spinChange φ σ D S c hc
    · simp [hmsosExpandPlanarMark, hmsosPullbackPeriodicDatum,
        hmsosEmbeddedPeriodicMark, hc]

/-- The complete periodic local list pulled back to a transverse sheet.
The selection is exactly the full-footprint intersection with `A`;
only its data representation changes. -/
def hmsosEmbeddedPeriodicList {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) :
    Finset HmsosPlanarDefectMark :=
  ((quotientSupportComponentFamily (periodicFootprintQuotient n Θ₁ Θ₂)
    (quotientFiberDefectSupportFinset (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight σ)).filter fun D =>
        ∃ t ∈ periodicFootprintPattern φ D,
          t.1 ∈ A ∨ quotientNeighbor (diagonalLattice n Θ₁ Θ₂) t.1 t.2 ∈ A).image
    (fun D => hmsosEmbeddedPeriodicMark φ σ D S)

/-- Equality with the pullback of the *actual* complete marked list.
On an embedded sheet containing each selected component this identifies
its entire spin change and its support; it is not an equality of cropped
vertical observations. Projection recovers the quotient supports by
`hmsosEmbeddedPeriodicMark_support_image`. -/
theorem hmsosEmbeddedPeriodicList_eq_pullback {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) :
    (hmsosEmbeddedPeriodicList φ σ A S).image hmsosExpandPlanarMark =
      (hmsosDefectListRepresentative φ A σ).image (hmsosPullbackPeriodicDatum S) := by
  classical
  simp only [hmsosEmbeddedPeriodicList, hmsosDefectListRepresentative, Finset.image_image]
  apply Finset.image_congr
  intro D _
  exact hmsosEmbeddedPeriodicMark_expand φ σ D S

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

§6.3.1 [`sec:hmsos-reconstruction`]. `σ` is the actual quotient state and `D` its specified support; `S` is any finite transverse sheet. Whole sorting columns, not a fixed vertical cutoff, are pulled back. `hcover` is used only to recover the whole quotient support. The list equality compares the full actual footprint-selected list with its sheet pullback. It does not assert a normalized gas-kernel identity or a bijection between all planar and torus states.

Lean statements, verbatim:

```lean
theorem hmsosColumnChanges_finite (ω ν : ℤ → Bool) (hω : HasEnds ω) (hν : HasEnds ν) :
    {z | ω z ≠ ν z}.Finite
```

```lean
theorem hmsosEmbeddedChanges_finite {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) :
    {c | squareOfCube c ∈ S ∧ hmsosIsolatedSpinChange φ σ D c = true}.Finite
```

```lean
theorem hmsosEmbeddedPeriodicMark_spinChange {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square)
    (c : Cube) (hc : squareOfCube c ∈ S) :
    decide (c ∈ (hmsosEmbeddedPeriodicMark φ σ D S).2) =
      hmsosIsolatedSpinChange φ σ D c
```

```lean
theorem hmsosEmbeddedPeriodicMark_support_image {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square)
    (hcover : ∀ v ∈ D, ∃ x ∈ S,
      (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂) = v) :
    (hmsosEmbeddedPeriodicMark φ σ D S).1.image
      (fun x => (QuotientAddGroup.mk x : TransverseTorus n Θ₁ Θ₂)) = D
```

```lean
theorem hmsosEmbeddedPeriodicMark_expand {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (D : Finset (TransverseTorus n Θ₁ Θ₂)) (S : Finset Square) :
    hmsosExpandPlanarMark (hmsosEmbeddedPeriodicMark φ σ D S) =
      hmsosPullbackPeriodicDatum S ⟨D, hmsosIsolatedSpinChange φ σ D⟩
```

```lean
theorem hmsosEmbeddedPeriodicList_eq_pullback {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (σ : QuotientOneStepFiber (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (S : Finset Square) :
    (hmsosEmbeddedPeriodicList φ σ A S).image hmsosExpandPlanarMark =
      (hmsosDefectListRepresentative φ A σ).image (hmsosPullbackPeriodicDatum S)
```
-/
