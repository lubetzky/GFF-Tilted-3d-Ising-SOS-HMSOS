-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitCommonList
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitEmbeddedMarks

/-! # Countable periodic marks with retained period identifications

§6.3.1 [`sec:hmsos-reconstruction`]. Wrapping defects must not be represented by finite
planar changes. The periodic branch below stores a finite seed for the
whole periodic change function and quotients by equality of the decoded
list, including its periods and its one common lift ambiguity.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris TiltedIsing.Impl.Hmsos
open scoped Classical
noncomputable section

/-- Finite seed presentation of the complete periodic marked list.
The three periods are retained in the dependent sum. -/
abbrev HmsosPeriodicListCode :=
  Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+,
    Finset (Finset (TransverseTorus n Θ₁ Θ₂) × Finset Cube)

/-- Saturate a finite cube seed by exactly the physical period lattice,
in the sorting coordinates of the quotient fiber. -/
def hmsosPeriodicSeedSpinChange (n Θ₁ Θ₂ : ℕ+) (C : Finset Cube) (c : Cube) : Bool :=
  decide (∃ b ∈ C, ∃ p : (periodicFootprintQuotient n Θ₁ Θ₂).periods,
    quotientTranslateCube (periodicFootprintQuotient n Θ₁ Θ₂) p b = c)

/-- Decode a finite seed to the *whole* support and spin-change datum,
rather than to a finite window trace. -/
def hmsosDecodePeriodicMark (n Θ₁ Θ₂ : ℕ+)
    (d : Finset (TransverseTorus n Θ₁ Θ₂) × Finset Cube) :
    HmsosLocalDefectDatum n Θ₁ Θ₂ :=
  ⟨d.1, hmsosPeriodicSeedSpinChange n Θ₁ Θ₂ d.2⟩

/-- The complete decoded list, including its original periods.
Using the list quotient removes only one common diagonal lift. -/
def hmsosDecodePeriodicList (c : HmsosPeriodicListCode) :
    Σ n : ℕ+, Σ Θ₁ : ℕ+, Σ Θ₂ : ℕ+, HmsosLocalDefectList n Θ₁ Θ₂ :=
  ⟨c.1, c.2.1, c.2.2.1,
    Quotient.mk _ (c.2.2.2.image (hmsosDecodePeriodicMark c.1 c.2.1 c.2.2.1))⟩

/-- Seed presentations are identified exactly when their periods and
decoded complete marked lists agree. -/
def hmsosPeriodicCommonListSetoid : Setoid HmsosPeriodicListCode :=
  Setoid.ker hmsosDecodePeriodicList

/-- Countable periodic marked lists, retaining period identifications. -/
abbrev HmsosPeriodicCommonList := Quotient hmsosPeriodicCommonListSetoid

/-- The common carrier has distinct finite planar and periodic branches.
The second is necessary for noncontractible finite-volume defects.
It is not a cemetery symbol that discards their spin changes. -/
abbrev HmsosCommonMarkedList := HmsosPlanarCommonList ⊕ HmsosPeriodicCommonList

/-- The period-independent planar observation in the common carrier. -/
def hmsosCommonPlanarObservation (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) : HmsosCommonMarkedList :=
  .inl (hmsosPlanarMarkedObservation φ σ A)

theorem hmsosPeriodicCommonList_countable : Countable HmsosPeriodicCommonList := by
  letI (n Θ₁ Θ₂ : ℕ+) : Finite (TransverseTorus n Θ₁ Θ₂) :=
    transverseQuotientSites_finite (periodicFootprintQuotient n Θ₁ Θ₂)
  letI : Countable HmsosPeriodicListCode := by infer_instance
  infer_instance

theorem hmsosCommonMarkedList_countable : Countable HmsosCommonMarkedList := by
  letI : Countable HmsosPeriodicCommonList := hmsosPeriodicCommonList_countable
  infer_instance

/-- No finite-seed presentation data survive after decoding: equality
is exactly equality of the complete period-labelled data. -/
theorem hmsosPeriodicCommonList_eq_iff (c d : HmsosPeriodicListCode) :
    (Quotient.mk hmsosPeriodicCommonListSetoid c : HmsosPeriodicCommonList) =
      Quotient.mk _ d ↔ hmsosDecodePeriodicList c = hmsosDecodePeriodicList d :=
  Quotient.eq

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

§6.3.1 [`sec:hmsos-reconstruction`]. Codes retain the three periods, each complete quotient support, and a finite seed whose saturation is the entire periodic spin-change function. Equality of codes in the quotient is equality of decoded lists with periods retained. Countability concerns the entire code quotient and the sum with the planar carrier. Surjectivity of this encoding for actual full-fiber lists is not asserted here.

Lean statements, verbatim:

```lean
theorem hmsosPeriodicCommonList_countable : Countable HmsosPeriodicCommonList
```

```lean
theorem hmsosCommonMarkedList_countable : Countable HmsosCommonMarkedList
```

```lean
theorem hmsosPeriodicCommonList_eq_iff (c d : HmsosPeriodicListCode) :
    (Quotient.mk hmsosPeriodicCommonListSetoid c : HmsosPeriodicCommonList) =
      Quotient.mk _ d ↔ hmsosDecodePeriodicList c = hmsosDecodePeriodicList d
```
-/
