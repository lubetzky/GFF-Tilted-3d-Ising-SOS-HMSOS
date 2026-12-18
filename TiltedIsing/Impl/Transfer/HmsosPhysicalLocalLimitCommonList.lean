-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarObservation

/-! # Countable planar lists modulo one common diagonal lift

§6.3.1 [`sec:hmsos-reconstruction`]. The same integer translates every support and every
changed cube in the list. Taking separate quotients of individual marks
would lose their relative lift offsets; this construction retains them.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Common-lift translation of the full finite mark. -/
def hmsosPlanarMarkShift (k : ℤ) (d : HmsosPlanarDefectMark) : HmsosPlanarDefectMark :=
  (d.1.image (fun x => x - (k, k)), d.2.image (fun c => c - (k, k, k)))

theorem hmsosPlanarMarkShift_add (a b : ℤ) (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkShift b (hmsosPlanarMarkShift a d) = hmsosPlanarMarkShift (a + b) d := by
  apply Prod.ext
  · simp only [hmsosPlanarMarkShift, Finset.image_image]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ext <;> simp [Prod.sub_def] <;> ring
  · simp only [hmsosPlanarMarkShift, Finset.image_image]
    congr 1
    funext c
    simp only [Function.comp_apply]
    ext <;> simp [Prod.sub_def] <;> ring

@[simp] theorem hmsosPlanarMarkShift_zero (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkShift 0 d = d := by
  change (d.1.image (fun x => x - (0 : Square)),
    d.2.image (fun c => c - (0 : Cube))) = d
  simp

/-- Translate every mark by one common integer, without forgetting the
relative offsets between distinct defects. -/
def hmsosPlanarListShift (k : ℤ) (L : Finset HmsosPlanarDefectMark) :
    Finset HmsosPlanarDefectMark := L.image (hmsosPlanarMarkShift k)

theorem hmsosPlanarListShift_add (a b : ℤ) (L : Finset HmsosPlanarDefectMark) :
    hmsosPlanarListShift b (hmsosPlanarListShift a L) = hmsosPlanarListShift (a + b) L := by
  simp only [hmsosPlanarListShift, Finset.image_image]
  congr 1
  funext d
  exact hmsosPlanarMarkShift_add a b d

@[simp] theorem hmsosPlanarListShift_zero (L : Finset HmsosPlanarDefectMark) :
    hmsosPlanarListShift 0 L = L := by
  have hh : hmsosPlanarMarkShift 0 = id := funext hmsosPlanarMarkShift_zero
  simp [hmsosPlanarListShift, hh]

/-- The common-lift orbit relation on entire lists. -/
def hmsosPlanarCommonListSetoid : Setoid (Finset HmsosPlanarDefectMark) where
  r L M := ∃ k : ℤ, hmsosPlanarListShift k L = M
  iseqv := {
    refl := fun L => ⟨0, hmsosPlanarListShift_zero L⟩
    symm := by
      rintro L M ⟨k, rfl⟩
      exact ⟨-k, by rw [hmsosPlanarListShift_add]; simp⟩
    trans := by
      rintro L M N ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, (hmsosPlanarListShift_add a b L).symm⟩ }

/-- The common countable target of planar local marked observations,
modulo the source's one common lift translation. -/
abbrev HmsosPlanarCommonList := Quotient hmsosPlanarCommonListSetoid

/-- The actual planar observation map with its common-lift ambiguity
removed. It still retains full support and spin changes of every defect. -/
def hmsosPlanarMarkedObservation (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) : HmsosPlanarCommonList :=
  Quotient.mk _ (hmsosPlanarDefectList φ σ A)

/-- The list's class is unchanged by translating all marks together. -/
theorem hmsosPlanarCommonList_shift (k : ℤ) (L : Finset HmsosPlanarDefectMark) :
    (Quotient.mk hmsosPlanarCommonListSetoid (hmsosPlanarListShift k L) :
      HmsosPlanarCommonList) = Quotient.mk _ L := by
  apply Quotient.sound
  exact ⟨-k, by rw [hmsosPlanarListShift_add]; simp⟩

theorem hmsosPlanarCommonList_countable : Countable HmsosPlanarCommonList := inferInstance

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

§6.3.1 [`sec:hmsos-reconstruction`]. Every mark support and changed cube is translated by the same k in each whole list. The group law and zero law are unconditional finite-set identities. The quotient removes only this common lift; countability holds for the whole quotient carrier.

Lean statements, verbatim:

```lean
theorem hmsosPlanarMarkShift_add (a b : ℤ) (d : HmsosPlanarDefectMark) :
    hmsosPlanarMarkShift b (hmsosPlanarMarkShift a d) = hmsosPlanarMarkShift (a + b) d
```

```lean
theorem hmsosPlanarListShift_add (a b : ℤ) (L : Finset HmsosPlanarDefectMark) :
    hmsosPlanarListShift b (hmsosPlanarListShift a L) = hmsosPlanarListShift (a + b) L
```

```lean
theorem hmsosPlanarCommonList_shift (k : ℤ) (L : Finset HmsosPlanarDefectMark) :
    (Quotient.mk hmsosPlanarCommonListSetoid (hmsosPlanarListShift k L) :
      HmsosPlanarCommonList) = Quotient.mk _ L
```

```lean
theorem hmsosPlanarCommonList_countable : Countable HmsosPlanarCommonList
```
-/
