-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SosDiagonalTranslationAction

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Interface TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris

/-- Diagonal translation leaves the projected incidence predicate for a singleton or straight
row unchanged whenever the occurrence slice has the same quotient tiles. The reference test is
transported by `sosMixedLiftTranslate_surfacePlaquetteImage` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]). -/
theorem sosMixedTranslateStackCoverPieceWitness_iff
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosMixedStackCoverPieceWitness T (surfacePlaquetteImage φ.1) ↔
      sosMixedStackCoverPieceWitness T
        (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1) := by
  have himage : surfacePlaquetteImage
      (sosMixedLiftTranslateConfiguration K φ.1) = surfacePlaquetteImage φ.1 :=
    sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
  apply sosMixedStackCoverPieceWitness_iff_of_data_eq T T rfl
  intro e he
  change (e ∈ surfacePlaquetteImage φ.1) ↔
    (e ∈ surfacePlaquetteImage (sosMixedLiftTranslateConfiguration K φ.1))
  rw [himage]

/-- The projected stack enlargement is invariant under a diagonal lift translation when its
quotient incidence tiles and retained pieces are unchanged. -/
theorem sosMixedTranslate_periodicStackEnlargement_eq
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece)
    (L R : ℝ) :
    periodicStackEnlargement n Θ₁ Θ₂
        (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1) T pieces L R =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) T pieces L R := by
  have himage : surfacePlaquetteImage
      (sosMixedLiftTranslateConfiguration K φ.1) = surfacePlaquetteImage φ.1 :=
    sosMixedLiftTranslate_surfacePlaquetteImage K φ.1
  change periodicStackEnlargement n Θ₁ Θ₂
      (surfacePlaquetteImage (sosMixedLiftTranslateConfiguration K φ.1)) T pieces L R = _
  rw [himage]

/-!
## Statements

`sosMixedTranslateStackCoverPieceWitness_iff`:

```lean
theorem sosMixedTranslateStackCoverPieceWitness_iff
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (T : Finset (PeriodicTile n Θ₁ Θ₂)) :
    sosMixedStackCoverPieceWitness T (surfacePlaquetteImage φ.1) ↔
      sosMixedStackCoverPieceWitness T
        (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1)
```

* `K` is the diagonal lift displacement.
* `φ` is the source periodic reference; its translated reference appears in the right predicate.
* `T` is the unchanged projected occurrence slice.
* The conclusion identifies the complete existential row predicate, including reference
  matching and injective quotient projection, using equality of the translated reference image.

`sosMixedTranslate_periodicStackEnlargement_eq`:

```lean
theorem sosMixedTranslate_periodicStackEnlargement_eq
    {n Θ₁ Θ₂ : ℕ+} (K : ℤ)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (T : Finset (PeriodicTile n Θ₁ Θ₂))
    {ι : Type*} [Fintype ι] (pieces : ι → StackCoverPiece)
    (L R : ℝ) :
    periodicStackEnlargement n Θ₁ Θ₂
        (surfacePlaquetteImage (sosMixedLiftTranslateReference K φ).1) T pieces L R =
      periodicStackEnlargement n Θ₁ Θ₂ (surfacePlaquetteImage φ.1) T pieces L R
```

* `K` and `φ` specify the diagonal reference relabelling.
* `T`, `pieces`, `L`, and `R` are the common quotient base, occurrence pieces, length, and radius.
* The conclusion states equality of the periodic enlarged tests once the occurrence data agree.

-/

end TiltedIsing.Impl.Sos

end
