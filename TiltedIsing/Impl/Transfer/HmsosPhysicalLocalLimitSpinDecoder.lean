-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPlanarObservation
public import TiltedIsing.Impl.Tetris.SortingIteration

/-! # Gluing the complete planar HMSOS marks

Pathwise decoding ingredients for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`].
The coordinates in this module are sorting coordinates: the sorting axis
is `2`. No finiteness assumption is imposed on the whole defect family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Glue every recorded spin change to its reference (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]).
Compatibility will imply that at most one mark changes any given cube. -/
def hmsosPlanarDecodedSpin (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (c : Cube) : Bool :=
  if ∃ d ∈ σ.present, c ∈ d.2 then !(φ.spin c) else φ.spin c

/-- A changed cube projects into its mark's complete support. -/
theorem hmsosPlanarMark_changed_support (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (c : Cube) (hc : c ∈ d.2) :
    squareOfCube c ∈ d.1 := by
  rw [← (σ.admissible d hd).2.2.1]
  exact Finset.mem_image.mpr ⟨c, hc, rfl⟩

/-- Distinct compatible marks cannot meet the same sorting column. -/
theorem hmsosPlanarMark_eq_of_support_overlap (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d e : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (he : e ∈ σ.present) (x : Square)
    (hxd : x ∈ d.1) (hxe : x ∈ e.1) : d = e := by
  by_contra hne
  exact σ.separated d hd e he hne ⟨x, hxd, x, hxe, Or.inl rfl⟩

/-- On an entire support column the glued configuration is exactly its
one isolated defect, including all unchanged heights. -/
theorem hmsosPlanarDecodedSpin_column_of_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (x : Square) (hx : x ∈ d.1) :
    column (hmsosPlanarDecodedSpin φ σ) x =
      column (hmsosPlanarMarkedSpin φ d) x := by
  funext k
  have hequiv : (∃ e ∈ σ.present, (x.1, x.2, k) ∈ e.2) ↔
      (x.1, x.2, k) ∈ d.2 := by
    constructor
    · rintro ⟨e, he, hc⟩
      have hxe := hmsosPlanarMark_changed_support φ σ e he _ hc
      have heq := hmsosPlanarMark_eq_of_support_overlap φ σ e d he hd x hxe hx
      simpa [heq] using hc
    · intro hc
      exact ⟨d, hd, hc⟩
  simp only [column, fiber, setCubeCoord, hmsosPlanarDecodedSpin,
    hmsosPlanarMarkedSpin, hequiv]
  rfl

/-- An uncovered sorting column is the unchanged reference column. -/
theorem hmsosPlanarDecodedSpin_column_of_not_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (x : Square)
    (hx : ¬ ∃ d ∈ σ.present, x ∈ d.1) :
    column (hmsosPlanarDecodedSpin φ σ) x = column φ.spin x := by
  funext k
  have hn : ¬ ∃ d ∈ σ.present, (x.1, x.2, k) ∈ d.2 := by
    rintro ⟨d, hd, hc⟩
    exact hx ⟨d, hd, hmsosPlanarMark_changed_support φ σ d hd _ hc⟩
  simp [column, fiber, setCubeCoord, hmsosPlanarDecodedSpin, hn]

/-- The entire sorting column has its proper ends before any charge is
computed. This uses one finite isolated defect, never an infinite sum. -/
theorem hmsosPlanarDecodedSpin_hasFiberEnds (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 2 (hmsosPlanarDecodedSpin φ σ) := by
  intro c
  change HasEnds (column (hmsosPlanarDecodedSpin φ σ) (c.1, c.2.1))
  by_cases hx : ∃ d ∈ σ.present, (c.1, c.2.1) ∈ d.1
  · obtain ⟨d, hd, hx⟩ := hx
    rw [hmsosPlanarDecodedSpin_column_of_mem φ σ d hd _ hx]
    exact (σ.admissible d hd).2.2.2.1.1 _
  · rw [hmsosPlanarDecodedSpin_column_of_not_mem φ σ _ hx]
    exact φ.ends 2 _

/-- Sorting the glued infinite compatible family gives its reference.
The proof compares complete columns, so there is no interchange of a
charge sum and a weak limit (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
theorem hmsosPlanarDecodedSpin_tetris (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    tetris 2 (hmsosPlanarDecodedSpin φ σ) = φ.spin := by
  have href : tetris 2 φ.spin = φ.spin := by
    apply tetris_eq_self_of_antitone 2 φ.spin (φ.ends 2)
    intro c
    cases hn : φ.spin (stepCube c 2) with
    | false => simp [hn]
    | true =>
      have hp := φ.monotone (stepCube c 2) 2 hn
      have hstep : stepCube c 2 - TiltedIsing.unitVec 2 = c := by
        ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
      rw [hstep] at hp
      simp [hn, hp]
  funext c
  by_cases hx : ∃ d ∈ σ.present, (c.1, c.2.1) ∈ d.1
  · obtain ⟨d, hd, hx⟩ := hx
    have hc := hmsosPlanarDecodedSpin_column_of_mem φ σ d hd _ hx
    have hf : fiber 2 (hmsosPlanarDecodedSpin φ σ) c =
        fiber 2 (hmsosPlanarMarkedSpin φ d) c := hc
    change sorted (fiber 2 (hmsosPlanarDecodedSpin φ σ) c) _ = _
    rw [hf]
    exact congrFun (σ.admissible d hd).2.2.2.2.2 c
  · have hc := hmsosPlanarDecodedSpin_column_of_not_mem φ σ _ hx
    have hf : fiber 2 (hmsosPlanarDecodedSpin φ σ) c = fiber 2 φ.spin c := hc
    change sorted (fiber 2 (hmsosPlanarDecodedSpin φ σ) c) _ = _
    rw [hf]
    exact congrFun href c

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helper statements

These are construction helpers for the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`],
not the law-level physical-local-limit node. In each statement `φ` is the
whole ended monotone sorting-coordinate reference and `σ` is its possibly
infinite admissible compatible family. `d`, `e`, and support membership
are local data, not additional global source dependencies. The overlap
conclusion is uniqueness of the mark on a column. The two column equalities
hold at every sorting height, including unchanged spins. The final two
conclusions give actual sorting ends and the exact sorting identity for
the glued state. No moment, stationarity, convergence, or decoding premise
is used to obtain these pathwise conclusions.

Lean statements, verbatim:

```lean
theorem hmsosPlanarMark_changed_support (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (c : Cube) (hc : c ∈ d.2) :
    squareOfCube c ∈ d.1
```

```lean
theorem hmsosPlanarMark_eq_of_support_overlap (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d e : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (he : e ∈ σ.present) (x : Square)
    (hxd : x ∈ d.1) (hxe : x ∈ e.1) : d = e
```

```lean
theorem hmsosPlanarDecodedSpin_column_of_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (d : HmsosPlanarDefectMark)
    (hd : d ∈ σ.present) (x : Square) (hx : x ∈ d.1) :
    column (hmsosPlanarDecodedSpin φ σ) x =
      column (hmsosPlanarMarkedSpin φ d) x
```

```lean
theorem hmsosPlanarDecodedSpin_column_of_not_mem (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (x : Square)
    (hx : ¬ ∃ d ∈ σ.present, x ∈ d.1) :
    column (hmsosPlanarDecodedSpin φ σ) x = column φ.spin x
```

```lean
theorem hmsosPlanarDecodedSpin_hasFiberEnds (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 2 (hmsosPlanarDecodedSpin φ σ)
```

```lean
theorem hmsosPlanarDecodedSpin_tetris (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) :
    tetris 2 (hmsosPlanarDecodedSpin φ σ) = φ.spin
```
-/
