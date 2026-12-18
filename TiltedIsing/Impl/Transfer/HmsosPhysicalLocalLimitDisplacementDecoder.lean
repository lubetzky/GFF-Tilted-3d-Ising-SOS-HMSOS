-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitPhysicalColumns
import TiltedIsing.Impl.Interface.HistoryFootprintWellDefined

/-! # Localization at the physical reference face

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. Physical vertical lines are axis-one lines in the
sorting coordinates. The retained physical graph order forces any
changed cube to connect to one of the two cubes adjoining the reference
transition. Thus one finite mark carries every change on that line.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- The graph cutoff of the actual reference, in physical coordinates. -/
def hmsosReferencePhysicalHeight (φ : PlanarFootprintReference) : Square → ℤ :=
  hmsosPhysicalHeightOfSpin φ.spin

theorem hmsosReferencePhysicalHeight_graph (φ : PlanarFootprintReference)
    (z : Square) (k : ℤ) :
    φ.spin (z.2, k, z.1) = decide (k < hmsosReferencePhysicalHeight φ z) :=
  hmsosPhysicalHeightOfSpin_graph _ (φ.ends 1) (hmsosPlanarReference_antitone φ 1) z k

/-- A mark changing a physical column also changes one of the two cubes
adjoining its reference transition. This is an interval argument in the
physical graph direction, independent of the sorting charge. -/
theorem hmsosPlanarMark_meets_physical_transition
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    (z.2, hmsosReferencePhysicalHeight φ z, z.1) ∈ d.2 ∨
      (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) ∈ d.2 := by
  let a := hmsosReferencePhysicalHeight φ z
  have hanti : Antitone (fun k : ℤ => hmsosPlanarMarkedSpin φ d (z.2, k, z.1)) :=
    antitone_int_of_succ_le (fun k => hd.2.2.2.2.1.2 (z.2, k, z.1))
  cases hv : φ.spin (z.2, k, z.1) with
  | false =>
    have hak : a ≤ k := by
      have h := hmsosReferencePhysicalHeight_graph φ z k
      rw [hv] at h
      have : ¬ k < a := by simpa only [a, Bool.false_eq_true, decide_eq_false_iff_not] using h.symm
      omega
    have hval : hmsosPlanarMarkedSpin φ d (z.2, k, z.1) = true := by
      simp [hmsosPlanarMarkedSpin, hk, hv]
    have hle := hanti hak
    left
    by_contra hn
    have hn' : (z.2, a, z.1) ∉ d.2 := hn
    have href : φ.spin (z.2, a, z.1) = false := by
      rw [hmsosReferencePhysicalHeight_graph]
      change decide (a < a) = false
      simp
    have hfalse : hmsosPlanarMarkedSpin φ d (z.2, a, z.1) = false := by
      rw [hmsosPlanarMarkedSpin, if_neg hn', href]
    change hmsosPlanarMarkedSpin φ d (z.2, k, z.1) ≤
      hmsosPlanarMarkedSpin φ d (z.2, a, z.1) at hle
    rw [hval, hfalse] at hle
    exact Bool.false_ne_true (hle rfl)
  | true =>
    have hka : k < a := by
      have h := hmsosReferencePhysicalHeight_graph φ z k
      rw [hv] at h
      exact of_decide_eq_true h.symm
    have hval : hmsosPlanarMarkedSpin φ d (z.2, k, z.1) = false := by
      simp [hmsosPlanarMarkedSpin, hk, hv]
    have hle := hanti (show k ≤ a - 1 by omega)
    right
    by_contra hn
    have hn' : (z.2, a - 1, z.1) ∉ d.2 := hn
    have href : φ.spin (z.2, a - 1, z.1) = true := by
      rw [hmsosReferencePhysicalHeight_graph]
      exact decide_eq_true (by dsimp [a]; omega)
    have htrue : hmsosPlanarMarkedSpin φ d (z.2, a - 1, z.1) = true := by
      rw [hmsosPlanarMarkedSpin, if_neg hn', href]
    change hmsosPlanarMarkedSpin φ d (z.2, a - 1, z.1) ≤
      hmsosPlanarMarkedSpin φ d (z.2, k, z.1) at hle
    rw [hval, htrue] at hle
    exact Bool.false_ne_true (hle rfl)

/-- At most one mark changes an entire physical column. Two marks would
meet the same transition cube, or its two adjacent sorting columns. -/
theorem hmsosPlanarMark_eq_of_physical_column_overlap
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d e : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (he : e ∈ σ.present)
    (z : Square) (k l : ℤ) (hk : (z.2, k, z.1) ∈ d.2)
    (hl : (z.2, l, z.1) ∈ e.2) : d = e := by
  by_contra hne
  apply σ.separated d hd e he hne
  have hd' := hmsosPlanarMark_meets_physical_transition φ d (σ.admissible d hd) z k hk
  have he' := hmsosPlanarMark_meets_physical_transition φ e (σ.admissible e he) z l hl
  rcases hd' with hd' | hd' <;> rcases he' with he' | he'
  all_goals
    refine ⟨_, hmsosPlanarMark_changed_support φ σ d hd _ hd',
      _, hmsosPlanarMark_changed_support φ σ e he _ he', ?_⟩
  · exact Or.inl rfl
  · right
    simp [SqStarAdj, squareOfCube, Prod.mk.injEq]
    omega
  · right
    simp [SqStarAdj, squareOfCube, Prod.mk.injEq]
  · exact Or.inl rfl

/-- One finite mark gives the whole decoded physical column, including
every unchanged cube. There is no infinite sum along a physical fiber. -/
theorem hmsosPlanarDecodedSpin_physical_column_of_change
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    ∀ l : ℤ, hmsosPlanarDecodedSpin φ σ (z.2, l, z.1) =
      hmsosPlanarMarkedSpin φ d (z.2, l, z.1) := by
  intro l
  have hequiv : (∃ e ∈ σ.present, (z.2, l, z.1) ∈ e.2) ↔ (z.2, l, z.1) ∈ d.2 := by
    constructor
    · rintro ⟨e, he, hl⟩
      have heq := hmsosPlanarMark_eq_of_physical_column_overlap φ σ e d he hd z l k hl hk
      simpa [heq] using hl
    · exact fun hl => ⟨d, hd, hl⟩
  simp only [hmsosPlanarDecodedSpin, hmsosPlanarMarkedSpin, hequiv]

/-- The horizontal reference face over physical base square `z`, in
sorting coordinates. Its normal is axis one after relabeling. -/
def hmsosPhysicalReferenceFaceCube (φ : PlanarFootprintReference) (z : Square) : Cube :=
  (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1)

/-- The projected horizontal reference tile used in physical decoding. -/
def hmsosPhysicalReferenceTile (φ : PlanarFootprintReference) (z : Square) :
    HexVertex × HexVertex :=
  plaquetteEdge (hmsosPhysicalReferenceFaceCube φ z) 1

theorem hmsosPhysicalReferenceFace_isSurface (φ : PlanarFootprintReference) (z : Square) :
    IsSurfacePlaquette φ.spin (hmsosPhysicalReferenceFaceCube φ z) 1 := by
  unfold IsSurfacePlaquette hmsosPhysicalReferenceFaceCube
  rw [show TiltedIsing.unitVec (1 : Fin 3) = (0, 1, 0) from rfl]
  simp only [Prod.mk_add_mk, add_zero, sub_add_cancel]
  rw [hmsosReferencePhysicalHeight_graph, hmsosReferencePhysicalHeight_graph]
  simp

/-- Every mark changing the physical column has the reference horizontal
face in its complete footprint. Thus remote defects do not contribute. -/
theorem hmsosPlanarMark_physicalReferenceTile_mem
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    hmsosPhysicalReferenceTile φ z ∈ footprintStackPattern φ.spin d.1 := by
  rw [← Finset.mem_coe,
    footprintStackPattern_coe φ.spin (footprintStack_graph φ.spin φ.monotone (φ.ends 2))]
  let q : SurfacePlaquette φ.spin :=
    ⟨(hmsosPhysicalReferenceFaceCube φ z, 1), hmsosPhysicalReferenceFace_isSurface φ z⟩
  refine ⟨q, ?_, rfl⟩
  have hb := hmsosPlanarMark_meets_physical_transition φ d (σ.admissible d hd) z k hk
  change (z.2, hmsosReferencePhysicalHeight φ z - 1) ∈ nbhd2 (d.1 : Set Square) ∧
    (z.2, hmsosReferencePhysicalHeight φ z - 1 + 1) ∈ nbhd2 (d.1 : Set Square)
  rcases hb with hb | hb
  all_goals
    have hs := hmsosPlanarMark_changed_support φ σ d hd _ hb
    constructor
    all_goals
      apply TiltedIsing.Impl.Interface.mem_nbhd2_of_sqStarDist_le hs
      simp [squareOfCube, sqStarDist_eq_supDist]

/-- The actual finite local list at the physical reference face contains
every mark changing any height on the queried physical column. -/
theorem hmsosPhysicalColumn_mark_mem
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    d ∈ hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1} := by
  exact (mem_hmsosPlanarDefectList φ σ _ d).mpr
    ⟨hd, _, Finset.mem_singleton_self _, _,
      hmsosPlanarMark_physicalReferenceTile_mem φ σ d hd z k hk, Or.inl rfl⟩

/-- The finite list at one physical reference face determines every spin
on the entire physical column, with no height truncation. -/
theorem hmsosPlanarDecodedSpin_physical_column_finite_list
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    ∀ k : ℤ, hmsosPlanarDecodedSpin φ σ (z.2, k, z.1) =
      hmsosFiniteListSpin φ.spin
        (hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1}) (z.2, k, z.1) := by
  intro k
  have hequiv : (∃ d ∈ σ.present, (z.2, k, z.1) ∈ d.2) ↔
      ∃ d ∈ hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1},
        (z.2, k, z.1) ∈ d.2 := by
    constructor
    · rintro ⟨d, hd, hk⟩
      exact ⟨d, hmsosPhysicalColumn_mark_mem φ σ d hd z k hk, hk⟩
    · rintro ⟨d, hd, hk⟩
      exact ⟨d, ((mem_hmsosPlanarDefectList φ σ _ d).mp hd).1, hk⟩
  simp only [hmsosPlanarDecodedSpin, hmsosFiniteListSpin, hequiv]

/-- The physical column magnetization change read from a complete finite
list in the anchored reference lift. This total definition uses the
actual spins of that list; it does not discard changes outside a cutoff. -/
def hmsosPhysicalListDisplacement (φ : PlanarFootprintReference)
    (F : Finset HmsosPlanarDefectMark) (z : Square) : ℤ :=
  hmsosPhysicalHeightOfSpin (hmsosFiniteListSpin φ.spin F) z -
    hmsosReferencePhysicalHeight φ z

/-- The decoded physical height displacement is exactly the one read
from the finite list at its reference face. This identification is
pathwise; it precedes identification of the physical-root limiting law. -/
theorem hmsosPlanarDecodedSpin_physical_displacement
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z -
        hmsosReferencePhysicalHeight φ z =
      hmsosPhysicalListDisplacement φ
        (hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1}) z := by
  unfold hmsosPhysicalListDisplacement hmsosPhysicalHeightOfSpin
  congr 2
  funext k
  exact hmsosPlanarDecodedSpin_physical_column_finite_list φ σ z k

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statements for this provider

These are construction or explicitly named conditional helpers, not a
registration of the parent physical-local-limit or physical-GFF theorem.
The docstring immediately above each declaration gives its tex location.

* Reference/family hypotheses: `φ` is the actual ended monotone reference;
  `σ`, `τ`, and admissible marks have their complete source meanings.
* Windows and coordinates: all displayed `A`, `z`, `c`, `k`, and other
  local data are universally quantified exactly in the Lean statement.
* Quotient hypotheses: equality is of a whole common-list class; no mark
  is quotiented or anchored independently of the rest of its list.
* Law hypotheses: each named `...Statement` or variance input is retained
  verbatim. Thresholds and witnesses occur in the displayed order.
* Convergence and physical-law conditions: where present, `hQ`, `hL`,
  Palm, gradient and displacement conditions are explicit. They are not
  silently discharged by a deterministic decoder identity.
* Conclusions: the final type of each displayed declaration is its exact
  proved conclusion. `..._of_...` declarations remain conditional helpers.

### `hmsosReferencePhysicalHeight_graph`

```lean
theorem hmsosReferencePhysicalHeight_graph (φ : PlanarFootprintReference)
    (z : Square) (k : ℤ) :
    φ.spin (z.2, k, z.1) = decide (k < hmsosReferencePhysicalHeight φ z)
```

### `hmsosPlanarMark_meets_physical_transition`

```lean
theorem hmsosPlanarMark_meets_physical_transition
    (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark)
    (hd : HmsosPlanarMarkAdmissible φ d) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    (z.2, hmsosReferencePhysicalHeight φ z, z.1) ∈ d.2 ∨
      (z.2, hmsosReferencePhysicalHeight φ z - 1, z.1) ∈ d.2
```

### `hmsosPlanarMark_eq_of_physical_column_overlap`

```lean
theorem hmsosPlanarMark_eq_of_physical_column_overlap
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d e : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (he : e ∈ σ.present)
    (z : Square) (k l : ℤ) (hk : (z.2, k, z.1) ∈ d.2)
    (hl : (z.2, l, z.1) ∈ e.2) : d = e
```

### `hmsosPlanarDecodedSpin_physical_column_of_change`

```lean
theorem hmsosPlanarDecodedSpin_physical_column_of_change
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    ∀ l : ℤ, hmsosPlanarDecodedSpin φ σ (z.2, l, z.1) =
      hmsosPlanarMarkedSpin φ d (z.2, l, z.1)
```

### `hmsosPhysicalReferenceFace_isSurface`

```lean
theorem hmsosPhysicalReferenceFace_isSurface (φ : PlanarFootprintReference) (z : Square) :
    IsSurfacePlaquette φ.spin (hmsosPhysicalReferenceFaceCube φ z) 1
```

### `hmsosPlanarMark_physicalReferenceTile_mem`

```lean
theorem hmsosPlanarMark_physicalReferenceTile_mem
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    hmsosPhysicalReferenceTile φ z ∈ footprintStackPattern φ.spin d.1
```

### `hmsosPhysicalColumn_mark_mem`

```lean
theorem hmsosPhysicalColumn_mark_mem
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present) (z : Square) (k : ℤ)
    (hk : (z.2, k, z.1) ∈ d.2) :
    d ∈ hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1}
```

### `hmsosPlanarDecodedSpin_physical_column_finite_list`

```lean
theorem hmsosPlanarDecodedSpin_physical_column_finite_list
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    ∀ k : ℤ, hmsosPlanarDecodedSpin φ σ (z.2, k, z.1) =
      hmsosFiniteListSpin φ.spin
        (hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1}) (z.2, k, z.1)
```

### `hmsosPlanarDecodedSpin_physical_displacement`

```lean
theorem hmsosPlanarDecodedSpin_physical_displacement
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) :
    hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z -
        hmsosReferencePhysicalHeight φ z =
      hmsosPhysicalListDisplacement φ
        (hmsosPlanarDefectList φ σ {(hmsosPhysicalReferenceTile φ z).1}) z
```

-/
