-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryMixedPlanarFootprints
public import TiltedIsing.Impl.Tetris.CompatibleFamily

/-! # Period-independent planar marked observations

§6.3.1 [`sec:hmsos-reconstruction`]. A mark retains its full finite changed-cube set,
not just its trace on the observation window. Its reference footprint is
computed from its complete transverse support. Infinite configurations
are allowed; finiteness of every local list is proved from the geometric
twenty-five-fold overlap estimate, not assumed in the carrier.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- A common-lift planar defect mark: complete transverse support and
complete finite spin-change set. Paired with the reference, the latter
also determines the sign of every spin change. Neither carrier depends
on a torus period (§6.3.1 [`sec:hmsos-reconstruction`]). -/
abbrev HmsosPlanarDefectMark := Finset Square × Finset Cube

/-- The full isolated spin field encoded by a mark relative to its
reference. On the complement of the change set it is the reference. -/
def hmsosPlanarMarkedSpin (φ : PlanarFootprintReference) (d : HmsosPlanarDefectMark) :
    Cube → Bool :=
  fun c => if c ∈ d.2 then !(φ.spin c) else φ.spin c

/-- Actual finite planar isolated defects, in the sorting-coordinate
convention of the complete one-step fiber, §6.3.1 [`sec:hmsos-reconstruction`]. -/
def HmsosPlanarMarkAdmissible (φ : PlanarFootprintReference)
    (d : HmsosPlanarDefectMark) : Prop :=
  d.1.Nonempty ∧ SqStarConnected (d.1 : Set Square) ∧
    d.2.image squareOfCube = d.1 ∧
    AdmissibleOneStep (hmsosPlanarMarkedSpin φ d) ∧
    HMSOSLocalMonotonicity (hmsosPlanarMarkedSpin φ d) ∧
    tetris 2 (hmsosPlanarMarkedSpin φ d) = φ.spin

/-- A planar complete defect configuration over the reference. The set
may be infinite; every defect is an actual finite admissible isolated
modification, and different supports are non-star-adjacent. There is no
window, realization, or periodicity datum in this carrier. -/
structure HmsosPlanarDefectConfiguration (φ : PlanarFootprintReference) where
  present : Set HmsosPlanarDefectMark
  admissible : ∀ d ∈ present, HmsosPlanarMarkAdmissible φ d
  separated : ∀ d ∈ present, ∀ e ∈ present, d ≠ e →
    ¬ footprintIncompatible d.1 e.1

/-- A fixed tile meets at most twenty-five marks. This proves local
finiteness even for the infinite planar carrier. -/
theorem hmsosPlanarDefectsAtTile_finite (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (q : HexVertex × HexVertex) :
    {d | d ∈ σ.present ∧ q ∈ footprintStackPattern φ.spin d.1}.Finite := by
  classical
  by_contra hn
  obtain ⟨F, hF, hcard⟩ := Set.Infinite.exists_subset_card_eq hn 26
  let D : F → Finset Square := fun d => d.val.1
  have hsep : ∀ i j : F, i ≠ j → ¬ footprintIncompatible (D i) (D j) := by
    intro i j hij
    exact σ.separated i.val (hF i.property).1 j.val (hF j.property).1
      (fun he => hij (Subtype.ext he))
  have hb := planarFootprintPattern_overlap φ D hsep q
  have hall : (Finset.univ.filter fun d : F => q ∈ footprintStackPattern φ.spin (D d)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro d _
    exact (hF d.property).2
  rw [hall] at hb
  have hc : F.card ≤ 25 := by simpa using hb
  omega

/-- The unique matching tile incident to a reference triangle. -/
def hmsosPlanarTileAt (φ : PlanarFootprintReference) (v : HexVertex) :
    HexVertex × HexVertex :=
  (φ.isPerfectMatching.2 v).choose

theorem hmsosPlanarTileAt_spec (φ : PlanarFootprintReference) (v : HexVertex) :
    hmsosPlanarTileAt φ v ∈ φ.tiling ∧
      (v = (hmsosPlanarTileAt φ v).1 ∨ v = (hmsosPlanarTileAt φ v).2) :=
  (φ.isPerfectMatching.2 v).choose_spec.1

/-- For a matching footprint, meeting a triangle is equivalent to
containing its unique incident reference tile. -/
theorem hmsosPlanarFootprint_meets_triangle (φ : PlanarFootprintReference)
    (D : Finset Square) (v : HexVertex) :
    (∃ q ∈ footprintStackPattern φ.spin D, v = q.1 ∨ v = q.2) ↔
      hmsosPlanarTileAt φ v ∈ footprintStackPattern φ.spin D := by
  constructor
  · rintro ⟨q, hq, hv⟩
    have htiling : q ∈ φ.tiling :=
      footprintStackPattern_in_tiling φ.spin φ.monotone φ.ends D hq
    have he := (φ.isPerfectMatching.2 v).choose_spec.2 q ⟨htiling, hv⟩
    simpa [hmsosPlanarTileAt, he] using hq
  · intro hq
    exact ⟨_, hq, (hmsosPlanarTileAt_spec φ v).2⟩

/-- The marks observed near a finite triangle window, before converting
the finite set to a `Finset`. Complete defects, rather than cropped spin
traces, are retained (§6.3.1 [`sec:hmsos-reconstruction`]). -/
def hmsosPlanarDefectsNear (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    Set HmsosPlanarDefectMark :=
  {d | d ∈ σ.present ∧ ∃ v ∈ A,
    hmsosPlanarTileAt φ v ∈ footprintStackPattern φ.spin d.1}

theorem hmsosPlanarDefectsNear_finite (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    (hmsosPlanarDefectsNear φ σ A).Finite := by
  have hfin : (⋃ v ∈ A,
      {d | d ∈ σ.present ∧
        hmsosPlanarTileAt φ v ∈ footprintStackPattern φ.spin d.1}).Finite :=
    A.finite_toSet.biUnion (fun v _ => hmsosPlanarDefectsAtTile_finite φ σ _)
  apply hfin.subset
  rintro d ⟨hd, v, hv, hq⟩
  exact Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨hv, hd, hq⟩⟩

/-- The period-independent observation map `D_A` on planar configurations
in one common lift, §6.3.1 [`sec:hmsos-reconstruction`]. Its target is countable. -/
def hmsosPlanarDefectList (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    Finset HmsosPlanarDefectMark :=
  (hmsosPlanarDefectsNear_finite φ σ A).toFinset

theorem mem_hmsosPlanarDefectList (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex)
    (d : HmsosPlanarDefectMark) :
    d ∈ hmsosPlanarDefectList φ σ A ↔
      d ∈ σ.present ∧ ∃ v ∈ A, ∃ q ∈ footprintStackPattern φ.spin d.1,
        v = q.1 ∨ v = q.2 := by
  simp only [hmsosPlanarDefectList, Set.Finite.mem_toFinset,
    hmsosPlanarDefectsNear, Set.mem_setOf_eq, hmsosPlanarFootprint_meets_triangle]

/-- The common mark and list carriers are countable on their whole
carrier, rather than only in the range at a fixed periodic reference. -/
theorem hmsosPlanarDefectList_countable : Countable (Finset HmsosPlanarDefectMark) :=
  inferInstance

/-- The geometric overlap estimate also bounds the size of any finite
subfamily at a fixed tile; this version is useful before taking unions
over the observation triangles. -/
theorem hmsosPlanarDefectsAtTile_card_le (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (q : HexVertex × HexVertex)
    (F : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, d ∈ σ.present ∧ q ∈ footprintStackPattern φ.spin d.1) :
    F.card ≤ 25 := by
  classical
  let D : F → Finset Square := fun d => d.val.1
  have hb := planarFootprintPattern_overlap φ D (fun i j hij =>
    σ.separated i.val (hF _ i.property).1 j.val (hF _ j.property).1
      (fun he => hij (Subtype.ext he))) q
  have hall : (Finset.univ.filter fun d : F => q ∈ footprintStackPattern φ.spin (D d)) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro d _
    exact (hF _ d.property).2
  simpa only [hall, Finset.card_univ, Fintype.card_coe] using hb

/-- The exact source `25 |A|` bound for the common planar list, including
the empty observation window (§6.3.1 [`sec:hmsos-reconstruction`]). -/
theorem hmsosPlanarDefectList_card_le (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    (hmsosPlanarDefectList φ σ A).card ≤ 25 * A.card := by
  classical
  let F := hmsosPlanarDefectList φ σ A
  let E (v : HexVertex) := F.filter fun d =>
    hmsosPlanarTileAt φ v ∈ footprintStackPattern φ.spin d.1
  have hb (v : HexVertex) : (E v).card ≤ 25 := by
    apply hmsosPlanarDefectsAtTile_card_le φ σ _
    intro d hd
    obtain ⟨hdF, hq⟩ := Finset.mem_filter.mp hd
    have hdσ := ((mem_hmsosPlanarDefectList φ σ A d).mp hdF).1
    exact ⟨hdσ, hq⟩
  have heq : F = A.biUnion E := by
    ext d
    simp only [Finset.mem_biUnion, E, Finset.mem_filter]
    constructor
    · intro hd
      have hn : d ∈ hmsosPlanarDefectsNear φ σ A := by
        simpa only [F, hmsosPlanarDefectList, Set.Finite.mem_toFinset] using hd
      obtain ⟨_, v, hv, hq⟩ := hn
      exact ⟨v, hv, hd, hq⟩
    · rintro ⟨v, _, hd, _⟩
      exact hd
  change F.card ≤ _
  rw [heq]
  exact (Finset.card_biUnion_le).trans (by
    calc
      ∑ v ∈ A, (E v).card ≤ ∑ _v ∈ A, 25 := Finset.sum_le_sum (fun v _ => hb v)
      _ = 25 * A.card := by simp [Nat.mul_comm])

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction helpers

§6.3.1 [`sec:hmsos-reconstruction`]. `φ` is any ended monotone planar reference. `σ` is a possibly infinite compatible family of actual finite admissible HMSOS defects, including the two retained transverse orders. `A` is any finite triangle window, including empty. Finiteness and the exact 25|A| cardinality are conclusions derived from footprint overlap; neither is a configuration field or an extra premise.

Lean statements, verbatim:

```lean
theorem hmsosPlanarDefectsAtTile_finite (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (q : HexVertex × HexVertex) :
    {d | d ∈ σ.present ∧ q ∈ footprintStackPattern φ.spin d.1}.Finite
```

```lean
theorem hmsosPlanarTileAt_spec (φ : PlanarFootprintReference) (v : HexVertex) :
    hmsosPlanarTileAt φ v ∈ φ.tiling ∧
      (v = (hmsosPlanarTileAt φ v).1 ∨ v = (hmsosPlanarTileAt φ v).2)
```

```lean
theorem hmsosPlanarFootprint_meets_triangle (φ : PlanarFootprintReference)
    (D : Finset Square) (v : HexVertex) :
    (∃ q ∈ footprintStackPattern φ.spin D, v = q.1 ∨ v = q.2) ↔
      hmsosPlanarTileAt φ v ∈ footprintStackPattern φ.spin D
```

```lean
theorem hmsosPlanarDefectsNear_finite (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    (hmsosPlanarDefectsNear φ σ A).Finite
```

```lean
theorem mem_hmsosPlanarDefectList (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex)
    (d : HmsosPlanarDefectMark) :
    d ∈ hmsosPlanarDefectList φ σ A ↔
      d ∈ σ.present ∧ ∃ v ∈ A, ∃ q ∈ footprintStackPattern φ.spin d.1,
        v = q.1 ∨ v = q.2
```

```lean
theorem hmsosPlanarDefectList_countable : Countable (Finset HmsosPlanarDefectMark)
```

```lean
theorem hmsosPlanarDefectsAtTile_card_le (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (q : HexVertex × HexVertex)
    (F : Finset HmsosPlanarDefectMark)
    (hF : ∀ d ∈ F, d ∈ σ.present ∧ q ∈ footprintStackPattern φ.spin d.1) :
    F.card ≤ 25
```

```lean
theorem hmsosPlanarDefectList_card_le (φ : PlanarFootprintReference)
    (σ : HmsosPlanarDefectConfiguration φ) (A : Finset HexVertex) :
    (hmsosPlanarDefectList φ σ A).card ≤ 25 * A.card
```
-/
