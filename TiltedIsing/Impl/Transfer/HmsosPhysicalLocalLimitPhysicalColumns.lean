-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWindowSpins

/-! # The retained physical graph orders after planar decoding

See the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]. These pathwise helpers establish both retained
coordinate orders for the actual glued infinite family. Compatibility
prevents two distinct marks from meeting adjacent sorting columns.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

/-- Near the support of a mark, the glued state is precisely that
isolated mark, including at cubes it does not change. -/
theorem hmsosPlanarDecodedSpin_eq_mark_near
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present)
    (x : Square) (hx : x ∈ d.1) (c : Cube)
    (hnear : x = squareOfCube c ∨ SqStarAdj x (squareOfCube c)) :
    hmsosPlanarDecodedSpin φ σ c = hmsosPlanarMarkedSpin φ d c := by
  have hequiv : (∃ e ∈ σ.present, c ∈ e.2) ↔ c ∈ d.2 := by
    constructor
    · rintro ⟨e, he, hc⟩
      have heq : d = e := by
        by_contra hn
        exact σ.separated d hd e he hn
          ⟨x, hx, squareOfCube c,
            hmsosPlanarMark_changed_support φ σ e he c hc, hnear⟩
      simpa [heq] using hc
    · intro hc
      exact ⟨d, hd, hc⟩
  simp only [hmsosPlanarDecodedSpin, hmsosPlanarMarkedSpin, hequiv]

private theorem support_step_near (c : Cube) (i : Fin 3) (hi : i ≠ 2) :
    SqStarAdj (squareOfCube c) (squareOfCube (stepCube c i)) := by
  fin_cases i <;> simp_all [SqStarAdj, squareOfCube, stepCube, setCubeCoord,
    cubeCoord, Prod.mk.injEq]

/-- The reference's lower-closed convention implies every coordinate
order in the spin convention used by the decoder. -/
theorem hmsosPlanarReference_antitone (φ : PlanarFootprintReference) (i : Fin 3) :
    AntitoneIn i φ.spin := by
  intro c
  cases hn : φ.spin (stepCube c i) with
  | false => simp [hn]
  | true =>
    have hp := φ.monotone (stepCube c i) i hn
    have he : stepCube c i - TiltedIsing.unitVec i = c := by
      fin_cases i <;> ext <;>
        simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
    rw [he] at hp
    simp [hn, hp]

/-- Both physical graph orders are preserved by gluing a possibly
infinite separated family of complete admissible marks. -/
theorem hmsosPlanarDecodedSpin_localMonotonicity
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HMSOSLocalMonotonicity (hmsosPlanarDecodedSpin φ σ) := by
  have horder (i : Fin 3) (hi : i ≠ 2)
      (hm : ∀ d ∈ σ.present, AntitoneIn i (hmsosPlanarMarkedSpin φ d)) :
      AntitoneIn i (hmsosPlanarDecodedSpin φ σ) := by
    intro c
    by_cases hx : ∃ d ∈ σ.present, squareOfCube c ∈ d.1
    · obtain ⟨d, hd, hx⟩ := hx
      rw [hmsosPlanarDecodedSpin_eq_mark_near φ σ d hd _ hx c (Or.inl rfl),
        hmsosPlanarDecodedSpin_eq_mark_near φ σ d hd _ hx (stepCube c i)
          (Or.inr (support_step_near c i hi))]
      exact hm d hd c
    · by_cases hy : ∃ d ∈ σ.present, squareOfCube (stepCube c i) ∈ d.1
      · obtain ⟨d, hd, hy⟩ := hy
        have hrev : SqStarAdj (squareOfCube (stepCube c i)) (squareOfCube c) :=
          sqStarGraph.adj_symm (support_step_near c i hi)
        rw [hmsosPlanarDecodedSpin_eq_mark_near φ σ d hd _ hy c (Or.inr hrev),
          hmsosPlanarDecodedSpin_eq_mark_near φ σ d hd _ hy (stepCube c i) (Or.inl rfl)]
        exact hm d hd c
      · have hc := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ _ hx) c.2.2
        have hs := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ _ hy)
          (stepCube c i).2.2
        change hmsosPlanarDecodedSpin φ σ (stepCube c i) ≤ hmsosPlanarDecodedSpin φ σ c
        change hmsosPlanarDecodedSpin φ σ c = φ.spin c at hc
        change hmsosPlanarDecodedSpin φ σ (stepCube c i) = φ.spin (stepCube c i) at hs
        rw [hc, hs]
        exact hmsosPlanarReference_antitone φ i c
  exact ⟨horder 0 (by decide) (fun d hd => (σ.admissible d hd).2.2.2.2.1.1),
    horder 1 (by decide) (fun d hd => (σ.admissible d hd).2.2.2.2.1.2)⟩

/-- On any physical graph line there are uncovered sorting columns
arbitrarily far in either direction. A finite mark cannot occupy a tail,
and compatibility leaves an uncovered square just beyond its endpoint. -/
theorem hmsosPlanarDefects_uncovered_both_sides
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (y N : ℤ) :
    (∃ a : ℤ, a ≤ N ∧ ¬ ∃ d ∈ σ.present, (a, y) ∈ d.1) ∧
    (∃ b : ℤ, N ≤ b ∧ ¬ ∃ d ∈ σ.present, (b, y) ∈ d.1) := by
  by_cases hx : ∃ d ∈ σ.present, (N, y) ∈ d.1
  · obtain ⟨d, hd, hN⟩ := hx
    let S := d.1.filter fun p => p.2 = y
    let F := S.image Prod.fst
    have hNF : N ∈ F := Finset.mem_image.mpr ⟨(N, y), by simp [S, hN], rfl⟩
    have hF : F.Nonempty := ⟨N, hNF⟩
    have hmem (a : ℤ) (ha : a ∈ F) : (a, y) ∈ d.1 := by
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
      have hp' := Finset.mem_filter.mp hp
      have he : p = (a, y) := Prod.ext hpa hp'.2
      simpa [he] using hp'.1
    have hmin := hmem _ (Finset.min'_mem F hF)
    have hmax := hmem _ (Finset.max'_mem F hF)
    have hminle := Finset.min'_le F N hNF
    have hmaxge := Finset.le_max' F N hNF
    constructor
    · refine ⟨F.min' hF - 1, by omega, ?_⟩
      rintro ⟨e, he, hemin⟩
      by_cases hed : e = d
      · subst e
        have hm : F.min' hF - 1 ∈ F :=
          Finset.mem_image.mpr ⟨(F.min' hF - 1, y), by simp [S, hemin], rfl⟩
        have := Finset.min'_le F _ hm
        omega
      · apply σ.separated d hd e he (Ne.symm hed)
        refine ⟨_, hmin, _, hemin, Or.inr ?_⟩
        simp [SqStarAdj, Prod.mk.injEq]
        omega
    · refine ⟨F.max' hF + 1, by omega, ?_⟩
      rintro ⟨e, he, hemax⟩
      by_cases hed : e = d
      · subst e
        have hm : F.max' hF + 1 ∈ F :=
          Finset.mem_image.mpr ⟨(F.max' hF + 1, y), by simp [S, hemax], rfl⟩
        have := Finset.le_max' F _ hm
        omega
      · apply σ.separated d hd e he (Ne.symm hed)
        refine ⟨_, hmax, _, hemax, Or.inr ?_⟩
        simp [SqStarAdj, Prod.mk.injEq]
  · exact ⟨⟨N, le_rfl, hx⟩, ⟨N, le_rfl, hx⟩⟩

/-- On any physical graph line there are uncovered sorting columns
arbitrarily far in either direction. A finite mark cannot occupy a tail,
and compatibility leaves an uncovered square just beyond its endpoint. -/
theorem hmsosPlanarDefects_uncovered_both_sides_second
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (y N : ℤ) :
    (∃ a : ℤ, a ≤ N ∧ ¬ ∃ d ∈ σ.present, (y, a) ∈ d.1) ∧
    (∃ b : ℤ, N ≤ b ∧ ¬ ∃ d ∈ σ.present, (y, b) ∈ d.1) := by
  by_cases hx : ∃ d ∈ σ.present, (y, N) ∈ d.1
  · obtain ⟨d, hd, hN⟩ := hx
    let S := d.1.filter fun p => p.1 = y
    let F := S.image Prod.snd
    have hNF : N ∈ F := Finset.mem_image.mpr ⟨(y, N), by simp [S, hN], rfl⟩
    have hF : F.Nonempty := ⟨N, hNF⟩
    have hmem (a : ℤ) (ha : a ∈ F) : (y, a) ∈ d.1 := by
      obtain ⟨p, hp, hpa⟩ := Finset.mem_image.mp ha
      have hp' := Finset.mem_filter.mp hp
      have he : p = (y, a) := Prod.ext hp'.2 hpa
      simpa [he] using hp'.1
    have hmin := hmem _ (Finset.min'_mem F hF)
    have hmax := hmem _ (Finset.max'_mem F hF)
    have hminle := Finset.min'_le F N hNF
    have hmaxge := Finset.le_max' F N hNF
    constructor
    · refine ⟨F.min' hF - 1, by omega, ?_⟩
      rintro ⟨e, he, hemin⟩
      by_cases hed : e = d
      · subst e
        have hm : F.min' hF - 1 ∈ F :=
          Finset.mem_image.mpr ⟨(y, F.min' hF - 1), by simp [S, hemin], rfl⟩
        have := Finset.min'_le F _ hm
        omega
      · apply σ.separated d hd e he (Ne.symm hed)
        refine ⟨_, hmin, _, hemin, Or.inr ?_⟩
        simp [SqStarAdj, Prod.mk.injEq]
        omega
    · refine ⟨F.max' hF + 1, by omega, ?_⟩
      rintro ⟨e, he, hemax⟩
      by_cases hed : e = d
      · subst e
        have hm : F.max' hF + 1 ∈ F :=
          Finset.mem_image.mpr ⟨(y, F.max' hF + 1), by simp [S, hemax], rfl⟩
        have := Finset.le_max' F _ hm
        omega
      · apply σ.separated d hd e he (Ne.symm hed)
        refine ⟨_, hmax, _, hemax, Or.inr ?_⟩
        simp [SqStarAdj, Prod.mk.injEq]
  · exact ⟨⟨N, le_rfl, hx⟩, ⟨N, le_rfl, hx⟩⟩

/-- The physical graph fibers of the decoded state have their genuine
occupied and vacant ends. This follows pathwise from compatibility and
the retained order, before any displacement tail is used. -/
theorem hmsosPlanarDecodedSpin_retainedZeroFiberEnds
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 0 (hmsosPlanarDecodedSpin φ σ) := by
  intro c
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := φ.ends 0 c
  obtain ⟨⟨a, ha, hna⟩, _⟩ := hmsosPlanarDefects_uncovered_both_sides φ σ c.2.1 (L - 1)
  obtain ⟨_, ⟨b, hb, hnb⟩⟩ := hmsosPlanarDefects_uncovered_both_sides φ σ c.2.1 R
  let f : ℤ → Bool := fiber 0 (hmsosPlanarDecodedSpin φ σ) c
  have hf : Antitone f := antitone_int_of_succ_le (fun z =>
    (hmsosPlanarDecodedSpin_localMonotonicity φ σ).1 (z, c.2.1, c.2.2))
  have hfa : f a = true := by
    have h := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ (a, c.2.1) hna) c.2.2
    change f a = φ.spin (a, c.2.1, c.2.2) at h
    exact h.trans (hL a (by omega))
  have hfb : f b = false := by
    have h := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ (b, c.2.1) hnb) c.2.2
    change f b = φ.spin (b, c.2.1, c.2.2) at h
    exact h.trans (hR b hb)
  constructor
  · refine ⟨a, fun z hz => ?_⟩
    have h := hf (le_of_lt hz)
    change f z = true
    exact le_antisymm le_top (hfa ▸ h)
  · refine ⟨b, fun z hz => ?_⟩
    have h := hf hz
    change f z = false
    exact le_antisymm (hfb ▸ h) bot_le

/-- The physical graph fibers of the decoded state have their genuine
occupied and vacant ends. This follows pathwise from compatibility and
the retained order, before any displacement tail is used. -/
theorem hmsosPlanarDecodedSpin_physicalFiberEnds
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 1 (hmsosPlanarDecodedSpin φ σ) := by
  intro c
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := φ.ends 1 c
  obtain ⟨⟨a, ha, hna⟩, _⟩ := hmsosPlanarDefects_uncovered_both_sides_second φ σ c.1 (L - 1)
  obtain ⟨_, ⟨b, hb, hnb⟩⟩ := hmsosPlanarDefects_uncovered_both_sides_second φ σ c.1 R
  let f : ℤ → Bool := fiber 1 (hmsosPlanarDecodedSpin φ σ) c
  have hf : Antitone f := antitone_int_of_succ_le (fun z =>
    (hmsosPlanarDecodedSpin_localMonotonicity φ σ).2 (c.1, z, c.2.2))
  have hfa : f a = true := by
    have h := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ (c.1, a) hna) c.2.2
    change f a = φ.spin (c.1, a, c.2.2) at h
    exact h.trans (hL a (by omega))
  have hfb : f b = false := by
    have h := congrFun (hmsosPlanarDecodedSpin_column_of_not_mem φ σ (c.1, b) hnb) c.2.2
    change f b = φ.spin (c.1, b, c.2.2) at h
    exact h.trans (hR b hb)
  constructor
  · refine ⟨a, fun z hz => ?_⟩
    have h := hf (le_of_lt hz)
    change f z = true
    exact le_antisymm le_top (hfa ▸ h)
  · refine ⟨b, fun z hz => ?_⟩
    have h := hf hz
    change f z = false
    exact le_antisymm (hfb ▸ h) bot_le

/-- Physical height in sorting coordinates: the physical vertical axis
is sorting-coordinate axis one, and the physical base is `(x₃,x₁)` in
the remaining two coordinates (the proof of Theorem 6.17 [`thm:hmsos-physical-local-limit`]). -/
def hmsosPhysicalHeightOfSpin (H : Cube → Bool) (z : Square) : ℤ :=
  charge (fiber 1 H (z.2, 0, z.1))

/-- An ordered physical fiber with ends is exactly its height graph. -/
theorem hmsosPhysicalHeightOfSpin_graph
    (H : Cube → Bool) (he : HasFiberEnds 1 H) (hm : AntitoneIn 1 H)
    (z : Square) (k : ℤ) :
    H (z.2, k, z.1) = decide (k < hmsosPhysicalHeightOfSpin H z) := by
  let f := fiber 1 H (z.2, 0, z.1)
  have hanti : Antitone f := antitone_int_of_succ_le (fun k => hm (z.2, k, z.1))
  have hf := sorted_unique f (he _) f (he _) hanti rfl
  exact congrFun hf k

/-- The decoded state is an actual physical height graph on every
column, without imposing an additional graph assumption on the family. -/
theorem hmsosPlanarDecodedSpin_physicalGraph
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) (k : ℤ) :
    hmsosPlanarDecodedSpin φ σ (z.2, k, z.1) =
      decide (k < hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z) :=
  hmsosPhysicalHeightOfSpin_graph _ (hmsosPlanarDecodedSpin_physicalFiberEnds φ σ)
    (hmsosPlanarDecodedSpin_localMonotonicity φ σ).2 z k

/-- The retained second physical-coordinate order descends to the
decoded physical heights, so the reconstructed graph is HMSOS. -/
theorem hmsosPlanarDecodedHeight_antitone_x2
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (x y : ℤ) :
    hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) (x, y + 1) ≤
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) (x, y) := by
  apply charge_mono _ _
    (hmsosPlanarDecodedSpin_physicalFiberEnds φ σ (y + 1, 0, x))
    (hmsosPlanarDecodedSpin_physicalFiberEnds φ σ (y, 0, x))
  intro k
  exact (hmsosPlanarDecodedSpin_localMonotonicity φ σ).1 (y, k, x)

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

### `hmsosPlanarDecodedSpin_eq_mark_near`

```lean
theorem hmsosPlanarDecodedSpin_eq_mark_near
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (d : HmsosPlanarDefectMark) (hd : d ∈ σ.present)
    (x : Square) (hx : x ∈ d.1) (c : Cube)
    (hnear : x = squareOfCube c ∨ SqStarAdj x (squareOfCube c)) :
    hmsosPlanarDecodedSpin φ σ c = hmsosPlanarMarkedSpin φ d c
```

### `hmsosPlanarReference_antitone`

```lean
theorem hmsosPlanarReference_antitone (φ : PlanarFootprintReference) (i : Fin 3) :
    AntitoneIn i φ.spin
```

### `hmsosPlanarDecodedSpin_localMonotonicity`

```lean
theorem hmsosPlanarDecodedSpin_localMonotonicity
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HMSOSLocalMonotonicity (hmsosPlanarDecodedSpin φ σ)
```

### `hmsosPlanarDefects_uncovered_both_sides`

```lean
theorem hmsosPlanarDefects_uncovered_both_sides
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (y N : ℤ) :
    (∃ a : ℤ, a ≤ N ∧ ¬ ∃ d ∈ σ.present, (a, y) ∈ d.1) ∧
    (∃ b : ℤ, N ≤ b ∧ ¬ ∃ d ∈ σ.present, (b, y) ∈ d.1)
```

### `hmsosPlanarDefects_uncovered_both_sides_second`

```lean
theorem hmsosPlanarDefects_uncovered_both_sides_second
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (y N : ℤ) :
    (∃ a : ℤ, a ≤ N ∧ ¬ ∃ d ∈ σ.present, (y, a) ∈ d.1) ∧
    (∃ b : ℤ, N ≤ b ∧ ¬ ∃ d ∈ σ.present, (y, b) ∈ d.1)
```

### `hmsosPlanarDecodedSpin_retainedZeroFiberEnds`

```lean
theorem hmsosPlanarDecodedSpin_retainedZeroFiberEnds
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 0 (hmsosPlanarDecodedSpin φ σ)
```

### `hmsosPlanarDecodedSpin_physicalFiberEnds`

```lean
theorem hmsosPlanarDecodedSpin_physicalFiberEnds
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ) :
    HasFiberEnds 1 (hmsosPlanarDecodedSpin φ σ)
```

### `hmsosPhysicalHeightOfSpin_graph`

```lean
theorem hmsosPhysicalHeightOfSpin_graph
    (H : Cube → Bool) (he : HasFiberEnds 1 H) (hm : AntitoneIn 1 H)
    (z : Square) (k : ℤ) :
    H (z.2, k, z.1) = decide (k < hmsosPhysicalHeightOfSpin H z)
```

### `hmsosPlanarDecodedSpin_physicalGraph`

```lean
theorem hmsosPlanarDecodedSpin_physicalGraph
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (z : Square) (k : ℤ) :
    hmsosPlanarDecodedSpin φ σ (z.2, k, z.1) =
      decide (k < hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) z)
```

### `hmsosPlanarDecodedHeight_antitone_x2`

```lean
theorem hmsosPlanarDecodedHeight_antitone_x2
    (φ : PlanarFootprintReference) (σ : HmsosPlanarDefectConfiguration φ)
    (x y : ℤ) :
    hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) (x, y + 1) ≤
      hmsosPhysicalHeightOfSpin (hmsosPlanarDecodedSpin φ σ) (x, y)
```

-/
