-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierInverse
public import TiltedIsing.Impl.Sos.SmallLocalityPlanarCoefficient

/-! # Physical carrier tests under forgetting localization

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The finite-window presentation preserves actual
oriented faces and the stage labels, not merely the number of candidates.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (W : Finset Cube)
    (hφ : IsMonotoneSurface φ.1)

/-- An unordered family and its image after forgetting proof fields have
the same actual members, with their full spin fields retained. -/
def planarHistory_forgetFamilyEquiv (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosLocalPlanarDefect i φ (W : Set Cube) τ)) :
    ↥F ≃ ↥(planarHistory_forgetFamily φ W i τ F) :=
  Equiv.ofBijective
    (fun d => ⟨planarHistory_forgetDefect φ W i τ d.1, Finset.mem_image.mpr ⟨d.1, d.2, rfl⟩⟩)
    ⟨fun a b he => Subtype.ext (planarHistory_forgetDefect_injective φ W i τ
      (congrArg Subtype.val he)), by
      rintro ⟨d, hd⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨⟨a, ha⟩, rfl⟩⟩

/-- Both stages are retained in the candidate equivalence. -/
def planarHistory_forgetDefectEquiv (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    h.Defect ≃ (planarHistory_forget φ W hφ h).Defect :=
  Equiv.sumCongr
    (planarHistory_forgetFamilyEquiv φ W 0 (sosSmallLocality_baseState φ _) h.outerDefects)
    (planarHistory_forgetFamilyEquiv φ W 1 h.intermediate h.innerDefects)

/-- All creating owners survive the change of representation. -/
theorem planarHistory_forget_faceCarrier (h : SosLocalPlanarHistory φ (W : Set Cube))
    (q : OrientedReferenceFace) :
    (planarHistory_forget φ W hφ h).faceCarrier q = h.faceCarrier q := by
  ext r
  change (_ ∨ _) ↔ (_ ∨ _)
  constructor
  · rintro (hr | ⟨d, hd, hq, hr⟩)
    · exact Or.inl hr
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact Or.inr ⟨a, ha, hq, hr⟩
  · rintro (hr | ⟨a, ha, hq, hr⟩)
    · exact Or.inl hr
    · exact Or.inr ⟨planarHistory_forgetDefect φ W 0 _ a,
        Finset.mem_image.mpr ⟨a, ha, rfl⟩, hq, hr⟩

/-- Every physical assigned footprint is unchanged, including carried
inner faces and all their outer owners. -/
theorem planarHistory_forget_assignedFootprint
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) :
    (planarHistory_forget φ W hφ h).assignedFootprint
      (planarHistory_forgetDefectEquiv φ W hφ h d) = h.assignedFootprint d := by
  cases d with
  | inl a => rfl
  | inr g =>
    change (⋃ q ∈ h.innerFootprint g, (planarHistory_forget φ W hφ h).faceCarrier q) = _
    simp only [planarHistory_forget_faceCarrier]
    rfl

/-- The actual carried-footprint overlap graphs are isomorphic. -/
def planarHistory_forgetGraphIso (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    h.overlapGraph ≃g (planarHistory_forget φ W hφ h).overlapGraph where
  toEquiv := planarHistory_forgetDefectEquiv φ W hφ h
  map_rel_iff' := by
    intro a b
    change (planarHistory_forgetDefectEquiv φ W hφ h a ≠
      planarHistory_forgetDefectEquiv φ W hφ h b ∧
      ((planarHistory_forget φ W hφ h).assignedFootprint
        (planarHistory_forgetDefectEquiv φ W hφ h a) ∩
      (planarHistory_forget φ W hφ h).assignedFootprint
        (planarHistory_forgetDefectEquiv φ W hφ h b)).Nonempty) ↔
      (a ≠ b ∧ (h.assignedFootprint a ∩ h.assignedFootprint b).Nonempty)
    rw [(planarHistory_forgetDefectEquiv φ W hφ h).injective.ne_iff,
      planarHistory_forget_assignedFootprint, planarHistory_forget_assignedFootprint]

/-- Physical component footprints are unchanged under the component bijection. -/
theorem planarHistory_forget_componentFootprint
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (C : h.overlapGraph.ConnectedComponent) :
    (planarHistory_forget φ W hφ h).componentFootprint
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
        h.componentFootprint C := by
  let g := planarHistory_forgetGraphIso φ W hφ h
  ext q
  constructor
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    let a := g.symm d
    have ha : a ∈ C.supp :=
      SimpleGraph.ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr hd
    refine Set.mem_iUnion₂.mpr ⟨a, ha, ?_⟩
    have he : planarHistory_forgetDefectEquiv φ W hφ h a = d := g.apply_symm_apply d
    rw [← he, planarHistory_forget_assignedFootprint] at hqd
    exact hqd
  · intro hq
    obtain ⟨d, hd, hqd⟩ := Set.mem_iUnion₂.mp hq
    refine Set.mem_iUnion₂.mpr ⟨g d,
      SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr hd, ?_⟩
    change q ∈ (planarHistory_forget φ W hφ h).assignedFootprint
      (planarHistory_forgetDefectEquiv φ W hφ h d)
    rw [planarHistory_forget_assignedFootprint]
    exact hqd

/-- Isolated physical energy is unchanged for each candidate in each stage. -/
theorem planarHistory_forget_defectExcess
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) :
    (planarHistory_forget φ W hφ h).defectExcess
      (planarHistory_forgetDefectEquiv φ W hφ h d) = h.defectExcess d := by
  cases d <;> rfl

/-- Both actual stage energies, hence every Boltzmann weight, are unchanged. -/
theorem planarHistory_forget_excess
    (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    (planarHistory_forget φ W hφ h).excess1 = (h.outerExcess : ℝ) ∧
    (planarHistory_forget φ W hφ h).excess2 = (h.innerExcess : ℝ) ∧
    (planarHistory_forget φ W hφ h).excess = h.excess := ⟨rfl, rfl, rfl⟩

/-- Component lozenge sets agree exactly, without a period projection. -/
theorem planarHistory_forget_componentTiles
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (C : h.overlapGraph.ConnectedComponent) :
    (planarHistory_forget φ W hφ h).componentTiles
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
        h.componentTiles W.finite_toSet C := by
  unfold SosFinitePlanarHistory.componentTiles SosLocalPlanarHistory.componentTiles
  simp only [planarHistory_forget_componentFootprint]
  rfl

/-- Component allocations agree under the candidate bijection. -/
theorem planarHistory_forget_componentExcess
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (C : h.overlapGraph.ConnectedComponent) :
    (planarHistory_forget φ W hφ h).componentExcess
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
        h.componentExcess C := by
  let g := planarHistory_forgetGraphIso φ W hφ h
  unfold SosFinitePlanarHistory.componentExcess SosLocalPlanarHistory.componentExcess
  rw [← g.toEquiv.sum_comp]
  apply Finset.sum_congr rfl
  intro d _
  have hm : g d ∈ (g.connectedComponentEquiv C).supp ↔ d ∈ C.supp :=
    SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
  change (if g d ∈ (g.connectedComponentEquiv C).supp then
    (planarHistory_forget φ W hφ h).defectExcess (g d) else 0) = _
  simp only [hm]
  change (if d ∈ C.supp then (planarHistory_forget φ W hφ h).defectExcess
    (planarHistory_forgetDefectEquiv φ W hφ h d) else 0) = _
  rw [planarHistory_forget_defectExcess]

/-- The complete normal-and-slot covers retain their actual physical faces. -/
theorem planarHistory_forget_coverFaces
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) :
    (planarHistory_forget φ W hφ h).coverFaces
      (planarHistory_forgetDefectEquiv φ W hφ h d) = h.coverFaces d := by
  cases d <;> rfl

theorem planarHistory_forget_defectAxis
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) :
    (planarHistory_forget φ W hφ h).defectAxis
      (planarHistory_forgetDefectEquiv φ W hφ h d) = h.defectAxis d := by
  cases d <;> rfl

/-- Actual incidence slices, including empty ones, agree before projection. -/
theorem planarHistory_forget_sliceFaces
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect)
    (v : Square) (j : Fin 3) :
    (planarHistory_forget φ W hφ h).sliceFaces
      (planarHistory_forgetDefectEquiv φ W hφ h d) v j = h.sliceFaces d v j := by
  unfold SosFinitePlanarHistory.sliceFaces SosLocalPlanarHistory.sliceFaces
  rw [planarHistory_forget_coverFaces, planarHistory_forget_defectAxis]

theorem planarHistory_forget_sliceSlots
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) :
    (planarHistory_forget φ W hφ h).sliceSlots
      (planarHistory_forgetDefectEquiv φ W hφ h d) = h.sliceSlots d := by
  unfold SosFinitePlanarHistory.sliceSlots SosLocalPlanarHistory.sliceSlots
  rw [planarHistory_forget_coverFaces, planarHistory_forget_defectAxis]

theorem planarHistory_forget_sliceTiles
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect) (p : Square × Fin 3) :
    (planarHistory_forget φ W hφ h).sliceTiles
      (planarHistory_forgetDefectEquiv φ W hφ h d) p = h.sliceTiles W.finite_toSet d p := by
  unfold SosFinitePlanarHistory.sliceTiles SosLocalPlanarHistory.sliceTiles
  simp only [planarHistory_forget_sliceFaces]
  rfl

theorem planarHistory_forget_retainedSlice
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (C : h.overlapGraph.ConnectedComponent)
    (L : ℝ) (d : h.Defect) (p : Square × Fin 3) :
    (planarHistory_forget φ W hφ h).retainedSlice
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) L
      (planarHistory_forgetDefectEquiv φ W hφ h d) p ↔
        h.retainedSlice W.finite_toSet C L d p := by
  unfold SosFinitePlanarHistory.retainedSlice SosLocalPlanarHistory.retainedSlice
  rw [planarHistory_forget_sliceSlots, planarHistory_forget_sliceTiles]
  apply and_congr_left
  intro _
  exact SimpleGraph.ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp
    (φ := planarHistory_forgetGraphIso φ W hφ h) (v := d)

theorem planarHistory_forget_sliceTube
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (d : h.Defect)
    (p : Square × Fin 3) (R : ℝ) :
    (planarHistory_forget φ W hφ h).sliceTube
      (planarHistory_forgetDefectEquiv φ W hφ h d) p R =
        h.sliceTube W.finite_toSet d p R := by
  unfold SosFinitePlanarHistory.sliceTube SosLocalPlanarHistory.sliceTube
  rw [planarHistory_forget_sliceTiles]
  rfl

/-- The retained tube union and the uncovered remainder agree exactly. -/
theorem planarHistory_forget_sliceEnlargement
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (C : h.overlapGraph.ConnectedComponent)
    (L R : ℝ) :
    (planarHistory_forget φ W hφ h).sliceEnlargement
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) L R =
        h.sliceEnlargement W.finite_toSet C L R := by
  let e := planarHistory_forgetDefectEquiv φ W hφ h
  unfold SosFinitePlanarHistory.sliceEnlargement SosLocalPlanarHistory.sliceEnlargement
  unfold SosFinitePlanarHistory.retainedSliceTiles SosLocalPlanarHistory.retainedSliceTiles
  rw [← e.surjective.iUnion_comp, ← e.surjective.iUnion_comp]
  dsimp only [e]
  simp only [planarHistory_forget_retainedSlice, planarHistory_forget_sliceTube,
    planarHistory_forget_sliceTiles, planarHistory_forget_componentTiles]

/-- Both branches of the deterministic high/low enlargement agree. -/
theorem planarHistory_forget_selectedPattern
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ)
    (C : h.overlapGraph.ConnectedComponent) :
    (planarHistory_forget φ W hφ h).selectedPattern β
      ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
        h.selectedPattern W.finite_toSet β C := by
  unfold SosFinitePlanarHistory.selectedPattern SosLocalPlanarHistory.selectedPattern
  rw [planarHistory_forget_componentTiles, planarHistory_forget_componentExcess,
    planarHistory_forget_sliceEnlargement]

/-- The enlarged overlap decomposition agrees, not just its total union. -/
def planarHistory_forgetEnlargedGraphIso
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ) :
    h.enlargedGraph W.finite_toSet β ≃g (planarHistory_forget φ W hφ h).enlargedGraph β where
  toEquiv := (planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv
  map_rel_iff' := by
    intro C D
    change ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C ≠
      (planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv D ∧
      ((planarHistory_forget φ W hφ h).selectedPattern β
        ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) ∩
      (planarHistory_forget φ W hφ h).selectedPattern β
        ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv D)).Nonempty) ↔
      (C ≠ D ∧ (h.selectedPattern W.finite_toSet β C ∩
        h.selectedPattern W.finite_toSet β D).Nonempty)
    rw [((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv).injective.ne_iff,
      planarHistory_forget_selectedPattern, planarHistory_forget_selectedPattern]

/-- The full exact connected-union test agrees under the carrier equivalence. -/
theorem planarHistory_forget_summandIncluded
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) :
    (planarHistory_forget φ W hφ h).summandIncluded β P ↔
      h.summandIncluded W.finite_toSet β P := by
  let e := (planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.summandIncluded SosLocalPlanarHistory.summandIncluded
  rw [← (planarHistory_forgetEnlargedGraphIso φ W hφ h β).connected_iff,
    ← e.surjective.iUnion_comp]
  dsimp only [e]
  simp only [planarHistory_forget_selectedPattern]
  exact and_congr_left (fun _ => e.nonempty_congr.symm)

/-- The actual high-excess component mass agrees. -/
theorem planarHistory_forget_highExcessMass
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ) :
    (planarHistory_forget φ W hφ h).highExcessMass β =
      h.highExcessMass W.finite_toSet β := by
  let e := (planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv
  unfold SosFinitePlanarHistory.highExcessMass SosLocalPlanarHistory.highExcessMass
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro C _
  rw [planarHistory_forget_componentTiles, planarHistory_forget_componentExcess]

/-- Thin and fat are the same source labels after forgetting window proofs. -/
theorem planarHistory_forget_summandThin
    (h : SosLocalPlanarHistory φ (W : Set Cube)) (β : ℝ)
    (P : Finset (HexVertex × HexVertex)) :
    (planarHistory_forget φ W hφ h).summandThin β P ↔
      h.summandThin W.finite_toSet β P := by
  unfold SosFinitePlanarHistory.summandThin SosLocalPlanarHistory.summandThin
  rw [planarHistory_forget_highExcessMass]

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction and comparison lemmas

These are construction helpers for Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; §3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`], not registrations of the aggregate source nodes.

* History quantifiers: the explicit `h`, `d`, `C`, `P`, `β` binders are
 universal; finite-window sums count each complete unordered history once.
* Reference hypotheses: `φ`, `hφ` provide an actual admissible periodic
 reference when present. `τ`, `ρ` in reference-transport helpers are
 arbitrary planar spin fields with exactly their listed directional orders
 and sorting ends. No periodicity is assumed of those fields.
* Window hypotheses: `W`, `T`, `V` and their inclusion, neighbor and
 injectivity conditions are explicit helper premises. They do not replace
 the source uniform-threshold proof.
* Common-pattern hypotheses: `hPτ`, `hPρ` mean containment in the same
 physical oriented-face pattern. Local agreement is derived by normal
 dots in `planarHistory_referenceEq_of_commonFootprint`.
* Explicit local-agreement hypotheses belong only to transport ingredients;
 the actual pattern-candidate equivalence derives them from footprint
 containment. They are not added hypotheses of a source result.
* Conclusions: each displayed equality preserves precisely the named full
 physical field, support, carrier, slice, graph, energy, or source test.
 `Equiv` and graph-isomorphism conclusions supply both inverse operations.
* Coefficient conclusions: the window identities identify literal full,
 thin and fat history sums using the same exhaustive window. Their
 existence quantifier is before every history summand. The periodic
 weight reindexing still evaluates restrictions on the inverse intrinsic
 history; it does not identify them with actual periodic enlargement tests.

### `planarHistory_forgetFamilyEquiv`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetFamilyEquiv (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosLocalPlanarDefect i φ (W: Set Cube) τ)):
 ↥F ≃ ↥(planarHistory_forgetFamily φ W i τ F)
```

### `planarHistory_forgetDefectEquiv`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetDefectEquiv (h: SosLocalPlanarHistory φ (W: Set Cube)):
 h.Defect ≃ (planarHistory_forget φ W hφ h).Defect
```

### `planarHistory_forget_faceCarrier`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_faceCarrier (h: SosLocalPlanarHistory φ (W: Set Cube))
 (q: OrientedReferenceFace):
 (planarHistory_forget φ W hφ h).faceCarrier q = h.faceCarrier q
```

### `planarHistory_forget_assignedFootprint`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_assignedFootprint
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect):
 (planarHistory_forget φ W hφ h).assignedFootprint
 (planarHistory_forgetDefectEquiv φ W hφ h d) = h.assignedFootprint d
```

### `planarHistory_forgetGraphIso`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetGraphIso (h: SosLocalPlanarHistory φ (W: Set Cube)):
 h.overlapGraph ≃g (planarHistory_forget φ W hφ h).overlapGraph
```

### `planarHistory_forget_componentFootprint`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_componentFootprint
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (C: h.overlapGraph.ConnectedComponent):
 (planarHistory_forget φ W hφ h).componentFootprint
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
 h.componentFootprint C
```

### `planarHistory_forget_defectExcess`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_defectExcess
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect):
 (planarHistory_forget φ W hφ h).defectExcess
 (planarHistory_forgetDefectEquiv φ W hφ h d) = h.defectExcess d
```

### `planarHistory_forget_excess`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_excess
 (h: SosLocalPlanarHistory φ (W: Set Cube)):
 (planarHistory_forget φ W hφ h).excess1 = (h.outerExcess: ℝ) ∧
 (planarHistory_forget φ W hφ h).excess2 = (h.innerExcess: ℝ) ∧
 (planarHistory_forget φ W hφ h).excess = h.excess
```

### `planarHistory_forget_componentTiles`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_componentTiles
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (C: h.overlapGraph.ConnectedComponent):
 (planarHistory_forget φ W hφ h).componentTiles
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
 h.componentTiles W.finite_toSet C
```

### `planarHistory_forget_componentExcess`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_componentExcess
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (C: h.overlapGraph.ConnectedComponent):
 (planarHistory_forget φ W hφ h).componentExcess
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
 h.componentExcess C
```

### `planarHistory_forget_coverFaces`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_coverFaces
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect):
 (planarHistory_forget φ W hφ h).coverFaces
 (planarHistory_forgetDefectEquiv φ W hφ h d) = h.coverFaces d
```

### `planarHistory_forget_defectAxis`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_defectAxis
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect):
 (planarHistory_forget φ W hφ h).defectAxis
 (planarHistory_forgetDefectEquiv φ W hφ h d) = h.defectAxis d
```

### `planarHistory_forget_sliceFaces`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_sliceFaces
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect)
 (v: Square) (j: Fin 3):
 (planarHistory_forget φ W hφ h).sliceFaces
 (planarHistory_forgetDefectEquiv φ W hφ h d) v j = h.sliceFaces d v j
```

### `planarHistory_forget_sliceSlots`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_sliceSlots
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect):
 (planarHistory_forget φ W hφ h).sliceSlots
 (planarHistory_forgetDefectEquiv φ W hφ h d) = h.sliceSlots d
```

### `planarHistory_forget_sliceTiles`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_sliceTiles
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect) (p: Square × Fin 3):
 (planarHistory_forget φ W hφ h).sliceTiles
 (planarHistory_forgetDefectEquiv φ W hφ h d) p = h.sliceTiles W.finite_toSet d p
```

### `planarHistory_forget_retainedSlice`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_retainedSlice
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (C: h.overlapGraph.ConnectedComponent)
 (L: ℝ) (d: h.Defect) (p: Square × Fin 3):
 (planarHistory_forget φ W hφ h).retainedSlice
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) L
 (planarHistory_forgetDefectEquiv φ W hφ h d) p ↔
 h.retainedSlice W.finite_toSet C L d p
```

### `planarHistory_forget_sliceTube`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_sliceTube
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (d: h.Defect)
 (p: Square × Fin 3) (R: ℝ):
 (planarHistory_forget φ W hφ h).sliceTube
 (planarHistory_forgetDefectEquiv φ W hφ h d) p R =
 h.sliceTube W.finite_toSet d p R
```

### `planarHistory_forget_sliceEnlargement`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_sliceEnlargement
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (C: h.overlapGraph.ConnectedComponent)
 (L R: ℝ):
 (planarHistory_forget φ W hφ h).sliceEnlargement
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) L R =
 h.sliceEnlargement W.finite_toSet C L R
```

### `planarHistory_forget_selectedPattern`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_selectedPattern
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ)
 (C: h.overlapGraph.ConnectedComponent):
 (planarHistory_forget φ W hφ h).selectedPattern β
 ((planarHistory_forgetGraphIso φ W hφ h).connectedComponentEquiv C) =
 h.selectedPattern W.finite_toSet β C
```

### `planarHistory_forgetEnlargedGraphIso`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetEnlargedGraphIso
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ):
 h.enlargedGraph W.finite_toSet β ≃g (planarHistory_forget φ W hφ h).enlargedGraph β
```

### `planarHistory_forget_summandIncluded`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_summandIncluded
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)):
 (planarHistory_forget φ W hφ h).summandIncluded β P ↔
 h.summandIncluded W.finite_toSet β P
```

### `planarHistory_forget_highExcessMass`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_highExcessMass
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ):
 (planarHistory_forget φ W hφ h).highExcessMass β =
 h.highExcessMass W.finite_toSet β
```

### `planarHistory_forget_summandThin`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_summandThin
 (h: SosLocalPlanarHistory φ (W: Set Cube)) (β : ℝ)
 (P: Finset (HexVertex × HexVertex)):
 (planarHistory_forget φ W hφ h).summandThin β P ↔
 h.summandThin W.finite_toSet β P
```

-/
