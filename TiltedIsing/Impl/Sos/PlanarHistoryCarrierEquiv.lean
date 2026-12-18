-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryLocalization
public import TiltedIsing.Impl.Sos.SmallLocalityHistoryEquiv

/-! # Forgetting the window in actual planar histories

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Window proof fields do not change spin fields,
actual supports, or the unordered families. The intermediate remains the
reference of the inner family.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}

/-- The planar reference underlying an admissible monotone periodic surface. -/
def planarHistory_reference (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) : PlanarFootprintReference where
  spin := φ.1
  monotone := by
    intro c i hc
    have hm : AntitoneIn i φ.1 := by fin_cases i <;> simp_all [IsMonotoneSurface]
    have he : stepCube (c - TiltedIsing.unitVec i) i = c := by
      fin_cases i <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
    exact Bool.le_iff_imp.mp (by simpa only [he] using hm (c - TiltedIsing.unitVec i)) hc
  ends := fun i => hasFiberEnds_of_tiltedConfigs n Θ₁ Θ₂ _ φ.1
    (Classical.choose_spec φ.2) i

/-- A field supported in a finite window differs finitely from any other
field equal to the same reference off that window. -/
theorem planarHistory_finite_difference (W : Finset Cube) (f σ τ : Cube → Bool)
    (hσ : ∀ c ∉ W, σ c = f c) (hτ : ∀ c ∉ W, τ c = f c) :
    {c | σ c ≠ τ c}.Finite := by
  apply W.finite_toSet.subset
  intro c hc
  by_contra hn
  exact hc ((hσ c hn).trans (hτ c hn).symm)

section Window
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (W : Finset Cube)

/-- Forget a local state's window proof, retaining its actual spin field. -/
def planarHistory_forgetState
    (σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube)) : SosFinitePlanarState φ.1 :=
  ⟨σ.1, planarHistory_finite_difference W φ.1 σ.1 φ.1 σ.2 (fun _ _ => rfl)⟩

/-- Forget a candidate's window proof; the finite-change property is
relative to its actual stage reference, including for inner candidates. -/
def planarHistory_forgetDefect (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (d : SosLocalPlanarDefect i φ (W : Set Cube) τ) : SosFinitePlanarDefect i τ.1 :=
  ⟨⟨d.1.1, planarHistory_finite_difference W φ.1 d.1.1 τ.1 d.1.2 τ.2⟩, d.2⟩

theorem planarHistory_forgetDefect_injective (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube)) :
    Function.Injective (planarHistory_forgetDefect φ W i τ) := by
  intro d e he
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun d => d.1.1) he

/-- The actual family after forgetting its window proof. -/
def planarHistory_forgetFamily (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosLocalPlanarDefect i φ (W : Set Cube) τ)) :
    Finset (SosFinitePlanarDefect i τ.1) :=
  F.image (planarHistory_forgetDefect φ W i τ)

theorem planarHistory_forgetFamily_separated (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosLocalPlanarDefect i φ (W : Set Cube) τ))
    (hF : SosLocalPlanarFamilySeparated F) :
    SosFinitePlanarSeparated (planarHistory_forgetFamily φ W i τ F) := by
  intro d hd e he hne x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
  exact hF a ha b hb (fun hab => hne (congrArg _ hab)) x hx y hy

theorem planarHistory_forgetFamily_realizes (i : Fin 3)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosLocalPlanarDefect i φ (W : Set Cube) τ))
    (hp : SosLocalPlanarFamilyRealizes F σ) :
    SosFinitePlanarRealizes (planarHistory_forgetFamily φ W i τ F) σ.1 := by
  constructor
  · intro d hd c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    exact hp.1 a ha c hc
  · intro c hc
    apply hp.2 c
    intro d hd
    exact hc (planarHistory_forgetDefect φ W i τ d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)

/-- Forget the finite window without changing either configuration or
unordered family of actual defects. -/
def planarHistory_forget (hφ : IsMonotoneSurface φ.1)
    (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    SosFinitePlanarHistory (planarHistory_reference φ hφ) where
  intermediate := planarHistory_forgetState φ W h.intermediate
  finalState := planarHistory_forgetState φ W h.finalState
  spinConstraints := h.spinConstraints
  outerDefects := planarHistory_forgetFamily φ W 0 (sosSmallLocality_baseState φ _) h.outerDefects
  outerSeparated := planarHistory_forgetFamily_separated φ W 0 _ _ h.outerSeparated
  outerPatch := planarHistory_forgetFamily_realizes φ W 0 _ _ _ h.outerPatch
  innerDefects := planarHistory_forgetFamily φ W 1 h.intermediate h.innerDefects
  innerSeparated := planarHistory_forgetFamily_separated φ W 1 _ _ h.innerSeparated
  innerPatch := planarHistory_forgetFamily_realizes φ W 1 _ _ _ h.innerPatch

/-- Forgetting a window proof produces an intrinsically confined history. -/
theorem planarHistory_forget_confined (hφ : IsMonotoneSurface φ.1)
    (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    (planarHistory_forget φ W hφ h).modificationWindow ⊆ W := by
  intro c hc
  by_contra hn
  simp only [SosFinitePlanarHistory.modificationWindow, Finset.mem_union] at hc
  have hH := h.intermediate.2 c hn
  have hF := h.finalState.2 c hn
  rcases hc with ((hc | hc) | hc) | hc
  · have hc' : h.intermediate.1 c ≠ φ.1 c := by simpa [SosFinitePlanarHistory.changes, planarHistory_forget, planarHistory_forgetState,
      planarHistory_forgetDefect, planarHistory_reference, sosSmallLocality_baseState] using hc
    exact hc' hH
  · have hc' : h.finalState.1 c ≠ φ.1 c := by simpa [SosFinitePlanarHistory.changes, planarHistory_forget, planarHistory_forgetState,
      planarHistory_forgetDefect, planarHistory_reference, sosSmallLocality_baseState] using hc
    exact hc' hF
  · obtain ⟨d, hd, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have hc' : a.1.1 c ≠ φ.1 c := by simpa [SosFinitePlanarHistory.changes, planarHistory_forget, planarHistory_forgetState,
      planarHistory_forgetDefect, planarHistory_reference, sosSmallLocality_baseState] using hc
    exact hc' (a.1.2 c hn)
  · obtain ⟨d, hd, hc⟩ := Finset.mem_biUnion.mp hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    have hc' : a.1.1 c ≠ h.intermediate.1 c := by simpa [SosFinitePlanarHistory.changes, planarHistory_forget, planarHistory_forgetState,
      planarHistory_forgetDefect, planarHistory_reference, sosSmallLocality_baseState] using hc
    exact hc' ((a.1.2 c hn).trans hH.symm)

/-- The window is only a proof on the intrinsic history. -/
def planarHistory_forgetConfined (hφ : IsMonotoneSurface φ.1)
    (h : SosLocalPlanarHistory φ (W : Set Cube)) :
    SosConfinedPlanarHistory (planarHistory_reference φ hφ) W :=
  ⟨planarHistory_forget φ W hφ h, planarHistory_forget_confined φ W hφ h⟩

end Window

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

### `planarHistory_reference`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_reference (φ : PeriodicTorusSurface n Θ₁ Θ₂)
 (hφ : IsMonotoneSurface φ.1): PlanarFootprintReference
```

### `planarHistory_finite_difference`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_finite_difference (W: Finset Cube) (f σ τ : Cube → Bool)
 (hσ : ∀ c ∉ W, σ c = f c) (hτ : ∀ c ∉ W, τ c = f c):
 {c | σ c ≠ τ c}.Finite
```

### `planarHistory_forgetState`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetState
 (σ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube)): SosFinitePlanarState φ.1
```

### `planarHistory_forgetDefect`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetDefect (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (d: SosLocalPlanarDefect i φ (W: Set Cube) τ): SosFinitePlanarDefect i τ.1
```

### `planarHistory_forgetDefect_injective`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forgetDefect_injective (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube)):
 Function.Injective (planarHistory_forgetDefect φ W i τ)
```

### `planarHistory_forgetFamily`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetFamily (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosLocalPlanarDefect i φ (W: Set Cube) τ)):
 Finset (SosFinitePlanarDefect i τ.1)
```

### `planarHistory_forgetFamily_separated`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forgetFamily_separated (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosLocalPlanarDefect i φ (W: Set Cube) τ))
 (hF: SosLocalPlanarFamilySeparated F):
 SosFinitePlanarSeparated (planarHistory_forgetFamily φ W i τ F)
```

### `planarHistory_forgetFamily_realizes`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forgetFamily_realizes (i: Fin 3)
 (τ σ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosLocalPlanarDefect i φ (W: Set Cube) τ))
 (hp: SosLocalPlanarFamilyRealizes F σ):
 SosFinitePlanarRealizes (planarHistory_forgetFamily φ W i τ F) σ.1
```

### `planarHistory_forget`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forget (hφ : IsMonotoneSurface φ.1)
 (h: SosLocalPlanarHistory φ (W: Set Cube)):
 SosFinitePlanarHistory (planarHistory_reference φ hφ)
```

### `planarHistory_forget_confined`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_confined (hφ : IsMonotoneSurface φ.1)
 (h: SosLocalPlanarHistory φ (W: Set Cube)):
 (planarHistory_forget φ W hφ h).modificationWindow ⊆ W
```

### `planarHistory_forgetConfined`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_forgetConfined (hφ : IsMonotoneSurface φ.1)
 (h: SosLocalPlanarHistory φ (W: Set Cube)):
 SosConfinedPlanarHistory (planarHistory_reference φ hφ) W
```

-/
