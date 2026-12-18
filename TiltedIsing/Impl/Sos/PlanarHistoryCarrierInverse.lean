-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryCarrierEquiv

/-! # Restoring a window proof on intrinsic planar histories

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. This construction changes no spin field and adds
no enumeration of windows to the history sum.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

variable {n Θ₁ Θ₂ : ℕ+}
variable (φ : PeriodicTorusSurface n Θ₁ Θ₂) (W : Finset Cube)

/-- Restore the localization proof on a candidate with unchanged exterior. -/
def planarHistory_localizeDefect (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (d : SosFinitePlanarDefect i τ.1) (hd : ∀ c ∉ W, d.1.1 c = φ.1 c) :
    SosLocalPlanarDefect i φ (W : Set Cube) τ := ⟨⟨d.1.1, hd⟩, d.2⟩

/-- Restore window proofs on an unordered finite family, with no change
to its member spin fields. -/
def planarHistory_localizeFamily (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosFinitePlanarDefect i τ.1))
    (hF : ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c) :
    Finset (SosLocalPlanarDefect i φ (W : Set Cube) τ) :=
  F.attach.image (fun d => planarHistory_localizeDefect φ W i τ d.1 (hF d.1 d.2))

/-- Forgetting restored localization proofs recovers the exact family. -/
theorem planarHistory_forget_localizeFamily (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosFinitePlanarDefect i τ.1))
    (hF : ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c) :
    planarHistory_forgetFamily φ W i τ (planarHistory_localizeFamily φ W i τ F hF) = F := by
  ext d
  simp only [planarHistory_forgetFamily, planarHistory_localizeFamily, Finset.mem_image,
    Finset.mem_attach, true_and]
  constructor
  · rintro ⟨a, ⟨b, rfl⟩, he⟩
    have he' : b.1 = d := he
    exact he' ▸ b.2
  · intro hd
    exact ⟨planarHistory_localizeDefect φ W i τ d (hF d hd), ⟨⟨d, hd⟩, rfl⟩, rfl⟩

/-- Compatibility is unchanged when only localization proofs are restored. -/
theorem planarHistory_localizeFamily_separated (i : Fin 3)
    (τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosFinitePlanarDefect i τ.1))
    (hF : ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c)
    (hs : SosFinitePlanarSeparated F) :
    SosLocalPlanarFamilySeparated (planarHistory_localizeFamily φ W i τ F hF) := by
  intro d hd e he hne x hx y hy
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp he
  apply hs a.1 a.2 b.1 b.2 _ x hx y hy
  intro hab
  apply hne
  apply Subtype.ext
  apply Subtype.ext
  exact congrArg (fun d => d.1.1) hab

/-- Both clauses of the full patch identity survive restoring window proofs. -/
theorem planarHistory_localizeFamily_realizes (i : Fin 3)
    (τ σ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube))
    (F : Finset (SosFinitePlanarDefect i τ.1))
    (hF : ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c)
    (hp : SosFinitePlanarRealizes F σ.1) :
    SosLocalPlanarFamilyRealizes (planarHistory_localizeFamily φ W i τ F hF) σ := by
  constructor
  · intro d hd c hc
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hd
    exact hp.1 a.1 a.2 c hc
  · intro c hc
    apply hp.2 c
    intro d hd
    exact hc (planarHistory_localizeDefect φ W i τ d (hF d hd))
      (Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_attach _ _, rfl⟩)

/-- An intrinsically confined history gives the old local carrier, with
exactly the same intermediate, final, and isolated configurations. -/
def planarHistory_localize (hφ : IsMonotoneSurface φ.1)
    (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W) :
    SosLocalPlanarHistory φ (W : Set Cube) := by
  have hout := fun (c : Cube) (hc : c ∉ W) => h.1.outside_modificationWindow c (fun hm => hc (h.2 hm))
  let H : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube) :=
    ⟨h.1.intermediate.1, fun c hc => (hout c hc).1⟩
  let F : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      (sosSmallLocality_surfaceSpin φ) (W : Set Cube) :=
    ⟨h.1.finalState.1, fun c hc => (hout c hc).2.1⟩
  have hO : ∀ d ∈ h.1.outerDefects, ∀ c ∉ W, d.1.1 c = φ.1 c :=
    fun d hd c hc => (hout c hc).2.2.1 d hd
  have hI : ∀ d ∈ h.1.innerDefects, ∀ c ∉ W, d.1.1 c = φ.1 c :=
    fun d hd c hc => (hout c hc).2.2.2 d hd
  exact {
    intermediate := H
    finalState := F
    spinConstraints := h.1.spinConstraints
    outerDefects := planarHistory_localizeFamily φ W 0 (sosSmallLocality_baseState φ _) h.1.outerDefects hO
    outerSeparated := planarHistory_localizeFamily_separated φ W 0 _ _ hO h.1.outerSeparated
    outerPatch := planarHistory_localizeFamily_realizes φ W 0 _ H _ hO h.1.outerPatch
    innerDefects := planarHistory_localizeFamily φ W 1 H h.1.innerDefects hI
    innerSeparated := planarHistory_localizeFamily_separated φ W 1 H _ hI h.1.innerSeparated
    innerPatch := planarHistory_localizeFamily_realizes φ W 1 H F _ hI h.1.innerPatch }

/-- Equality of intrinsic histories is equality of their physical fields
and their two unordered families; proof fields carry no multiplicity. -/
theorem planarHistory_eq_of_fields {ρ : PlanarFootprintReference}
    (h k : SosFinitePlanarHistory ρ)
    (hH : h.intermediate.1 = k.intermediate.1)
    (hF : h.finalState.1 = k.finalState.1)
    (hO : h.outerDefects = k.outerDefects)
    (hI : HEq h.innerDefects k.innerDefects) : h = k := by
  rcases h with ⟨H, F, hs, O, ho, po, I, hi, pi⟩
  rcases k with ⟨H', F', hs', O', ho', po', I', hi', pi'⟩
  have heH : H = H' := Subtype.ext hH
  have heF : F = F' := Subtype.ext hF
  cases heH
  cases heF
  cases hO
  have heI : I = I' := eq_of_heq hI
  cases heI
  rfl

/-- Restoring and forgetting localization is the identity on intrinsic
histories, including the dependent inner family. -/
theorem planarHistory_forget_localize (hφ : IsMonotoneSurface φ.1)
    (h : SosConfinedPlanarHistory (planarHistory_reference φ hφ) W) :
    planarHistory_forget φ W hφ (planarHistory_localize φ W hφ h) = h.1 := by
  apply planarHistory_eq_of_fields
  · rfl
  · rfl
  · dsimp only [planarHistory_forget, planarHistory_localize]
    unfold planarHistory_forgetFamily planarHistory_localizeFamily
    rw [Finset.image_image]
    change h.1.outerDefects.attach.image Subtype.val = h.1.outerDefects
    exact Finset.attach_image_val
  · apply heq_of_eq
    dsimp only [planarHistory_forget, planarHistory_localize]
    unfold planarHistory_forgetFamily planarHistory_localizeFamily
    rw [Finset.image_image]
    change h.1.innerDefects.attach.image Subtype.val = h.1.innerDefects
    exact Finset.attach_image_val

/-- Forgetting proof fields is injective on complete decorated histories. -/
theorem planarHistory_forget_injective (hφ : IsMonotoneSurface φ.1) :
    Function.Injective (planarHistory_forget φ W hφ) := by
  intro h k he
  have hH : h.intermediate = k.intermediate := Subtype.ext
    (congrArg (fun h => h.intermediate.1) he)
  have hF : h.finalState = k.finalState := Subtype.ext
    (congrArg (fun h => h.finalState.1) he)
  rcases h with ⟨H, F, hs, O, ho, po, I, hi, pi⟩
  rcases k with ⟨H', F', hs', O', ho', po', I', hi', pi'⟩
  dsimp only at hH hF
  cases hH
  cases hF
  have hO : O = O' := Finset.image_injective
    (planarHistory_forgetDefect_injective φ W 0 _) (congrArg (fun h => h.outerDefects) he)
  cases hO
  have heI := congrArg (fun h => h.innerDefects.image (fun d => d.1.1)) he
  have hI : I = I' := by
    apply Finset.image_injective (f := fun d : SosLocalPlanarDefect 1 φ (W : Set Cube) H => d.1.1)
      (fun a b hab => Subtype.ext (Subtype.ext hab))
    change (I.image (planarHistory_forgetDefect φ W 1 H)).image (fun d => d.1.1) =
      (I'.image (planarHistory_forgetDefect φ W 1 H)).image (fun d => d.1.1) at heI
    rw [Finset.image_image, Finset.image_image] at heI
    exact heI
  cases hI
  rfl

/-- Intrinsic confinement is equivalent to the previous planar window
carrier. No geometry premise is needed for this change of representation. -/
def planarHistory_windowEquiv (hφ : IsMonotoneSurface φ.1) :
    SosConfinedPlanarHistory (planarHistory_reference φ hφ) W ≃
      SosLocalPlanarHistory φ (W : Set Cube) where
  toFun := planarHistory_localize φ W hφ
  invFun := planarHistory_forgetConfined φ W hφ
  left_inv h := Subtype.ext (planarHistory_forget_localize φ W hφ h)
  right_inv h := by
    apply planarHistory_forget_injective φ W hφ
    exact planarHistory_forget_localize φ W hφ (planarHistory_forgetConfined φ W hφ h)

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

### `planarHistory_localizeDefect`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_localizeDefect (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (d: SosFinitePlanarDefect i τ.1) (hd: ∀ c ∉ W, d.1.1 c = φ.1 c):
 SosLocalPlanarDefect i φ (W: Set Cube) τ
```

### `planarHistory_localizeFamily`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_localizeFamily (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosFinitePlanarDefect i τ.1))
 (hF: ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c):
 Finset (SosLocalPlanarDefect i φ (W: Set Cube) τ)
```

### `planarHistory_forget_localizeFamily`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_localizeFamily (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosFinitePlanarDefect i τ.1))
 (hF: ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c):
 planarHistory_forgetFamily φ W i τ (planarHistory_localizeFamily φ W i τ F hF) = F
```

### `planarHistory_localizeFamily_separated`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_localizeFamily_separated (i: Fin 3)
 (τ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosFinitePlanarDefect i τ.1))
 (hF: ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c)
 (hs: SosFinitePlanarSeparated F):
 SosLocalPlanarFamilySeparated (planarHistory_localizeFamily φ W i τ F hF)
```

### `planarHistory_localizeFamily_realizes`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_localizeFamily_realizes (i: Fin 3)
 (τ σ : LocalCopy.LiftedState
 (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 (sosSmallLocality_surfaceSpin φ) (W: Set Cube))
 (F: Finset (SosFinitePlanarDefect i τ.1))
 (hF: ∀ d ∈ F, ∀ c ∉ W, d.1.1 c = φ.1 c)
 (hp: SosFinitePlanarRealizes F σ.1):
 SosLocalPlanarFamilyRealizes (planarHistory_localizeFamily φ W i τ F hF) σ
```

### `planarHistory_localize`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_localize (hφ : IsMonotoneSurface φ.1)
 (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) W):
 SosLocalPlanarHistory φ (W: Set Cube)
```

### `planarHistory_eq_of_fields`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_eq_of_fields {ρ : PlanarFootprintReference}
 (h k: SosFinitePlanarHistory ρ)
 (hH: h.intermediate.1 = k.intermediate.1)
 (hF: h.finalState.1 = k.finalState.1)
 (hO: h.outerDefects = k.outerDefects)
 (hI: HEq h.innerDefects k.innerDefects): h = k
```

### `planarHistory_forget_localize`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_localize (hφ : IsMonotoneSurface φ.1)
 (h: SosConfinedPlanarHistory (planarHistory_reference φ hφ) W):
 planarHistory_forget φ W hφ (planarHistory_localize φ W hφ h) = h.1
```

### `planarHistory_forget_injective`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_forget_injective (hφ : IsMonotoneSurface φ.1):
 Function.Injective (planarHistory_forget φ W hφ)
```

### `planarHistory_windowEquiv`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_windowEquiv (hφ : IsMonotoneSurface φ.1):
 SosConfinedPlanarHistory (planarHistory_reference φ hφ) W ≃
 SosLocalPlanarHistory φ (W: Set Cube)
```

-/
