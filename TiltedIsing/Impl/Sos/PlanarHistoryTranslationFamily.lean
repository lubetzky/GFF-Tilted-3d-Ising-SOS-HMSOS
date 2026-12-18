-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryTranslation

/-! # Translating unordered intrinsic planar families

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Translation preserves the exact patch equation
on every sorting fiber, with no new family enumeration.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

section Family
variable (v : Cube) (i : Fin 3) (τ : Cube → Bool) (hτ : HasFiberEnds i τ)
    (F : Finset (SosFinitePlanarDefect i τ))

/-- Translation of the actual unordered family. -/
def planarHistory_familyShift : Finset (SosFinitePlanarDefect i (sosLocalitySpinShift v τ)) :=
  F.image (planarHistory_defectShift v i τ hτ)

/-- Translated family members are in bijection with the original members. -/
def planarHistory_familyShiftEquiv : ↥F ≃ ↥(planarHistory_familyShift v i τ hτ F) :=
  Equiv.ofBijective
    (fun d => ⟨planarHistory_defectShift v i τ hτ d.1, Finset.mem_image.mpr ⟨d.1, d.2, rfl⟩⟩)
    ⟨fun a b he => Subtype.ext (planarHistory_defectShift_injective v i τ hτ
      (congrArg Subtype.val he)), by
      rintro ⟨d, hd⟩
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
      exact ⟨⟨a, ha⟩, rfl⟩⟩

/-- Star separation is unchanged by physical translation. -/
theorem planarHistory_familyShift_separated (hF : SosFinitePlanarSeparated F) :
    SosFinitePlanarSeparated (planarHistory_familyShift v i τ hτ F) := by
  intro d hd e he hne x hx y hy
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp he
  change x ∈ axisDefectSupport i (sosLocalitySpinShift v a.1.1) (sosLocalitySpinShift v τ) at hx
  change y ∈ axisDefectSupport i (sosLocalitySpinShift v b.1.1) (sosLocalitySpinShift v τ) at hy
  rw [sosLocalitySpinShift_axisDefectSupport] at hx hy
  have hs := hF a ha b hb (fun hab => hne (congrArg _ hab))
    (x + axisPlanePoint i v) hx (y + axisPlanePoint i v) hy
  intro hxy
  apply hs
  rcases hxy with rfl | hxy
  · exact Or.inl rfl
  · exact Or.inr (by simpa [SqStarAdj, Prod.ext_iff, Prod.add_def] using hxy)

/-- Both clauses of the actual patch identity commute with translation. -/
theorem planarHistory_familyShift_realizes (σ : Cube → Bool) (hp : SosFinitePlanarRealizes F σ) :
    SosFinitePlanarRealizes (planarHistory_familyShift v i τ hτ F) (sosLocalitySpinShift v σ) := by
  have hproj (c : Cube) : axisPlanePoint i (c + v) = axisPlanePoint i c + axisPlanePoint i v :=
    (axisProjection i).map_add c v
  constructor
  · intro d hd c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hd
    change axisPlanePoint i c ∈ axisDefectSupport i
      (sosLocalitySpinShift v a.1.1) (sosLocalitySpinShift v τ) at hc
    rw [sosLocalitySpinShift_axisDefectSupport] at hc
    change σ (c + v) = a.1.1 (c + v)
    exact hp.1 a ha (c + v) (by simpa only [hproj, Set.mem_preimage] using hc)
  · intro c hc
    change σ (c + v) = τ (c + v)
    apply hp.2
    intro d hd hs
    apply hc (planarHistory_defectShift v i τ hτ d) (Finset.mem_image.mpr ⟨d, hd, rfl⟩)
    change axisPlanePoint i c ∈ axisDefectSupport i
      (sosLocalitySpinShift v d.1.1) (sosLocalitySpinShift v τ)
    rw [sosLocalitySpinShift_axisDefectSupport]
    simpa only [hproj, Set.mem_preimage] using hs

end Family

namespace SosFinitePlanarHistory
variable {φ : PlanarFootprintReference}

/-- Translate an entire intrinsic history, with both its unordered actual
families, both patch identities and the intermediate inner reference. -/
def shift (v : Cube) (h : SosFinitePlanarHistory φ) :
    SosFinitePlanarHistory (planarHistory_referenceShift v φ) := by
  have hHends := fun i => planarHistory_state_ends h.intermediate i (φ.ends i)
  have hFends := fun i => planarHistory_state_ends h.finalState i (φ.ends i)
  have hsortH : tetris 0 (sosLocalitySpinShift v h.intermediate.1) =
      sosLocalitySpinShift v φ.spin := by
    funext c
    unfold sosLocalitySpinShift
    rw [tetris_translate 0 h.intermediate.1 (hHends 0), h.spinConstraints.1]
  have hsortF : tetris 1 (sosLocalitySpinShift v h.finalState.1) =
      sosLocalitySpinShift v h.intermediate.1 := by
    funext c
    unfold sosLocalitySpinShift
    rw [tetris_translate 1 h.finalState.1 (hFends 1), h.spinConstraints.2.1]
  exact {
    intermediate := planarHistory_stateShift v h.intermediate
    finalState := planarHistory_stateShift v h.finalState
    spinConstraints := ⟨hsortH, hsortF,
      sosLocalitySpinShift_antitone v 1 _ h.spinConstraints.2.2.1,
      sosLocalitySpinShift_antitone v 2 _ h.spinConstraints.2.2.2.1,
      sosLocalitySpinShift_antitone v 2 _ h.spinConstraints.2.2.2.2⟩
    outerDefects := planarHistory_familyShift v 0 φ.spin (φ.ends 0) h.outerDefects
    outerSeparated := planarHistory_familyShift_separated v 0 φ.spin (φ.ends 0) _ h.outerSeparated
    outerPatch := planarHistory_familyShift_realizes v 0 φ.spin (φ.ends 0) _ _ h.outerPatch
    innerDefects := planarHistory_familyShift v 1 h.intermediate.1 (hHends 1) h.innerDefects
    innerSeparated := planarHistory_familyShift_separated v 1 h.intermediate.1 (hHends 1) _ h.innerSeparated
    innerPatch := planarHistory_familyShift_realizes v 1 h.intermediate.1 (hHends 1) _ _ h.innerPatch }

/-- Both translated stage energies equal the original physical energies. -/
theorem shift_excess (v : Cube) (h : SosFinitePlanarHistory φ) :
    (h.shift v).excess1 = h.excess1 ∧ (h.shift v).excess2 = h.excess2 ∧
      (h.shift v).excess = h.excess := by
  have h₁ : (h.shift v).excess1 = h.excess1 :=
    congrArg (fun z : ℤ => (z : ℝ)) (planarHistory_shift_energy v h.intermediate.1 φ.spin)
  have h₂ : (h.shift v).excess2 = h.excess2 :=
    congrArg (fun z : ℤ => (z : ℝ)) (planarHistory_shift_energy v h.finalState.1 h.intermediate.1)
  exact ⟨h₁, h₂, by unfold excess; rw [h₁, h₂]⟩

end SosFinitePlanarHistory

end
end TiltedIsing.Impl.Sos
end

/-!
## Physical translation

Statements are verbatim in the declared namespace and section variables.

* `v` is any physical cube translation; `i` retains the actual sorting axis.
* `τ`, `hτ` provide exactly the sorting ends needed by the source Tetris
 translation lemma; no periodicity or chosen finite slab is assumed.
* `F`, `hF`, `hp` are the actual unordered finite family, its separation,
 and both clauses of its full patch equation. Their translated versions
 preserve those exact constraints on every sorting fiber.
* `φ`, `h` range over all actual ended planar references and intrinsic
 finite histories. The translated intermediate is the inner reference.
* `Equiv` supplies actual inverse operations on both full spin fields and
 both canonical unordered families. Reference proof casts carry no labels.
* The three energy conclusions preserve each actual stage and its total
 physical Boltzmann weight. No coefficient-test covariance is claimed by
 these carrier/energy lemmas alone.

### `planarHistory_familyShift`

```lean
def planarHistory_familyShift: Finset (SosFinitePlanarDefect i (sosLocalitySpinShift v τ))
```

### `planarHistory_familyShiftEquiv`

```lean
def planarHistory_familyShiftEquiv: ↥F ≃ ↥(planarHistory_familyShift v i τ hτ F)
```

### `planarHistory_familyShift_separated`

```lean
theorem planarHistory_familyShift_separated (hF: SosFinitePlanarSeparated F):
 SosFinitePlanarSeparated (planarHistory_familyShift v i τ hτ F)
```

### `planarHistory_familyShift_realizes`

```lean
theorem planarHistory_familyShift_realizes (σ : Cube → Bool) (hp: SosFinitePlanarRealizes F σ):
 SosFinitePlanarRealizes (planarHistory_familyShift v i τ hτ F) (sosLocalitySpinShift v σ)
```

### `shift`

```lean
def shift (v: Cube) (h: SosFinitePlanarHistory φ):
 SosFinitePlanarHistory (planarHistory_referenceShift v φ)
```

### `shift_excess`

```lean
theorem shift_excess (v: Cube) (h: SosFinitePlanarHistory φ):
 (h.shift v).excess1 = h.excess1 ∧ (h.shift v).excess2 = h.excess2 ∧
 (h.shift v).excess = h.excess
```

-/
