-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourCollectionDeletion
import Mathlib.Tactic

/-! # Occurrence bounds for finite contour gases

The deletion estimate for a prescribed contour in the finite hard-core gas
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). This is the single-contour instance
of the proved collection-deletion injection. -/

@[expose] public section
noncomputable section

namespace TiltedIsing.Impl.Ising.ContourGas

attribute [local instance] Classical.propDecidable

/-- Probability mass of samples containing each member of a prescribed compatible
collection. The sample space is the occurrence subtype, so this is exactly the
finite-gas probability of the prescribed occurrence. -/
def contourCollectionOccurrenceMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (J : Finset G.Carrier) : ENNReal :=
  ∑' F : CollectionOccurrence (G := G) (L := L) J, lawPMF π F.val

/-- Probability mass of an event in the finite-volume gas. -/
def contourFamilyEventMass {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (E : GasAllowedFamily (G := G) L → Prop) : ENNReal :=
  ∑' F : GasAllowedFamily (G := G) L, if E F then lawPMF π F else 0

/-- The event that a prescribed contour is present is the singleton occurrence subtype. -/
theorem contourFamilyEventMass_present_eq {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (γ : G.Carrier) :
    contourFamilyEventMass π (fun F => γ ∈ F.val.val) =
      contourCollectionOccurrenceMass π {γ} := by
  let E : Set (GasAllowedFamily (G := G) L) := {F | γ ∈ F.val.val}
  let e : E ≃ CollectionOccurrence (G := G) (L := L) {γ} :=
    { toFun := fun F =>
        have hE : F.val ∈ E := F.property
        have hmem : γ ∈ F.val.val.val := by
          change γ ∈ F.val.val.val at hE
          exact hE
        ⟨F.val, by
          intro δ hδ
          have hδγ : δ = γ := Finset.mem_singleton.mp hδ
          simpa [hδγ] using hmem⟩
      invFun := fun F =>
        have hmem : γ ∈ F.val.val.val := F.property (by simp)
        ⟨F.val, by
          change γ ∈ F.val.val.val
          exact hmem⟩
      left_inv := by intro F; apply Subtype.ext; rfl
      right_inv := by intro F; apply Subtype.ext; rfl }
  calc
    contourFamilyEventMass π (fun F => γ ∈ F.val.val) =
        ∑' F : E, lawPMF π F.val := by
      dsimp [contourFamilyEventMass]
      calc
        _ = ∑' F : GasAllowedFamily (G := G) L,
            E.indicator (fun F => lawPMF π F) F := by
          apply tsum_congr
          intro F
          by_cases h : γ ∈ F.val.val <;> simp [E, h]
        _ = ∑' F : E, lawPMF π F.val :=
          (tsum_subtype E (fun F => lawPMF π F)).symm
    _ = contourCollectionOccurrenceMass π {γ} := by
      rw [contourCollectionOccurrenceMass]
      exact e.tsum_eq fun F => lawPMF π F.val

/-- Deletion bounds the probability of one specified contour by its activity
(the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem contourOccurrenceMass_le_activity {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (γ : G.Carrier) :
    contourCollectionOccurrenceMass π {γ} ≤ z γ := by
  simpa [contourCollectionOccurrenceMass] using collectionDeletion π ({γ} : Finset G.Carrier)

/-- A finite union of contour-occurrence events is bounded by the sum of the activities.
This is `lem:deletion` followed by the union bound, used for the simultaneous filling-tail
estimate in the proof of Proposition 6.25 [`prop:ising-contour-kernel`]. -/
theorem contourFamilyEventMass_exists_le_sum {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Finset G.Carrier) :
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, γ ∈ F.val.val) ≤
      ∑' γ : {γ // γ ∈ S}, (z γ.1 : ENNReal) := by
  classical
  calc
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, γ ∈ F.val.val) ≤
        ∑' F : GasAllowedFamily (G := G) L,
          ∑' γ : {γ // γ ∈ S},
            (if γ.1 ∈ F.val.val then lawPMF π F else 0) := by
      unfold contourFamilyEventMass
      apply ENNReal.tsum_le_tsum
      intro F
      by_cases he : ∃ γ ∈ S, γ ∈ F.val.val
      · obtain ⟨γ, hγS, hγF⟩ := he
        have hEvent : ∃ δ ∈ S, δ ∈ F.val.val := ⟨γ, hγS, hγF⟩
        have hsingle : lawPMF π F ≤
            ∑' δ : {δ // δ ∈ S}, if δ.val ∈ F.val.val then lawPMF π F else 0 := by
          rw [tsum_fintype]
          have hs := Finset.single_le_sum
            (s := Finset.univ)
            (f := fun δ : {δ // δ ∈ S} =>
              if δ.val ∈ F.val.val then lawPMF π F else 0)
            (fun δ hδ => bot_le) (Finset.mem_univ ⟨γ, hγS⟩)
          simpa [hγF] using hs
        simpa only [if_pos hEvent] using hsingle
      · simp [he]
    _ = ∑' γ : {γ // γ ∈ S}, contourFamilyEventMass π (fun F => γ.1 ∈ F.val.val) := by
      rw [ENNReal.tsum_comm]
      apply tsum_congr
      intro γ
      apply tsum_congr
      intro F
      by_cases h : γ.1 ∈ F.val.val <;> simp [contourFamilyEventMass, h]
    _ ≤ ∑' γ : {γ // γ ∈ S}, (z γ.1 : ENNReal) := by
      apply ENNReal.tsum_le_tsum
      intro γ
      rw [contourFamilyEventMass_present_eq π γ.1]
      exact contourOccurrenceMass_le_activity π γ.1

/- Statement — `contourFamilyEventMass_exists_le_sum`.

Verbatim Lean statement:

```lean
theorem contourFamilyEventMass_exists_le_sum {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Finset G.Carrier) :
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, γ ∈ F.val.val) ≤
      ∑' γ : {γ // γ ∈ S}, (z γ.1 : ENNReal)
```

- `π` is the hard-core gas law on allowed families `L`.
- `S` is the finite set of contour types whose occurrence is being tested.
- The conclusion bounds the probability mass of a nonempty occurrence event by its activity sum.
-/

/-- Deletion bounds the chance that at least one contour from a prescribed finite
class satisfying `P` occurs by the sum of its activities.  Taking `P γ` to mean
that `γ` fills a fixed cube and has mass above a cutoff gives the per-cube
large-contour estimate used with the filling budget (the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/
theorem contourFamilyEventMass_exists_property_le_sum {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Finset G.Carrier) (P : G.Carrier → Prop)
    [DecidablePred P] :
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, P γ ∧ γ ∈ F.val.val) ≤
      ∑' γ : {γ // γ ∈ S ∧ P γ}, (z γ.1 : ENNReal) := by
  let T := S.filter P
  let e : {γ // γ ∈ S ∧ P γ} ≃ {γ // γ ∈ T} :=
    { toFun := fun γ => ⟨γ.1, Finset.mem_filter.mpr ⟨γ.2.1, γ.2.2⟩⟩
      invFun := fun γ => ⟨γ.1, (Finset.mem_filter.mp γ.2).1,
        (Finset.mem_filter.mp γ.2).2⟩
      left_inv := by intro γ; apply Subtype.ext; rfl
      right_inv := by intro γ; apply Subtype.ext; rfl }
  have hevent :
      (fun F : GasAllowedFamily (G := G) L =>
        ∃ γ ∈ S, P γ ∧ γ ∈ F.val.val) =
      (fun F => ∃ γ ∈ T, γ ∈ F.val.val) := by
    funext F
    apply propext
    constructor
    · rintro ⟨γ, hγ, hP, hF⟩
      exact ⟨γ, Finset.mem_filter.mpr ⟨hγ, hP⟩, hF⟩
    · rintro ⟨γ, hγ, hF⟩
      exact ⟨γ, (Finset.mem_filter.mp hγ).1,
        (Finset.mem_filter.mp hγ).2, hF⟩
  calc
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, P γ ∧ γ ∈ F.val.val) ≤
        ∑' γ : {γ // γ ∈ T}, (z γ.1 : ENNReal) := by
      rw [hevent]
      exact contourFamilyEventMass_exists_le_sum π T
    _ = ∑' γ : {γ // γ ∈ S ∧ P γ}, (z γ.1 : ENNReal) := by
      exact e.symm.tsum_eq fun γ => (z γ.1 : ENNReal)
/- Statement — `contourFamilyEventMass_exists_property_le_sum`.

Verbatim Lean statement:

```lean
theorem contourFamilyEventMass_exists_property_le_sum {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (S : Finset G.Carrier) (P : G.Carrier → Prop)
    [DecidablePred P] :
    contourFamilyEventMass π (fun F => ∃ γ ∈ S, P γ ∧ γ ∈ F.val.val) ≤
      ∑' γ : {γ // γ ∈ S ∧ P γ}, (z γ.1 : ENNReal)
```

- `π` is the hard-core gas law on allowed families `L`.
- `S` is the finite collection and `P` selects the contours under consideration.
- The event is presence of at least one selected contour.
- The right side sums activities over exactly the subcollection satisfying `P`.
- Taking `P` to mean filling a fixed cube and exceeding a mass cutoff gives the deletion
  probability input for the simultaneous filling-tail estimate. -/

/-- The same deletion bound for a compatible prescribed family. -/
theorem contourCollectionOccurrenceMass_le_product {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (J : Finset G.Carrier) :
    contourCollectionOccurrenceMass π J ≤ ∏ γ ∈ J, (z γ : ENNReal) :=
  collectionDeletion π J

/- Statement — the imported `lem:deletion` occurrence bound.

Verbatim Lean statement:

```lean
theorem contourOccurrenceMass_le_activity {G : ContourGasCarrier}
    {z : G.Carrier → NNReal} {L : Set G.Carrier}
    (π : Law z L) (γ : G.Carrier) :
    contourCollectionOccurrenceMass π {γ} ≤ z γ
```

- The finite contour gas is `π : Law z L`.
- The prescribed contour is `γ`.
- The collection occurrence mass is defined as the normalized probability mass of samples
  containing the prescribed singleton.
- The activity bound follows directly from `ContourGas.collectionDeletion`, the deletion injection. -/

end TiltedIsing.Impl.Ising.ContourGas

end
