-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityCopy

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Descend a periodic spin field to its physical quotient without choosing a
preferred fundamental cell (the proof of Lemma 4.13 [`lem:sos-small-locality`]). -/
def sosPhysicalQuotientSpin (L : AddSubgroup Cube) (φ : Cube → Bool)
    (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x) : Cube ⧸ L → Bool :=
  Quotient.lift φ (by
    intro a b hab
    have he : (QuotientAddGroup.mk a : Cube ⧸ L) = QuotientAddGroup.mk b :=
      Quotient.sound hab
    have h := hφ b (a - b) (QuotientAddGroup.eq_iff_sub_mem.mp he)
    have hb : b + (a - b) = a := by abel
    rwa [hb] at h)

theorem sosPhysicalQuotientSpin_mk (L : AddSubgroup Cube) (φ : Cube → Bool)
    (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x) (x : Cube) :
    sosPhysicalQuotientSpin L φ hφ (QuotientAddGroup.mk x) = φ x := rfl

/-- The actual copying/lifting equivalence on spin configurations in a fixed
embedded physical patch, with any tests on its embedded neighborhood retained.
The source history constraints must still be shown to be such local tests;
this declaration makes no assertion about that separate step. -/
def sosSmallLocality_configurationEquiv
    (L : AddSubgroup Cube) (φ : Cube → Bool)
    (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x)
    (S T : Set Cube) (hST : S ⊆ T)
    (hπ : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ L) T)
    (test : (T → Bool) → Prop) :
    {σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ L)
      (sosPhysicalQuotientSpin L φ hφ) S // test (fun x : T => σ.1 x)} ≃
    {σ : LocalCopy.QuotientState (QuotientAddGroup.mk : Cube → Cube ⧸ L)
      (sosPhysicalQuotientSpin L φ hφ) S // test (fun x : T => σ.1 (QuotientAddGroup.mk x))} :=
  LocalCopy.restrictedEquiv _ _ _ hST hπ test

/-- The neighborhood projection hypothesis used above follows from the small-locality geometry, with the uniform slope cutoff and volume threshold
chosen before any patch or outer family. This retains the weaker source outer
footprint premise; it assumes nothing about the inner family. -/
theorem sosSmallLocality_physicalPatchEmbedding
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
      ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n : ℕ) →
        (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
      ∀ (φ : Cube → Bool) (P : PlanarSurfacePattern φ),
        planarPatternDiagonalDiameter P ≤ η * (n : ℕ) →
      ∀ A : Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)),
        PlanarOuterFamilySeparated A →
        (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support : Set Square)) ⊆ P.faces) →
        Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
          {x | InEnlargedPlanarPatternBox P 3 x} := by
  obtain ⟨η, hη, n₀, c, hc, hc₁, hlow, h⟩ := sosSmallLocality_chooseEta K hK
  refine ⟨η, hη, n₀, ?_⟩
  intro n Θ₁ Θ₂ hn hΘ φ P hP A hA hfoot
  exact (h n Θ₁ Θ₂ hn hΘ φ P hP A hA hfoot).2.1

end
end TiltedIsing.Impl.Sos
end

/-!
## Continuation helpers

Lean statement, verbatim:

```lean
theorem sosPhysicalQuotientSpin_mk (L: AddSubgroup Cube) (φ : Cube → Bool)
 (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x) (x: Cube):
 sosPhysicalQuotientSpin L φ hφ (QuotientAddGroup.mk x) = φ x := rfl

/-- The actual copying/lifting equivalence on spin configurations in a fixed
embedded physical patch, with any tests on its embedded neighborhood retained.
The source history constraints must still be shown to be such local tests;
this declaration makes no assertion about that separate step. -/
def sosSmallLocality_configurationEquiv
 (L: AddSubgroup Cube) (φ : Cube → Bool)
 (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x)
 (S T: Set Cube) (hST: S ⊆ T)
 (hπ : Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ L) T)
 (test: (T → Bool) → Prop):
 {σ : LocalCopy.LiftedState (QuotientAddGroup.mk: Cube → Cube ⧸ L)
 (sosPhysicalQuotientSpin L φ hφ) S // test (fun x: T => σ.1 x)} ≃
 {σ : LocalCopy.QuotientState (QuotientAddGroup.mk: Cube → Cube ⧸ L)
 (sosPhysicalQuotientSpin L φ hφ) S // test (fun x: T => σ.1 (QuotientAddGroup.mk x))} :=
 LocalCopy.restrictedEquiv _ _ _ hST hπ test

/-- The neighborhood projection hypothesis used above follows from the landed
small-locality geometry, with the uniform slope cutoff and volume threshold
chosen before any patch or outer family. This retains the weaker source outer
footprint premise; it assumes nothing about the inner family. -/
theorem sosSmallLocality_physicalPatchEmbedding
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
 ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n: ℕ) →
 (((Θ₁ : ℕ): ℝ) / (n: ℕ), ((Θ₂ : ℕ): ℝ) / (n: ℕ)) ∈ K →
 ∀ (φ : Cube → Bool) (P: PlanarSurfacePattern φ),
 planarPatternDiagonalDiameter P ≤ η * (n: ℕ) →
 ∀ A: Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)),
 PlanarOuterFamilySeparated A →
 (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support: Set Square)) ⊆ P.faces) →
 Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 {x | InEnlargedPlanarPatternBox P 3 x}
```

Lean statement, verbatim:

```lean
theorem sosSmallLocality_physicalPatchEmbedding
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∃ η : ℝ, 0 < η ∧ ∃ n₀ : ℕ,
 ∀ (n Θ₁ Θ₂ : ℕ+), n₀ ≤ (n: ℕ) →
 (((Θ₁ : ℕ): ℝ) / (n: ℕ), ((Θ₂ : ℕ): ℝ) / (n: ℕ)) ∈ K →
 ∀ (φ : Cube → Bool) (P: PlanarSurfacePattern φ),
 planarPatternDiagonalDiameter P ≤ η * (n: ℕ) →
 ∀ A: Finset (PlanarOuterModification (TiltedIsing.columnHeight φ)),
 PlanarOuterFamilySeparated A →
 (∀ a ∈ A, footprintPlaquettes φ (nbhd2 (a.support: Set Square)) ⊆ P.faces) →
 Set.InjOn (QuotientAddGroup.mk: Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
 {x | InEnlargedPlanarPatternBox P 3 x}
```

* Physical periods, the proof of Lemma 4.13 [`lem:sos-small-locality`]: `sosPhysicalQuotientSpin` descends the actual spin field using its physical periodicity. Its evaluation on every lifted cube is exactly the original field.
* Explicit equivalence: `sosSmallLocality_configurationEquiv` specializes `LocalCopy.restrictedEquiv` to `Cube ⧸ L`, with its copying/lifting maps and arbitrary neighborhood test retained.
* Uniform compact-slope regime, the proof of Lemma 4.13 [`lem:sos-small-locality`] and: `K,hK` are fixed first; `η,n₀` are chosen before the periods, reference, pattern and outer family.
* Outer hypotheses, Lemma 4.13 [`lem:sos-small-locality`]: `A` is separated and only its outer footprints are assumed to lie in `P`; no inner-family hypothesis is added.
* Embedding conclusion: the projection is injective on the full fixed enlargement of the lifted pattern box. This is the geometry needed by the copying equivalence.
* Scope: these are specializations of the configuration helpers and the proved choose-eta node, not new source-node claims.

-/

/-!
## Explicit equivalence definitions

```lean
def sosSmallLocality_configurationEquiv
    (L : AddSubgroup Cube) (φ : Cube → Bool)
    (hφ : ∀ x γ, γ ∈ L → φ (x + γ) = φ x)
    (S T : Set Cube) (hST : S ⊆ T)
    (hπ : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ L) T)
    (test : (T → Bool) → Prop) :
    {σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ L)
      (sosPhysicalQuotientSpin L φ hφ) S // test (fun x : T => σ.1 x)} ≃
    {σ : LocalCopy.QuotientState (QuotientAddGroup.mk : Cube → Cube ⧸ L)
      (sosPhysicalQuotientSpin L φ hφ) S // test (fun x : T => σ.1 (QuotientAddGroup.mk x))} :=
  LocalCopy.restrictedEquiv _ _ _ hST hπ test
```

These are the transparent maps used in the corresponding statements.
-/
