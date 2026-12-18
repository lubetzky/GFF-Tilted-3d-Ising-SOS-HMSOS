-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalitySorting
public import TiltedIsing.Impl.Interface.HistoryFootprint

/-! # Oriented footprint tests under embedded copying

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. On the chosen sheet copying retains the actual oriented
face predicate and the complete dot-and-wall footprint, including both
endpoint incidences. The direction and occupied-side label are retained.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Both endpoint values determine an oriented face, so the actual face test
is unchanged in an embedded neighborhood. -/
theorem sosSmallLocality_copy_orientedFace
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (q : OrientedReferenceFace)
    (hq : q.1.1 ∈ T) (hq' : q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T) :
    q ∈ orientedReferenceFaces
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) ↔
      q ∈ orientedReferenceFaces σ.1 := by
  have he := LocalCopy.copy_on_neighborhood _ f S hST hT σ hq
  have he' := LocalCopy.copy_on_neighborhood _ f S hST hT σ hq'
  change (_ ≠ _ ∧ _ = _) ↔ (_ ≠ _ ∧ _ = _)
  dsimp only
  simp only [he, he']

/-- The actual axis footprint, on any transverse subwindow of an embedded
cylinder, agrees as a set of physical oriented faces. Complete walls and
both endpoint tests are preserved, not only the normal-axis dots. -/
theorem sosSmallLocality_copy_axisReferenceFootprint
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V N : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V) (hNV : N ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) N =
      axisReferenceFootprint i σ.1 N := by
  ext q
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  by_cases hq : axisPlanePoint i q.1.1 ∈ N
  · by_cases hq' : axisPlanePoint i (q.1.1 + TiltedIsing.unitVec q.1.2) ∈ N
    · rw [sosSmallLocality_copy_orientedFace n Θ₁ Θ₂ f S
        (axisPlanePoint i ⁻¹' V) hSV
        (sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV) σ q (hNV hq) (hNV hq')]
    · simp only [hq', and_false]
  · simp only [hq, false_and, and_false]

/-- Local disagreement energy on direction-labelled physical bonds is
unchanged by copying. This retains each bond separately when projected
endpoints or directions coincide in a quotient. -/
theorem sosSmallLocality_copy_bondCount
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (B : Finset Bond)
    (hB : ∀ b ∈ B, b.1 ∈ T ∧ b.1 + TiltedIsing.unitVec b.2 ∈ T) :
    (∑ b ∈ B, if IsReferencePlaquette
      (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) b
        then (1 : ℤ) else 0) =
      ∑ b ∈ B, if IsReferencePlaquette σ.1 b then (1 : ℤ) else 0 := by
  classical
  apply Finset.sum_congr rfl
  intro b hb
  have he := LocalCopy.copy_on_neighborhood _ f S hST hT σ (hB b hb).1
  have he' := LocalCopy.copy_on_neighborhood _ f S hST hT σ (hB b hb).2
  unfold IsReferencePlaquette
  dsimp only
  simp only [he, he']
  split_ifs <;> rfl

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosSmallLocality_copy_orientedFace`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_orientedFace
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (q : OrientedReferenceFace)
    (hq : q.1.1 ∈ T) (hq' : q.1.1 + TiltedIsing.unitVec q.1.2 ∈ T) :
    q ∈ orientedReferenceFaces
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) ↔
      q ∈ orientedReferenceFaces σ.1
```

### `sosSmallLocality_copy_axisReferenceFootprint`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_axisReferenceFootprint
    (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V N : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V) (hNV : N ⊆ V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    axisReferenceFootprint i
        (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) N =
      axisReferenceFootprint i σ.1 N
```

### `sosSmallLocality_copy_bondCount`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_bondCount
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) (B : Finset Bond)
    (hB : ∀ b ∈ B, b.1 ∈ T ∧ b.1 + TiltedIsing.unitVec b.2 ∈ T) :
    (∑ b ∈ B, if IsReferencePlaquette
      (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) b
        then (1 : ℤ) else 0) =
      ∑ b ∈ B, if IsReferencePlaquette σ.1 b then (1 : ℤ) else 0
```

Source correspondence for these helper declarations:

* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `n Θ₁ Θ₂` are the physical period data; `V`, `S`, `T`,
  their inclusions, injectivity and neighbor conditions describe an embedded
  sheet and its complete sorting cylinders. The uniform scale choice remains
  the proved `sosSmallLocality_chooseEta`; these helpers do not replace it.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `fiber`, `charge`, `HasFiberEnds` and `tetris` are the
  sorting definitions on their whole carriers. The copying map is
  `LocalCopy.copy`; its inverse is `LocalCopy.lift`. Every displayed equivalence
  is between these explicit maps, not a claim of equal cardinalities.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: retained coordinate monotonicities are `AntitoneIn`; both
  positive and negative boundary neighbors are included when this is needed.
* the proof of Lemma 4.13 [`lem:sos-small-locality`]: `axisDefectSupport`, `axisReferenceFootprint`,
  `orientedReferenceFaces` and `IsReferencePlaquette` are the actual predicates. Graph isomorphisms retain adjacency; direction and orientation
  labels of faces and bonds are kept. Local bond sums count their displayed
  physical bonds; no equality with a global energy is asserted here.
* Scope: these are proof ingredients, not the `#lift-bijection` node. The
  history-family indexing, carried-face union, witness closure/enlargement
  tests and global excess identification still require assembly. In particular
  `SosLocalHistorySpinConstraints` names only the two sorting equations and
  retained monotonicities, not the complete source history carrier.

-/
