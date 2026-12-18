-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityHistoryStates

/-! # Explicit equivalence retaining the history spin constraints

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. The two raw configurations of a history are copied
simultaneously. Sorting equations and all retained coordinate orders are
actual constraints, rather than an unspecified neighborhood predicate.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A finite physical modification preserves all prescribed fiber ends. -/
theorem sosSmallLocality_finiteChange_hasFiberEnds
    (φ σ : Cube → Bool) (S : Set Cube) (hS : S.Finite)
    (hσ : ∀ x, x ∉ S → σ x = φ x) (i : Fin 3) (hφ : HasFiberEnds i φ) :
    HasFiberEnds i σ := by
  obtain ⟨l, hl⟩ := (hS.image (fun c => cubeCoord c i)).bddBelow
  obtain ⟨r, hr⟩ := (hS.image (fun c => cubeCoord c i)).bddAbove
  intro c
  obtain ⟨⟨L, hL⟩, ⟨R, hR⟩⟩ := hφ c
  have hcoord (z : ℤ) : cubeCoord (setCubeCoord c i z) i = z := by
    fin_cases i <;> rfl
  have hout (z : ℤ) (hz : z < l ∨ r < z) : setCubeCoord c i z ∉ S := by
    intro hm
    have hlo := hl ⟨setCubeCoord c i z, hm, hcoord z⟩
    have hhi := hr ⟨setCubeCoord c i z, hm, hcoord z⟩
    omega
  refine ⟨⟨min L l, ?_⟩, ⟨max R (r + 1), ?_⟩⟩
  · intro z hz
    exact (hσ _ (hout z (Or.inl (lt_of_lt_of_le hz (min_le_right _ _))))).trans
      (hL z (lt_of_lt_of_le hz (min_le_left _ _)))
  · intro z hz
    exact (hσ _ (hout z (Or.inr (by have := le_max_right R (r + 1); omega)))).trans
      (hR z (le_trans (le_max_left _ _) hz))

/-- Physical-coordinate monotonicity is the quotient directional inequality,
including all quotient sites. -/
theorem sosSmallLocality_pullback_antitone_iff (n Θ₁ Θ₂ : ℕ+)
    (g : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (j : Fin 3) :
    AntitoneIn j (fun c => g (QuotientAddGroup.mk c)) ↔
      ∀ y, g (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ g y := by
  have he (c : Cube) : stepCube c j = c + TiltedIsing.unitVec j := by
    fin_cases j <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  constructor
  · intro h y
    induction y using Quotient.inductionOn with
    | h c =>
      have hh := h c
      simpa only [he, QuotientAddGroup.mk_add] using hh
  · intro h c
    simpa only [he, QuotientAddGroup.mk_add] using h (QuotientAddGroup.mk c)

/-- Each retained coordinate order is equivalent before and after copying;
the boundary hypotheses include both neighbors of every modified cube. -/
theorem sosSmallLocality_copy_antitone_iff
    (n Θ₁ Θ₂ : ℕ+) (j : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    AntitoneIn j (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) ↔
      AntitoneIn j σ.1 := by
  have he (c : Cube) : stepCube c j = c + TiltedIsing.unitVec j := by
    fin_cases j <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  rw [sosSmallLocality_pullback_antitone_iff]
  constructor
  · intro h
    have hh := LocalCopy.lift_direction_antitone
      (QuotientAddGroup.mk' (physicalLattice n Θ₁ Θ₂))
      f S T hST hT (TiltedIsing.unitVec j) hnb hf (LocalCopy.copy _ f S σ) h
    have hinv := (LocalCopy.equiv _ f S (hT.mono hST)).symm_apply_apply σ
    change LocalCopy.lift (QuotientAddGroup.mk' (physicalLattice n Θ₁ Θ₂)) f S
      (LocalCopy.copy (QuotientAddGroup.mk' (physicalLattice n Θ₁ Θ₂)) f S σ) = σ at hinv
    rw [hinv] at hh
    intro c
    rw [he]
    exact hh c
  · intro h
    apply LocalCopy.copy_direction_antitone
      (QuotientAddGroup.mk' (physicalLattice n Θ₁ Θ₂))
      f S T hST hT (TiltedIsing.unitVec j) hnb hf σ
    intro c
    simpa only [he] using h c

/-- The spin constraints of the two-step SOS history: the actual successive
sorting equations and every retained coordinate monotonicity. The family
indexing and footprint/witness constraints are separate from this predicate. -/
def SosLocalHistorySpinConstraints (φ H F : Cube → Bool) : Prop :=
  tetris 0 H = φ ∧ tetris 1 F = H ∧
    AntitoneIn 1 H ∧ AntitoneIn 2 H ∧ AntitoneIn 2 F

/-- The complete two-step spin constraint is preserved under the explicit
copying maps. No unspecified local test is used in this assertion. -/
theorem sosSmallLocality_copy_historySpinConstraints_iff
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ j : Fin 3, ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (hends : ∀ j : Fin 3, HasFiberEnds j (fun x => f (QuotientAddGroup.mk x)))
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x)))
    (H F : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x))
        (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x))
        (fun x => (LocalCopy.copy _ f S F).1 (QuotientAddGroup.mk x)) ↔
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x)) H.1 F.1 := by
  have hHe := sosSmallLocality_finiteChange_hasFiberEnds _ H.1 S hS H.2 0 (hends 0)
  have hFe := sosSmallLocality_finiteChange_hasFiberEnds _ F.1 S hS F.2 1 (hends 1)
  have hsort := sosSmallLocality_copy_twoStepSorting_iff n Θ₁ Θ₂ f S V hSV hV
    H F hends hHe hFe hsorted
  have hH1 := sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 1 f S T hST hT (hnb 1) (hf 1) H
  have hH2 := sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 2 f S T hST hT (hnb 2) (hf 2) H
  have hF2 := sosSmallLocality_copy_antitone_iff n Θ₁ Θ₂ 2 f S T hST hT (hnb 2) (hf 2) F
  unfold SosLocalHistorySpinConstraints
  simpa only [and_assoc] using and_congr hsort (and_congr hH1 (and_congr hH2 hF2))

/-- The explicit copying/lifting equivalence for the two successive sorting
equations and retained monotonicities. It acts on both physical configurations;
this is the spin-state portion of the history correspondence. -/
def sosSmallLocality_historySpinEquiv
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ j : Fin 3, ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (hends : ∀ j : Fin 3, HasFiberEnds j (fun x => f (QuotientAddGroup.mk x)))
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x)))
 :
    {p : LocalCopy.LiftedState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S ×
      LocalCopy.LiftedState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S //
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x)) p.1.1 p.2.1} ≃
    {p : LocalCopy.QuotientState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S ×
      LocalCopy.QuotientState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S //
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x))
        (fun x => p.1.1 (QuotientAddGroup.mk x))
        (fun x => p.2.1 (QuotientAddGroup.mk x))} :=
  let e := LocalCopy.equiv
    (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S (hT.mono hST)
  (e.prodCongr e).subtypeEquiv (fun p =>
    (sosSmallLocality_copy_historySpinConstraints_iff n Θ₁ Θ₂ f S T hS hST hT
      V hSV hV hnb hf hends hsorted p.1 p.2).symm)

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosSmallLocality_finiteChange_hasFiberEnds`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_finiteChange_hasFiberEnds
    (φ σ : Cube → Bool) (S : Set Cube) (hS : S.Finite)
    (hσ : ∀ x, x ∉ S → σ x = φ x) (i : Fin 3) (hφ : HasFiberEnds i φ) :
    HasFiberEnds i σ
```

### `sosSmallLocality_pullback_antitone_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_pullback_antitone_iff (n Θ₁ Θ₂ : ℕ+)
    (g : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (j : Fin 3) :
    AntitoneIn j (fun c => g (QuotientAddGroup.mk c)) ↔
      ∀ y, g (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ g y
```

### `sosSmallLocality_copy_antitone_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_antitone_iff
    (n Θ₁ Θ₂ : ℕ+) (j : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (hnb : ∀ c ∈ S, c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (σ : LocalCopy.LiftedState (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂)
      f S) :
    AntitoneIn j (fun c => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk c)) ↔
      AntitoneIn j σ.1
```

### `SosLocalHistorySpinConstraints`

Lean statement, verbatim:

```lean
def SosLocalHistorySpinConstraints (φ H F : Cube → Bool) : Prop
```

### `sosSmallLocality_copy_historySpinConstraints_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_historySpinConstraints_iff
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ j : Fin 3, ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (hends : ∀ j : Fin 3, HasFiberEnds j (fun x => f (QuotientAddGroup.mk x)))
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x)))
    (H F : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S) :
    SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x))
        (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x))
        (fun x => (LocalCopy.copy _ f S F).1 (QuotientAddGroup.mk x)) ↔
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x)) H.1 F.1
```

### `sosSmallLocality_historySpinEquiv`

Lean statement, verbatim:

```lean
def sosSmallLocality_historySpinEquiv
    (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S T : Set Cube)
    (hS : S.Finite) (hST : S ⊆ T)
    (hT : Set.InjOn (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) T)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (hnb : ∀ j : Fin 3, ∀ c ∈ S,
      c + TiltedIsing.unitVec j ∈ T ∧ c - TiltedIsing.unitVec j ∈ T)
    (hf : ∀ j : Fin 3, ∀ y, f (y + QuotientAddGroup.mk (TiltedIsing.unitVec j)) ≤ f y)
    (hends : ∀ j : Fin 3, HasFiberEnds j (fun x => f (QuotientAddGroup.mk x)))
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x)))
 :
    {p : LocalCopy.LiftedState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S ×
      LocalCopy.LiftedState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S //
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x)) p.1.1 p.2.1} ≃
    {p : LocalCopy.QuotientState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S ×
      LocalCopy.QuotientState
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S //
      SosLocalHistorySpinConstraints (fun x => f (QuotientAddGroup.mk x))
        (fun x => p.1.1 (QuotientAddGroup.mk x))
        (fun x => p.2.1 (QuotientAddGroup.mk x))}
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
