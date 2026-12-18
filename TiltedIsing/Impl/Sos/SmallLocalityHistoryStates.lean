-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.SmallLocalityFootprints

/-! # Copying the two successive sorting equations

See the proof of Lemma 4.13 [`lem:sos-small-locality`]. Both intermediate and final configurations are copied
relative to the original reference. This avoids assuming that an intermediate
planar modification is periodic. The target of the inner sorting equation
is copied together with the state.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Copying preserves an equation between two modified states, including the
inner equation whose target is the modified intermediate surface. -/
theorem sosSmallLocality_copy_sorting_pair_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1)
    (hsorted : tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) =
        (fun x => (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk x)) ↔
      tetris i σ.1 = τ.1 := by
  let g : Cube → Bool := fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)
  have hg : HasFiberEnds i g := sosSmallLocality_copy_hasFiberEnds n Θ₁ Θ₂ i
    f S V hSV hV σ hf hσ
  have hp (p : Square) (b : Cube) : tetris i g (b + physicalPeriods n Θ₁ Θ₂ p) =
      tetris i g b := by
    have hh := tetris_translate i g hg (physicalPeriods n Θ₁ Θ₂ p) b
    have he : (fun x => g (x + physicalPeriods n Θ₁ Θ₂ p)) = g :=
      funext (sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy _ f S σ).1 p)
    rw [he] at hh
    exact hh.symm
  have hinj := sosSmallLocality_cylinderEmbedding n Θ₁ Θ₂ i V hV
  constructor
  · intro h
    funext c
    by_cases hc : axisPlanePoint i c ∈ V
    · rw [← sosSmallLocality_copy_tetris n Θ₁ Θ₂ i f S V hSV hV σ c hc]
      exact (congrFun h c).trans (LocalCopy.copy_on_neighborhood _ f S hSV hinj τ hc)
    · have he : fiber i σ.1 c = fiber i (fun x => f (QuotientAddGroup.mk x)) c := by
        funext z
        apply σ.2
        intro hm
        exact hc (by simpa only [Set.mem_preimage, axisPlanePoint_setCubeCoord] using hSV hm)
      change sorted (fiber i σ.1 c) _ = _
      rw [he]
      exact (congrFun hsorted c).trans (τ.2 c (fun hm => hc (hSV hm))).symm
  · intro h
    funext c
    by_cases hc : ∃ v ∈ V,
        (QuotientAddGroup.mk v : AxisSquareTorus n Θ₁ Θ₂ i) =
          QuotientAddGroup.mk (axisPlanePoint i c)
    · obtain ⟨p, b, hb, rfl⟩ := sosSmallLocality_fiber_representative n Θ₁ Θ₂ i V c hc
      change tetris i g _ = _
      rw [hp, sosPhysicalPullback_periodic n Θ₁ Θ₂ (LocalCopy.copy _ f S τ).1 p b]
      rw [sosSmallLocality_copy_tetris n Θ₁ Θ₂ i f S V hSV hV σ b hb]
      exact (congrFun h b).trans
        (LocalCopy.copy_on_neighborhood _ f S hSV hinj τ hb).symm
    · have he := congrFun
        (sosSmallLocality_copy_fiber_outside n Θ₁ Θ₂ i f S V hSV τ c hc) (cubeCoord c i)
      have hev : (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk c) =
          f (QuotientAddGroup.mk c) := by
        fin_cases i <;> exact he
      rw [hev]
      change sorted (fiber i g c) _ = _
      rw [sosSmallLocality_copy_fiber_outside n Θ₁ Θ₂ i f S V hSV σ c hc]
      exact congrFun hsorted c

/-- Copy the two successive source sorting equations simultaneously. The
inner target is the actual copied intermediate surface. -/
theorem sosSmallLocality_copy_twoStepSorting_iff (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (H F : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (hf : ∀ i : Fin 3, HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hH : HasFiberEnds 0 H.1) (hF : HasFiberEnds 1 F.1)
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    (tetris 0 (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x)) =
        (fun x => f (QuotientAddGroup.mk x)) ∧
      tetris 1 (fun x => (LocalCopy.copy _ f S F).1 (QuotientAddGroup.mk x)) =
        (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x))) ↔
      (tetris 0 H.1 = (fun x => f (QuotientAddGroup.mk x)) ∧ tetris 1 F.1 = H.1) :=
  and_congr
    (sosSmallLocality_copy_sorting_iff n Θ₁ Θ₂ 0 f S (V 0) (hSV 0) (hV 0)
      H (hf 0) hH (hsorted 0))
    (sosSmallLocality_copy_sorting_pair_iff n Θ₁ Θ₂ 1 f S (V 1) (hSV 1) (hV 1)
      F H (hf 1) hF (hsorted 1))

end
end TiltedIsing.Impl.Sos
end

/-!
## Small-locality continuation helpers

### `sosSmallLocality_copy_sorting_pair_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_sorting_pair_iff (n Θ₁ Θ₂ : ℕ+) (i : Fin 3)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube) (V : Set Square)
    (hSV : S ⊆ axisPlanePoint i ⁻¹' V)
    (hV : Set.InjOn (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ i) V)
    (σ τ : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (hf : HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hσ : HasFiberEnds i σ.1)
    (hsorted : tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    tetris i (fun x => (LocalCopy.copy _ f S σ).1 (QuotientAddGroup.mk x)) =
        (fun x => (LocalCopy.copy _ f S τ).1 (QuotientAddGroup.mk x)) ↔
      tetris i σ.1 = τ.1
```

### `sosSmallLocality_copy_twoStepSorting_iff`

Lean statement, verbatim:

```lean
theorem sosSmallLocality_copy_twoStepSorting_iff (n Θ₁ Θ₂ : ℕ+)
    (f : Cube ⧸ physicalLattice n Θ₁ Θ₂ → Bool) (S : Set Cube)
    (V : Fin 2 → Set Square)
    (hSV : ∀ j : Fin 2, S ⊆ axisPlanePoint (j.castLT (by omega)) ⁻¹' V j)
    (hV : ∀ j : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (j.castLT (by omega))) (V j))
    (H F : LocalCopy.LiftedState
      (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) f S)
    (hf : ∀ i : Fin 3, HasFiberEnds i (fun x => f (QuotientAddGroup.mk x)))
    (hH : HasFiberEnds 0 H.1) (hF : HasFiberEnds 1 F.1)
    (hsorted : ∀ i : Fin 3, tetris i (fun x => f (QuotientAddGroup.mk x)) =
      (fun x => f (QuotientAddGroup.mk x))) :
    (tetris 0 (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x)) =
        (fun x => f (QuotientAddGroup.mk x)) ∧
      tetris 1 (fun x => (LocalCopy.copy _ f S F).1 (QuotientAddGroup.mk x)) =
        (fun x => (LocalCopy.copy _ f S H).1 (QuotientAddGroup.mk x))) ↔
      (tetris 0 H.1 = (fun x => f (QuotientAddGroup.mk x)) ∧ tetris 1 F.1 = H.1)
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
