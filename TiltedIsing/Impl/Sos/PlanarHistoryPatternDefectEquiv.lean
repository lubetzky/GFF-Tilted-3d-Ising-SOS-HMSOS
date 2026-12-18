-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryDefectTransport

/-! # Reference-independent one-step candidates in a common planar pattern

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]. The local agreement used by whole-fiber copying
is derived from the footprint inclusion and the common oriented pattern.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- Full actual one-step candidates whose complete footprint lies in the
prescribed physical pattern. The footprint is not an added choice. -/
abbrev SosFinitePlanarPatternDefect (i : Fin 3) (τ : Cube → Bool)
    (P : Set OrientedReferenceFace) :=
  {d : SosFinitePlanarDefect i τ // axisReferenceFootprint i τ
    (nbhd2 (axisDefectSupport i d.1.1 τ)) ⊆ P}

/-- Equality of reference fibers on the whole footprint neighborhood
preserves every full oriented footprint face, including both wall endpoints. -/
theorem planarHistory_footprint_eq_of_localAgreement (i : Fin 3) (τ ρ : Cube → Bool)
    (D : Set Square) (he : ∀ c, axisPlanePoint i c ∈ nbhd2 D → τ c = ρ c) :
    axisReferenceFootprint i τ (nbhd2 D) = axisReferenceFootprint i ρ (nbhd2 D) := by
  ext q
  change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  constructor
  · rintro ⟨hq, h₀, h₁⟩
    refine ⟨?_, h₀, h₁⟩
    change τ q.1.1 ≠ τ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ τ q.1.1 = q.2 at hq
    change ρ q.1.1 ≠ ρ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ ρ q.1.1 = q.2
    rwa [← he _ h₀, ← he _ h₁]
  · rintro ⟨hq, h₀, h₁⟩
    refine ⟨?_, h₀, h₁⟩
    change ρ q.1.1 ≠ ρ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ ρ q.1.1 = q.2 at hq
    change τ q.1.1 ≠ τ (q.1.1 + TiltedIsing.unitVec q.1.2) ∧ τ q.1.1 = q.2
    rwa [he _ h₀, he _ h₁]

section References
variable (i : Fin 3) (τ ρ : Cube → Bool)
    (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
    (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
    (hvρ : AntitoneIn 2 ρ)
    (P : Set OrientedReferenceFace) (hPρ : P ⊆ orientedReferenceFaces ρ)

/-- Transport a candidate in a common pattern. All local reference
agreement is proved from its actual footprint, rather than assumed. -/
def planarHistory_patternDefectMap (d : SosFinitePlanarPatternDefect i τ P) :
    SosFinitePlanarPatternDefect i ρ P := by
  have he := planarHistory_referenceEq_of_commonFootprint i τ ρ hτ hρ heτ heρ
    (nbhd2 (axisDefectSupport i d.1.1.1 τ)) (d.2.trans hPρ)
  let e := planarHistory_rebaseDefect_of_localAgreement i τ ρ d.1
    (tetris_eq_self_of_antitone i ρ heρ hρ) hvρ he
  refine ⟨e, ?_⟩
  have hs := planarHistory_rebaseDefect_support i τ ρ d.1
    (tetris_eq_self_of_antitone i ρ heρ hρ) hvρ he
  change axisReferenceFootprint i ρ (nbhd2 (axisDefectSupport i e.1.1 ρ)) ⊆ P
  rw [hs, ← planarHistory_footprint_eq_of_localAgreement i τ ρ _ he]
  exact d.2

/-- Pattern transport keeps the same actual supported sorting fibers. -/
theorem planarHistory_patternDefectMap_support (d : SosFinitePlanarPatternDefect i τ P) :
    axisDefectSupport i (planarHistory_patternDefectMap i τ ρ hτ hρ heτ heρ hvρ P hPρ d).1.1.1 ρ =
      axisDefectSupport i d.1.1.1 τ := by
  exact planarHistory_rebaseDefect_support i τ ρ d.1
    (tetris_eq_self_of_antitone i ρ heρ hρ) hvρ
    (planarHistory_referenceEq_of_commonFootprint i τ ρ hτ hρ heτ heρ _ (d.2.trans hPρ))

end References

/-- The two whole-fiber copying operations are inverse on actual candidates
in a common physical pattern. -/
theorem planarHistory_patternDefectMap_roundtrip
    (i : Fin 3) (τ ρ : Cube → Bool)
    (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
    (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
    (hvτ : AntitoneIn 2 τ) (hvρ : AntitoneIn 2 ρ)
    (P : Set OrientedReferenceFace)
    (hPτ : P ⊆ orientedReferenceFaces τ) (hPρ : P ⊆ orientedReferenceFaces ρ)
    (d : SosFinitePlanarPatternDefect i τ P) :
    planarHistory_patternDefectMap i ρ τ hρ hτ heρ heτ hvτ P hPτ
      (planarHistory_patternDefectMap i τ ρ hτ hρ heτ heρ hvρ P hPρ d) = d := by
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply planarHistory_rebaseSpin_roundtrip
  intro c hc
  exact planarHistory_referenceEq_of_commonFootprint i τ ρ hτ hρ heτ heρ _ (d.2.trans hPρ) c
    (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- Reference independence on the actual one-step candidate carrier.
Both references contain the same physical pattern, with no fixed periods. -/
def planarHistory_patternDefectEquiv
    (i : Fin 3) (τ ρ : Cube → Bool)
    (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
    (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
    (hvτ : AntitoneIn 2 τ) (hvρ : AntitoneIn 2 ρ)
    (P : Set OrientedReferenceFace)
    (hPτ : P ⊆ orientedReferenceFaces τ) (hPρ : P ⊆ orientedReferenceFaces ρ) :
    SosFinitePlanarPatternDefect i τ P ≃ SosFinitePlanarPatternDefect i ρ P where
  toFun := planarHistory_patternDefectMap i τ ρ hτ hρ heτ heρ hvρ P hPρ
  invFun := planarHistory_patternDefectMap i ρ τ hρ hτ heρ heτ hvτ P hPτ
  left_inv := planarHistory_patternDefectMap_roundtrip i τ ρ hτ hρ heτ heρ hvτ hvρ P hPτ hPρ
  right_inv := planarHistory_patternDefectMap_roundtrip i ρ τ hρ hτ heρ heτ hvρ hvτ P hPρ hPτ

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

### `SosFinitePlanarPatternDefect`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
abbrev SosFinitePlanarPatternDefect (i: Fin 3) (τ : Cube → Bool)
 (P: Set OrientedReferenceFace)
```

### `planarHistory_footprint_eq_of_localAgreement`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_footprint_eq_of_localAgreement (i: Fin 3) (τ ρ : Cube → Bool)
 (D: Set Square) (he: ∀ c, axisPlanePoint i c ∈ nbhd2 D → τ c = ρ c):
 axisReferenceFootprint i τ (nbhd2 D) = axisReferenceFootprint i ρ (nbhd2 D)
```

### `planarHistory_patternDefectMap`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_patternDefectMap (d: SosFinitePlanarPatternDefect i τ P):
 SosFinitePlanarPatternDefect i ρ P
```

### `planarHistory_patternDefectMap_support`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_patternDefectMap_support (d: SosFinitePlanarPatternDefect i τ P):
 axisDefectSupport i (planarHistory_patternDefectMap i τ ρ hτ hρ heτ heρ hvρ P hPρ d).1.1.1 ρ =
 axisDefectSupport i d.1.1.1 τ
```

### `planarHistory_patternDefectMap_roundtrip`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_patternDefectMap_roundtrip
 (i: Fin 3) (τ ρ : Cube → Bool)
 (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
 (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
 (hvτ : AntitoneIn 2 τ) (hvρ : AntitoneIn 2 ρ)
 (P: Set OrientedReferenceFace)
 (hPτ : P ⊆ orientedReferenceFaces τ) (hPρ : P ⊆ orientedReferenceFaces ρ)
 (d: SosFinitePlanarPatternDefect i τ P):
 planarHistory_patternDefectMap i ρ τ hρ hτ heρ heτ hvτ P hPτ
 (planarHistory_patternDefectMap i τ ρ hτ hρ heτ heρ hvρ P hPρ d) = d
```

### `planarHistory_patternDefectEquiv`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_patternDefectEquiv
 (i: Fin 3) (τ ρ : Cube → Bool)
 (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
 (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
 (hvτ : AntitoneIn 2 τ) (hvρ : AntitoneIn 2 ρ)
 (P: Set OrientedReferenceFace)
 (hPτ : P ⊆ orientedReferenceFaces τ) (hPρ : P ⊆ orientedReferenceFaces ρ):
 SosFinitePlanarPatternDefect i τ P ≃ SosFinitePlanarPatternDefect i ρ P
```

-/
