-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceTransport

/-! # Transport of actual finite planar one-step candidates

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The transport is on full
spin fields and retains the exact changed cubes and isolated energy.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A locally compatible new reference gives an actual finite candidate,
with unchanged support and source constraints. This helper does not add
a local-agreement premise to any source node. -/
def planarHistory_rebaseDefect_of_localAgreement (i : Fin 3) (τ ρ : Cube → Bool)
    (d : SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c) :
    SosFinitePlanarDefect i ρ := by
  have hsup : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i d.1.1 τ → τ c = ρ c := by
    intro c hc
    exact hloc c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))
  refine ⟨⟨planarHistory_rebaseSpin i d.1.1 τ ρ, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [planarHistory_rebaseSpin_changes i d.1.1 τ ρ hsup]
    exact d.1.2
  · exact planarHistory_rebaseSpin_tetris i d.1.1 τ ρ d.2.1 hρ hsup
  · exact planarHistory_rebaseSpin_antitone i 2 d.1.1 τ ρ d.2.2.1 hvρ hloc
  · rw [planarHistory_rebaseSpin_support i d.1.1 τ ρ hsup]
    exact d.2.2.2.1
  · rw [planarHistory_rebaseSpin_support i d.1.1 τ ρ hsup]
    exact d.2.2.2.2

/-- Exact support preservation for the actual finite candidate transport. -/
theorem planarHistory_rebaseDefect_support (i : Fin 3) (τ ρ : Cube → Bool)
    (d : SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c) :
    axisDefectSupport i (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 ρ =
      axisDefectSupport i d.1.1 τ := by
  apply planarHistory_rebaseSpin_support
  intro c hc
  exact hloc c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

/-- The actual isolated physical excess is preserved, bond by bond, rather
than only after summing all defects in the patched intermediate. -/
theorem planarHistory_rebaseDefect_excess (i : Fin 3) (τ ρ : Cube → Bool)
    (d : SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c) :
    (∑' b : Bond, sosLocalityBondWeight
      (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 ρ b : ℤ) =
    ∑' b : Bond, sosLocalityBondWeight d.1.1 τ b := by
  apply tsum_congr
  exact planarHistory_rebaseSpin_bondWeight i d.1.1 τ ρ hloc

/-- The decoded physical spin change is unchanged at every cube. -/
theorem planarHistory_rebaseDefect_changes (i : Fin 3) (τ ρ : Cube → Bool)
    (d : SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c) :
    {c | (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 c ≠ ρ c} =
      {c | d.1.1 c ≠ τ c} := by
  apply planarHistory_rebaseSpin_changes
  intro c hc
  exact hloc c (mem_nbhd2_of_sqStarDist_le hc (by simp [sqStarDist_eq_supDist]))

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

### `planarHistory_rebaseDefect_of_localAgreement`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_rebaseDefect_of_localAgreement (i: Fin 3) (τ ρ : Cube → Bool)
 (d: SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c):
 SosFinitePlanarDefect i ρ
```

### `planarHistory_rebaseDefect_support`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseDefect_support (i: Fin 3) (τ ρ : Cube → Bool)
 (d: SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c):
 axisDefectSupport i (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 ρ =
 axisDefectSupport i d.1.1 τ
```

### `planarHistory_rebaseDefect_excess`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseDefect_excess (i: Fin 3) (τ ρ : Cube → Bool)
 (d: SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c):
 (∑' b: Bond, sosLocalityBondWeight
 (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 ρ b: ℤ) =
 ∑' b: Bond, sosLocalityBondWeight d.1.1 τ b
```

### `planarHistory_rebaseDefect_changes`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseDefect_changes (i: Fin 3) (τ ρ : Cube → Bool)
 (d: SosFinitePlanarDefect i τ) (hρ : tetris i ρ = ρ) (hvρ : AntitoneIn 2 ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i d.1.1 τ) → τ c = ρ c):
 {c | (planarHistory_rebaseDefect_of_localAgreement i τ ρ d hρ hvρ hloc).1.1 c ≠ ρ c} =
 {c | d.1.1 c ≠ τ c}
```

-/
