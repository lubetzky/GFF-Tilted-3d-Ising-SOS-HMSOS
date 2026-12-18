-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryAdmissible
public import TiltedIsing.Impl.Lozenge.TorusSurface

/-! # Realization of finite planar patterns and surrounding local data

Finite patterns are realized in auxiliary sectors of arbitrarily
large size, with a prescribed finite set of local reference spins.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- Every finite planar pattern and every finite collection of local reference
spins have admissible periodic realizations in all sufficiently large
equal-slope sectors. The pattern's physical faces, including both endpoint
spins, are retained; the target sector is auxiliary. -/
theorem planarHistory_monotone_pattern_realization (σ : Cube → Bool) (hσ : Monotone3 σ)
    (P : Finset (HexVertex × HexVertex)) (hP : (P : Set _) ⊆ surfacePlaquetteImage σ)
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = σ c) ∧
        (P : Set _) ⊆ surfacePlaquetteImage ψ.1 := by
  classical
  have hp : ∀ e : ↥P, ∃ q : SurfacePlaquette σ,
      surfacePlaquetteEdge σ q = e.1 := fun e => hP e.2
  let face (e : ↥P) : SurfacePlaquette σ := Classical.choose (hp e)
  let endpoints : Finset Cube := Finset.univ.biUnion fun e : ↥P =>
    { (face e).1.1, (face e).1.1 + TiltedIsing.unitVec (face e).1.2 }
  obtain ⟨N₀, hN₀⟩ := planarHistory_monotone_realization σ hσ (W ∪ endpoints)
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨ψ, hm, he⟩ := hN₀ N hN
  refine ⟨ψ, hm, fun c hc => he c (Finset.mem_union_left _ hc), ?_⟩
  intro e heP
  let a : ↥P := ⟨e, heP⟩
  have h₀ : (face a).1.1 ∈ W ∪ endpoints := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩
  have h₁ : (face a).1.1 + TiltedIsing.unitVec (face a).1.2 ∈ W ∪ endpoints := by
    apply Finset.mem_union_right
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, by simp⟩
  have hf : IsSurfacePlaquette ψ.1 (face a).1.1 (face a).1.2 := by
    change ψ.1 (face a).1.1 = true ∧
      ψ.1 ((face a).1.1 + TiltedIsing.unitVec (face a).1.2) = false
    rw [he _ h₀, he _ h₁]
    exact (face a).2
  refine ⟨⟨(face a).1, hf⟩, ?_⟩
  exact Classical.choose_spec (hp a)

/-- The planar-reference form, with every requested local spin preserved. -/
theorem planarHistory_pattern_realization (φ : PlanarFootprintReference)
    (P : Finset (HexVertex × HexVertex)) (hP : (P : Set _) ⊆ φ.tiling)
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = φ.spin c) ∧
        (P : Set _) ⊆ surfacePlaquetteImage ψ.1 :=
  planarHistory_monotone_pattern_realization φ.spin φ.monotone P hP W

/-- Any planar matching, including one without positive orientation densities,
has arbitrarily large admissible realizations of each finite patch and its
local lifted reference data. No sorting-fiber ends are assumed. -/
theorem planarHistory_matching_realization (M : PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
    (P : Finset (HexVertex × HexVertex))
    (hP : (P : Set _) ⊆ Set.range (fun p : HexCoord => (blackVertex p, M.mate (blackVertex p))))
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = matchingSurface M c) ∧
        (P : Set _) ⊆ surfacePlaquetteImage ψ.1 := by
  apply planarHistory_monotone_pattern_realization (matchingSurface M)
    (matchingSurface_monotone M) P _ W
  rwa [matchingSurface_image]

end
end TiltedIsing.Impl.Sos
end

/-!
## Periodic realization 

```lean
theorem planarHistory_pattern_realization (φ : PlanarFootprintReference)
 (P: Finset (HexVertex × HexVertex)) (hP: (P: Set _) ⊆ φ.tiling)
 (W: Finset Cube):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ ψ : PeriodicTorusSurface N N N,
 IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = φ.spin c) ∧
 (P: Set _) ⊆ surfacePlaquetteImage ψ.1
```

* Planar extendability: `φ` and `hP` exhibit the given finite pattern in
 an actual planar reference. Connected patterns are included; the proof
 also applies to disconnected finite patterns.
* Surrounding local reference data: `W` is any finite cube set. It may
 contain all endpoints of any prescribed finite collection of face tests.
* Arbitrarily large auxiliary sectors: `∃ N₀, ∀ N ≥ N₀`; all three periods
 are `N`, and the positive slope pair is `(1,1)`.
* Admissibility: `ψ : PeriodicTorusSurface N N N` includes a constructed
 finite slab. `IsMonotoneSurface ψ.1` supplies the sorting orders.
* Exact preservation: `∀ c ∈ W` and the final pattern containment. The
 proof retains the same physical plaquettes, not just abstract edges.
* No physical-sector extension premise is imposed. No confinement or
 coefficient-comparison assertion is made by this realization theorem.
-/

/-!
## Arbitrary planar matching realization

```lean
theorem planarHistory_matching_realization (M: PeriodicHoneycombMatching (⊥ : AddSubgroup HexCoord))
 (P: Finset (HexVertex × HexVertex))
 (hP: (P: Set _) ⊆ Set.range (fun p: HexCoord => (blackVertex p, M.mate (blackVertex p))))
 (W: Finset Cube):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ ψ : PeriodicTorusSurface N N N,
 IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = matchingSurface M c) ∧
 (P: Set _) ⊆ surfacePlaquetteImage ψ.1
```

* The bottom period subgroup imposes no nonzero period on `M`; this is an
 arbitrary full-plane honeycomb matching on the orientation carrier.
* `hP` is precisely finite pattern containment in that matching.
* `W` specifies arbitrary finite local data in its integrated physical lift.
* No positive orientation-density or coordinate sorting-end hypothesis is
 imposed. `matchingSurface_monotone` supplies the input down-set law.
* `∃ N₀, ∀ N ≥ N₀` supplies arbitrarily large admissible auxiliary sectors.
* The target is the actual finite-slab reference carrier and all sorting
 orders are proved. The same physical faces and all requested spins agree.
* The result is local realization; projection injectivity and the full
 planar/periodic decorated-history equivalence are separate obligations.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistory_monotone_pattern_realization`

```lean
theorem planarHistory_monotone_pattern_realization (σ : Cube → Bool) (hσ : Monotone3 σ)
    (P : Finset (HexVertex × HexVertex)) (hP : (P : Set _) ⊆ surfacePlaquetteImage σ)
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ (∀ c ∈ W, ψ.1 c = σ c) ∧
        (P : Set _) ⊆ surfacePlaquetteImage ψ.1
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
