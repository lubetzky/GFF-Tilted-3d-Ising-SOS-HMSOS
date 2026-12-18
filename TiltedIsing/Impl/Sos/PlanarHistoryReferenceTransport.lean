-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicCarrier
public import TiltedIsing.Impl.Interface.IsolatedInnerReference

/-! # Whole-fiber reference transport for finite planar candidates

Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. Common normal dots determine
entire reference fibers. The exterior reference is replaced only off the
actual support, retaining all decoded spin changes on supported fibers.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section

/-- A common full footprint determines the complete reference sorting
fibers, including all heights beyond any chosen modification window. -/
theorem planarHistory_referenceEq_of_commonFootprint
    (i : Fin 3) (τ ρ : Cube → Bool)
    (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
    (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
    (N : Set Square) (hN : axisReferenceFootprint i τ N ⊆ orientedReferenceFaces ρ) :
    ∀ c, axisPlanePoint i c ∈ N → τ c = ρ c := by
  let a : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber i τ v)
  let b : Square → ℤ := fun v => charge (axisDefectSupport.axisFiber i ρ v)
  have ha : AxisHeightGraph i τ a := axisHeightGraph_of_antitone i τ hτ heτ
  have hb : AxisHeightGraph i ρ b := axisHeightGraph_of_antitone i ρ hρ heρ
  intro c hc
  let v := axisPlanePoint i c
  have hd : axisColumnDot i v (a v) ∈ orientedReferenceFaces ρ :=
    hN (axisColumnDot_mem i τ a ha N v hc)
  have he : a v = b v := (axisColumnDot_mem_iff i ρ b hb v (a v)).mp hd
  have hc' : axisColumnCube i v (cubeCoord c i) = c := by
    fin_cases i <;> rfl
  calc
    τ c = τ (axisColumnCube i v (cubeCoord c i)) := by rw [hc']
    _ = decide (cubeCoord c i < a v) := ha _ _
    _ = decide (cubeCoord c i < b v) := by rw [he]
    _ = ρ (axisColumnCube i v (cubeCoord c i)) := (hb _ _).symm
    _ = ρ c := by rw [hc']

/-- A configuration uses its reference on every fiber outside its actual
support. This statement does not require any periodicity. -/
theorem planarHistory_eq_off_support (i : Fin 3) (σ τ : Cube → Bool) (c : Cube)
    (hc : axisPlanePoint i c ∉ axisDefectSupport i σ τ) : σ c = τ c := by
  by_contra hn
  apply hc
  rw [axisDefectSupport_eq_changedCube_image]
  exact ⟨c, hn, rfl⟩

/-- Replace the exterior reference while copying complete actual sorting
fibers on the support, rather than truncating their spin sequences. -/
def planarHistory_rebaseSpin (i : Fin 3) (σ τ ρ : Cube → Bool) : Cube → Bool :=
  fun c => if axisPlanePoint i c ∈ axisDefectSupport i σ τ then σ c else ρ c

/-- Reference agreement on supported fibers preserves the exact decoded
set of changed cubes, not just its projection or cardinality. -/
theorem planarHistory_rebaseSpin_changes (i : Fin 3) (σ τ ρ : Cube → Bool)
    (hloc : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c) :
    {c | planarHistory_rebaseSpin i σ τ ρ c ≠ ρ c} = {c | σ c ≠ τ c} := by
  ext c
  by_cases hc : axisPlanePoint i c ∈ axisDefectSupport i σ τ
  · simp only [planarHistory_rebaseSpin, hc, ite_true, Set.mem_ofPred_eq, ← hloc c hc]
  · simp only [planarHistory_rebaseSpin, hc, ite_false, Set.mem_ofPred_eq,
      planarHistory_eq_off_support i σ τ c hc, ne_eq, not_true_eq_false]

/-- The actual support is unchanged by reference replacement. -/
theorem planarHistory_rebaseSpin_support (i : Fin 3) (σ τ ρ : Cube → Bool)
    (hloc : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c) :
    axisDefectSupport i (planarHistory_rebaseSpin i σ τ ρ) ρ = axisDefectSupport i σ τ := by
  rw [axisDefectSupport_eq_changedCube_image, planarHistory_rebaseSpin_changes i σ τ ρ hloc,
    ← axisDefectSupport_eq_changedCube_image]

/-- Sorting a rebased finite candidate gives the new reference, on all
fibers. The source sorting equation is retained without a height cutoff. -/
theorem planarHistory_rebaseSpin_tetris (i : Fin 3) (σ τ ρ : Cube → Bool)
    (hs : tetris i σ = τ) (hr : tetris i ρ = ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c) :
    tetris i (planarHistory_rebaseSpin i σ τ ρ) = ρ := by
  funext c
  by_cases hc : axisPlanePoint i c ∈ axisDefectSupport i σ τ
  · have hf : fiber i (planarHistory_rebaseSpin i σ τ ρ) c = fiber i σ c := by
      funext z
      simp only [fiber, planarHistory_rebaseSpin, axisPlanePoint_setCubeCoord, hc, ite_true]
    change sorted (fiber i _ c) (cubeCoord c i) = _
    rw [hf]
    exact (congrFun hs c).trans (hloc c hc)
  · have hf : fiber i (planarHistory_rebaseSpin i σ τ ρ) c = fiber i ρ c := by
      funext z
      simp only [fiber, planarHistory_rebaseSpin, axisPlanePoint_setCubeCoord, hc, ite_false]
    change sorted (fiber i _ c) (cubeCoord c i) = _
    rw [hf]
    exact congrFun hr c

/-- Replacing the reference back recovers the original full spin field. -/
theorem planarHistory_rebaseSpin_roundtrip (i : Fin 3) (σ τ ρ : Cube → Bool)
    (hloc : ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c) :
    planarHistory_rebaseSpin i (planarHistory_rebaseSpin i σ τ ρ) ρ τ = σ := by
  funext c
  change (if axisPlanePoint i c ∈ axisDefectSupport i (planarHistory_rebaseSpin i σ τ ρ) ρ then
    planarHistory_rebaseSpin i σ τ ρ c else τ c) = σ c
  rw [planarHistory_rebaseSpin_support i σ τ ρ hloc]
  by_cases hc : axisPlanePoint i c ∈ axisDefectSupport i σ τ
  · simp only [hc, ite_true, planarHistory_rebaseSpin]
  · simp only [hc, ite_false]
    exact (planarHistory_eq_off_support i σ τ c hc).symm

/-- Both endpoints of a physical bond meeting a support lie in its full
radius-two transverse neighborhood. All direction labels are retained. -/
theorem planarHistory_bond_neighborhood (i : Fin 3) (D : Set Square) (b : Bond)
    (hb : axisPlanePoint i b.1 ∈ D ∨ axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ D) :
    axisPlanePoint i b.1 ∈ nbhd2 D ∧
      axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 D := by
  have hr := axisBondColumns_related i b
  have hdist {x y : Square} (he : x = y ∨ SqStarAdj x y) : sqStarDist x y ≤ 2 := by
    rcases he with rfl | ha
    · simp [sqStarDist_eq_supDist]
    · rw [sqStarDist_eq_supDist, ha.2]
      decide
  have hself (x : Square) : sqStarDist x x ≤ 2 := by simp [sqStarDist_eq_supDist]
  rcases hb with hb | hb
  · exact ⟨mem_nbhd2_of_sqStarDist_le hb (hself _),
      mem_nbhd2_of_sqStarDist_le hb (hdist (hr.imp Eq.symm (fun h => sqStarGraph.adj_symm h)))⟩
  · exact ⟨mem_nbhd2_of_sqStarDist_le hb (hdist hr),
      mem_nbhd2_of_sqStarDist_le hb (hself _)⟩

/-- Every retained coordinate order is preserved by whole-fiber copying
when the two stage references agree on the actual support neighborhood. -/
theorem planarHistory_rebaseSpin_antitone (i j : Fin 3) (σ τ ρ : Cube → Bool)
    (hσ : AntitoneIn j σ) (hρ : AntitoneIn j ρ)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c) :
    AntitoneIn j (planarHistory_rebaseSpin i σ τ ρ) := by
  intro c
  have hs : stepCube c j = c + TiltedIsing.unitVec j := by
    fin_cases j <;> ext <;> simp [stepCube, setCubeCoord, cubeCoord, TiltedIsing.unitVec]
  by_cases hc : axisPlanePoint i c ∈ axisDefectSupport i σ τ
  · by_cases hd : axisPlanePoint i (stepCube c j) ∈ axisDefectSupport i σ τ
    · simpa only [planarHistory_rebaseSpin, hc, hd, ite_true] using hσ c
    · have hn := planarHistory_bond_neighborhood i (axisDefectSupport i σ τ) (c,j) (Or.inl hc)
      have he := hloc (stepCube c j) (hs ▸ hn.2)
      have hf := planarHistory_eq_off_support i σ τ (stepCube c j) hd
      simpa only [planarHistory_rebaseSpin, hc, hd, ite_true, ite_false, ← he, ← hf] using hσ c
  · by_cases hd : axisPlanePoint i (stepCube c j) ∈ axisDefectSupport i σ τ
    · have hn := planarHistory_bond_neighborhood i (axisDefectSupport i σ τ) (c,j)
        (Or.inr (hs ▸ hd))
      have he := hloc c hn.1
      have hf := planarHistory_eq_off_support i σ τ c hc
      simpa only [planarHistory_rebaseSpin, hc, hd, ite_true, ite_false, ← he, ← hf] using hσ c
    · simpa only [planarHistory_rebaseSpin, hc, hd, ite_true, ite_false] using hρ c

/-- Replacing the exterior preserves every relative bond weight, hence
both isolated physical excesses, whenever the references agree locally. -/
theorem planarHistory_rebaseSpin_bondWeight (i : Fin 3) (σ τ ρ : Cube → Bool)
    (hloc : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c)
    (b : Bond) :
    sosLocalityBondWeight (planarHistory_rebaseSpin i σ τ ρ) ρ b =
      sosLocalityBondWeight σ τ b := by
  by_cases hc : axisPlanePoint i b.1 ∈ axisDefectSupport i σ τ
  · have hn := planarHistory_bond_neighborhood i (axisDefectSupport i σ τ) b (Or.inl hc)
    have he₀ := hloc b.1 hn.1
    have he₁ := hloc (b.1 + TiltedIsing.unitVec b.2) hn.2
    have hcfg : ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) →
        planarHistory_rebaseSpin i σ τ ρ c = σ c := by
      intro c hc
      by_cases hd : axisPlanePoint i c ∈ axisDefectSupport i σ τ
      · exact if_pos hd
      · exact (if_neg hd).trans ((hloc c hc).symm.trans (planarHistory_eq_off_support i σ τ c hd).symm)
    simp only [sosLocalityBondWeight, hcfg _ hn.1, hcfg _ hn.2, ← he₀, ← he₁]
  · by_cases hd : axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ axisDefectSupport i σ τ
    · have hn := planarHistory_bond_neighborhood i (axisDefectSupport i σ τ) b (Or.inr hd)
      have he₀ := hloc b.1 hn.1
      have he₁ := hloc (b.1 + TiltedIsing.unitVec b.2) hn.2
      have hf := planarHistory_eq_off_support i σ τ b.1 hc
      simp only [sosLocalityBondWeight, planarHistory_rebaseSpin, hc, hd, ite_true, ite_false,
        ← he₀, ← he₁, hf]
    · simp only [sosLocalityBondWeight, planarHistory_rebaseSpin, hc, hd, ite_false,
        planarHistory_eq_off_support i σ τ b.1 hc,
        planarHistory_eq_off_support i σ τ (b.1 + TiltedIsing.unitVec b.2) hd, sub_self]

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

### `planarHistory_referenceEq_of_commonFootprint`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_referenceEq_of_commonFootprint
 (i: Fin 3) (τ ρ : Cube → Bool)
 (hτ : AntitoneIn i τ) (hρ : AntitoneIn i ρ)
 (heτ : HasFiberEnds i τ) (heρ : HasFiberEnds i ρ)
 (N: Set Square) (hN: axisReferenceFootprint i τ N ⊆ orientedReferenceFaces ρ):
 ∀ c, axisPlanePoint i c ∈ N → τ c = ρ c
```

### `planarHistory_eq_off_support`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_eq_off_support (i: Fin 3) (σ τ : Cube → Bool) (c: Cube)
 (hc: axisPlanePoint i c ∉ axisDefectSupport i σ τ): σ c = τ c
```

### `planarHistory_rebaseSpin`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
def planarHistory_rebaseSpin (i: Fin 3) (σ τ ρ : Cube → Bool): Cube → Bool
```

### `planarHistory_rebaseSpin_changes`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_changes (i: Fin 3) (σ τ ρ : Cube → Bool)
 (hloc: ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c):
 {c | planarHistory_rebaseSpin i σ τ ρ c ≠ ρ c} = {c | σ c ≠ τ c}
```

### `planarHistory_rebaseSpin_support`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_support (i: Fin 3) (σ τ ρ : Cube → Bool)
 (hloc: ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c):
 axisDefectSupport i (planarHistory_rebaseSpin i σ τ ρ) ρ = axisDefectSupport i σ τ
```

### `planarHistory_rebaseSpin_tetris`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_tetris (i: Fin 3) (σ τ ρ : Cube → Bool)
 (hs: tetris i σ = τ) (hr: tetris i ρ = ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c):
 tetris i (planarHistory_rebaseSpin i σ τ ρ) = ρ
```

### `planarHistory_rebaseSpin_roundtrip`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_roundtrip (i: Fin 3) (σ τ ρ : Cube → Bool)
 (hloc: ∀ c, axisPlanePoint i c ∈ axisDefectSupport i σ τ → τ c = ρ c):
 planarHistory_rebaseSpin i (planarHistory_rebaseSpin i σ τ ρ) ρ τ = σ
```

### `planarHistory_bond_neighborhood`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_bond_neighborhood (i: Fin 3) (D: Set Square) (b: Bond)
 (hb: axisPlanePoint i b.1 ∈ D ∨ axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ D):
 axisPlanePoint i b.1 ∈ nbhd2 D ∧
 axisPlanePoint i (b.1 + TiltedIsing.unitVec b.2) ∈ nbhd2 D
```

### `planarHistory_rebaseSpin_antitone`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_antitone (i j: Fin 3) (σ τ ρ : Cube → Bool)
 (hσ : AntitoneIn j σ) (hρ : AntitoneIn j ρ)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c):
 AntitoneIn j (planarHistory_rebaseSpin i σ τ ρ)
```

### `planarHistory_rebaseSpin_bondWeight`

Lean statement, verbatim (with the module's namespace and section variables):

```lean
theorem planarHistory_rebaseSpin_bondWeight (i: Fin 3) (σ τ ρ : Cube → Bool)
 (hloc: ∀ c, axisPlanePoint i c ∈ nbhd2 (axisDefectSupport i σ τ) → τ c = ρ c)
 (b: Bond):
 sosLocalityBondWeight (planarHistory_rebaseSpin i σ τ ρ) ρ b =
 sosLocalityBondWeight σ τ b
```

-/
