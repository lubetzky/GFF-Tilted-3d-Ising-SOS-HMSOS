-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReference
public import TiltedIsing.Impl.Sos.TwoStepHistory

/-! # Finite-slab realizations on the actual SOS carrier

The proof of Lemma 4.13 [`lem:sos-small-locality`]. The down-set construction has a finite slab
cutoff, so it supplies the actual reference type used by two-step histories.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The constructed periodic reference belongs to a concrete finite slab. -/
theorem planarHistoryRealizationSpin_admissible (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    planarHistoryRealizationSpin N B W σ ∈ TiltedIsing.tiltedConfigs N N N (3 * B + 3) := by
  have hN : (0 : ℝ) < (N : ℕ) := by exact_mod_cast N.pos
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · convert planarHistoryRealizationSpin_periodic N B W σ c (1, 0) using 1 <;>
        first | rfl | (congr 1; ext <;> simp [physicalPeriods] <;> ring)
    · convert planarHistoryRealizationSpin_periodic N B W σ c (0, 1) using 1 <;>
        first | rfl | (congr 1; ext <;> simp [physicalPeriods] <;> ring)
  · intro c hc
    apply (planarHistoryRealizationSpin_bounds N B W σ hW c).1
    have hq : (((N : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((N : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (N : ℕ) =
        (c.1 : ℝ) + c.2.1 + 1 := by field_simp; ring
    unfold TiltedIsing.InBottomSlab at hc
    rw [hq] at hc
    have hlevel : (planarHistoryLevel c : ℝ) ≤ -3 * (B : ℝ) - 1 := by
      simp only [planarHistoryLevel, Int.cast_add]
      push_cast at hc
      linarith
    exact_mod_cast hlevel
  · intro c hc
    apply (planarHistoryRealizationSpin_bounds N B W σ hW c).2
    have hq : (((N : ℕ) : ℝ) * ((c.1 : ℝ) + 1 / 2) +
        ((N : ℕ) : ℝ) * ((c.2.1 : ℝ) + 1 / 2)) / (N : ℕ) =
        (c.1 : ℝ) + c.2.1 + 1 := by field_simp; ring
    unfold TiltedIsing.InTopSlab at hc
    rw [hq] at hc
    have hlevel : 3 * (B : ℝ) < (planarHistoryLevel c : ℝ) := by
      simp only [planarHistoryLevel, Int.cast_add]
      push_cast at hc
      linarith
    exact_mod_cast hlevel

/-- The constructed down-set is monotone in the sorting carrier's convention. -/
theorem planarHistoryRealizationSpin_orders (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) : IsMonotoneSurface (planarHistoryRealizationSpin N B W σ) := by
  have hm := planarHistory_antitone _ (planarHistoryRealizationSpin_monotone N B W σ)
  have hi (i : Fin 3) : AntitoneIn i (planarHistoryRealizationSpin N B W σ) := by
    intro c
    apply hm
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  exact ⟨hi 0, hi 1, hi 2⟩

/-- Finite local data of any monotone down-set have admissible realizations.
Coordinate fiber ends are derived in the target; they are not assumed of
the planar input. -/
theorem planarHistory_monotone_realization (σ : Cube → Bool) (hσ : Monotone3 σ)
    (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = σ c := by
  obtain ⟨B, hB⟩ := planarHistory_finite_box W
  refine ⟨4 * B + 1, fun N hN => ?_⟩
  refine ⟨⟨planarHistoryRealizationSpin N B W σ,
    3 * B + 3, planarHistoryRealizationSpin_admissible N B W σ hB⟩,
    planarHistoryRealizationSpin_orders N B W σ, ?_⟩
  exact planarHistoryRealizationSpin_agrees N B W σ
    (planarHistory_antitone σ hσ) (by omega) hB

/-- Every finite cube patch of a planar reference is realized in every
sufficiently large equal-slope SOS sector. -/
theorem planarHistory_admissible_realization (φ : PlanarFootprintReference) (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = φ.spin c :=
  planarHistory_monotone_realization φ.spin φ.monotone W

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction helpers

Namespace and implicit variables are those of the declarations above.

```lean
theorem planarHistory_monotone_realization (σ : Cube → Bool) (hσ : Monotone3 σ)
 (W: Finset Cube):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ ψ : PeriodicTorusSurface N N N,
 IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = σ c
```

* Input `σ`, `hσ`: any monotone planar down-set, including frozen slopes;
 no coordinate sorting ends are assumed.
* Local reference data: arbitrary finite cube window `W`.
* Arbitrarily large realizations: `∃ N₀, ∀ N ≥ N₀`, in auxiliary equal-slope
 sectors; there is no demand to extend the prescribed physical sector.
* Target admissibility: the actual `PeriodicTorusSurface` carrier, whose
 finite slab is constructed by `planarHistoryRealizationSpin_admissible`.
* Target sorting orders: `IsMonotoneSurface ψ.1`, proved rather than assumed.
* Local preservation: every spin in `W` agrees exactly with `σ`.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistoryRealizationSpin_admissible`

```lean
theorem planarHistoryRealizationSpin_admissible (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    planarHistoryRealizationSpin N B W σ ∈ TiltedIsing.tiltedConfigs N N N (3 * B + 3)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryRealizationSpin_orders`

```lean
theorem planarHistoryRealizationSpin_orders (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) : IsMonotoneSurface (planarHistoryRealizationSpin N B W σ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_admissible_realization`

```lean
theorem planarHistory_admissible_realization (φ : PlanarFootprintReference) (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicTorusSurface N N N,
        IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = φ.spin c
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
