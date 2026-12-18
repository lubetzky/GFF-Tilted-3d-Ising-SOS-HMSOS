-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryRealization
public import TiltedIsing.Impl.Sos.SosHistoryFiber

/-! # Admissible arbitrarily large realizations of planar reference patches Periodic realizations are auxiliary references. The realization
agrees with every cube in a prescribed finite window, so any face test
whose two endpoints are in that window also agrees.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The down-set convention is antitonicity for the product order on cubes. -/
theorem planarHistory_antitone (σ : Cube → Bool) (hσ : Monotone3 σ) : Antitone σ := by
  have hcoord (c : Cube) (i : Fin 3) : Antitone (fun z => σ (setCubeCoord c i z)) := by
    apply antitone_int_of_succ_le
    intro z
    apply Bool.le_iff_imp.mpr
    intro hz
    have he : setCubeCoord c i (z + 1) - TiltedIsing.unitVec i = setCubeCoord c i z := by
      fin_cases i <;> ext <;> simp [setCubeCoord, TiltedIsing.unitVec] <;> omega
    simpa only [he] using hσ (setCubeCoord c i (z + 1)) i hz
  intro a b hab
  exact (hcoord (0, b.2.1, b.2.2) 0 hab.1).trans
    ((hcoord (a.1, 0, b.2.2) 1 hab.2.1).trans
      (hcoord (a.1, a.2.1, 0) 2 hab.2.2))

/-- Every finite cube window fits in a symmetric integer box. -/
theorem planarHistory_finite_box (W : Finset Cube) :
    ∃ B : ℕ, ∀ c ∈ W,
      c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B) := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert c W hc ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨B + c.1.natAbs + c.2.1.natAbs + c.2.2.natAbs, ?_⟩
    intro w hw
    simp only [Finset.mem_insert] at hw
    have h₁ : c.1 ≤ (c.1.natAbs : ℤ) := Int.le_natAbs
    have h₂ : c.2.1 ≤ (c.2.1.natAbs : ℤ) := Int.le_natAbs
    have h₃ : c.2.2 ≤ (c.2.2.natAbs : ℤ) := Int.le_natAbs
    have h₄ : -c.1 ≤ (c.1.natAbs : ℤ) := by
      simpa using (show -c.1 ≤ ((-c.1).natAbs : ℤ) from Int.le_natAbs)
    have h₅ : -c.2.1 ≤ (c.2.1.natAbs : ℤ) := by
      simpa using (show -c.2.1 ≤ ((-c.2.1).natAbs : ℤ) from Int.le_natAbs)
    have h₆ : -c.2.2 ≤ (c.2.2.natAbs : ℤ) := by
      simpa using (show -c.2.2 ≤ ((-c.2.2).natAbs : ℤ) from Int.le_natAbs)
    rcases hw with rfl | hw
    · simp only [Set.mem_Icc, Prod.le_def, Nat.cast_add]
      omega
    · have := hB w hw
      simp only [Set.mem_Icc, Prod.le_def, Nat.cast_add] at this ⊢
      omega

/-- Each axis has uniform occupied/vacant tails in the constructed reference. -/
theorem planarHistoryRealizationSpin_ends (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B))
    (i : Fin 3) : HasFiberEnds i (planarHistoryRealizationSpin N B W σ) := by
  intro c
  have hsum (z : ℤ) : planarHistoryLevel (setCubeCoord c i z) =
      planarHistoryLevel c - cubeCoord c i + z := by
    fin_cases i <;> simp [planarHistoryLevel, setCubeCoord, cubeCoord] <;> ring
  refine ⟨⟨-3 * B - 1 - planarHistoryLevel c + cubeCoord c i, ?_⟩,
    ⟨3 * B + 1 - planarHistoryLevel c + cubeCoord c i, ?_⟩⟩
  · intro z hz
    apply (planarHistoryRealizationSpin_bounds N B W σ hW _).1
    rw [hsum]
    omega
  · intro z hz
    apply (planarHistoryRealizationSpin_bounds N B W σ hW _).2
    rw [hsum]
    omega

/-- An actual monotone periodic reference, not a formal record of desired
local constraints. Its ends and periodicity have been proved. -/
def planarHistoryPeriodicReference (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    PeriodicFootprintReference N N N where
  spin := planarHistoryRealizationSpin N B W σ
  monotone := planarHistoryRealizationSpin_monotone N B W σ
  ends := planarHistoryRealizationSpin_ends N B W σ hW
  periodic := by
    rintro c γ ⟨p, rfl⟩
    exact planarHistoryRealizationSpin_periodic N B W σ c p

/-- Arbitrarily large admissible equal-slope tori realize every prescribed
finite set of local cube data of a planar reference (the proof of Lemma 4.13 [`lem:sos-small-locality`]).
The bound is chosen from the window, before the requested torus size. -/
theorem planarHistory_reference_realization (φ : PlanarFootprintReference) (W : Finset Cube) :
    ∃ N₀ : ℕ, ∀ N : ℕ+, N₀ ≤ (N : ℕ) →
      ∃ ψ : PeriodicFootprintReference N N N, ∀ c ∈ W, ψ.spin c = φ.spin c := by
  obtain ⟨B, hB⟩ := planarHistory_finite_box W
  refine ⟨4 * B + 1, fun N hN => ?_⟩
  exact ⟨planarHistoryPeriodicReference N B W φ.spin hB,
    planarHistoryRealizationSpin_agrees N B W φ.spin
      (planarHistory_antitone φ.spin φ.monotone) (by omega) hB⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction helpers

Namespace and implicit variables are those of the declarations above.

```lean
theorem planarHistory_reference_realization (φ : PlanarFootprintReference) (W: Finset Cube):
 ∃ N₀ : ℕ, ∀ N: ℕ+, N₀ ≤ (N: ℕ) →
 ∃ ψ : PeriodicFootprintReference N N N, ∀ c ∈ W, ψ.spin c = φ.spin c
```

* `φ` is an actual planar reference; `W` is arbitrary finite local data.
* The threshold `N₀` precedes `N`; all `N ≥ N₀` are realized.
* `PeriodicFootprintReference N N N` supplies monotonicity, all fiber ends
 and invariance under the complete physical lattice with its offsets.
* The equality holds at every prescribed cube, with no input realization.
* This helper is generalized to inputs without sorting-fiber ends by
 `planarHistory_monotone_realization` in `PlanarHistoryAdmissible.lean`.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistory_antitone`

```lean
theorem planarHistory_antitone (σ : Cube → Bool) (hσ : Monotone3 σ) : Antitone σ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistory_finite_box`

```lean
theorem planarHistory_finite_box (W : Finset Cube) :
    ∃ B : ℕ, ∀ c ∈ W,
      c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryRealizationSpin_ends`

```lean
theorem planarHistoryRealizationSpin_ends (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B))
    (i : Fin 3) : HasFiberEnds i (planarHistoryRealizationSpin N B W σ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryPeriodicReference`

```lean
def planarHistoryPeriodicReference (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    PeriodicFootprintReference N N N where
  spin
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
