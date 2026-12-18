-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
public import TiltedIsing.Impl.Lozenge.GeometryEnlargedPattern

/-! # Periodic realization of finite planar reference data

The proof of Lemma 4.13 [`lem:sos-small-locality`]. A finite set of occupied
and vacant cubes of any monotone planar reference can be realized with
periods `(N,0,-N)` and `(0,N,-N)` for every sufficiently large N.
The reference is constructed as a periodic down-set with fixed diagonal
ends. No extension to a prescribed physical sector is required.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section
attribute [local instance] Classical.propDecidable

/-- The diagonal level used only to construct auxiliary equal-slope tori. -/
def planarHistoryLevel (c : Cube) : ℤ := c.1 + c.2.1 + c.2.2

/-- Periodic down-closure of the occupied data, with an occupied lower
half-space. All predicates are evaluated on the full cube carrier. -/
def planarHistoryRealizationSpin (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) : Bool :=
  decide (planarHistoryLevel c ≤ -3 * (B : ℤ) - 1 ∨
    ∃ w ∈ W, σ w = true ∧ ∃ p : HexCoord, c ≤ w + physicalPeriods N N N p)

private theorem realizationLevel_period (N : ℕ+) (c : Cube) (p : HexCoord) :
    planarHistoryLevel (c + physicalPeriods N N N p) = planarHistoryLevel c := by
  simp [planarHistoryLevel, physicalPeriods]
  ring

/-- The auxiliary spin field retains the complete physical period offsets. -/
theorem planarHistoryRealizationSpin_periodic (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) (p : HexCoord) :
    planarHistoryRealizationSpin N B W σ (c + physicalPeriods N N N p) =
      planarHistoryRealizationSpin N B W σ c := by
  unfold planarHistoryRealizationSpin
  congr 1
  apply propext
  rw [realizationLevel_period]
  constructor
  · rintro (h | ⟨w, hw, hs, q, hq⟩)
    · exact Or.inl h
    · right
      refine ⟨w, hw, hs, q - p, ?_⟩
      have := add_le_add_right hq (-physicalPeriods N N N p)
      simpa [map_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using this
  · rintro (h | ⟨w, hw, hs, q, hq⟩)
    · exact Or.inl h
    · right
      refine ⟨w, hw, hs, q + p, ?_⟩
      simpa [map_add, add_comm, add_left_comm, add_assoc] using
        add_le_add_right hq (physicalPeriods N N N p)

/-- Down-closure gives monotonicity without a condition on the supplied data. -/
theorem planarHistoryRealizationSpin_monotone (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) : Monotone3 (planarHistoryRealizationSpin N B W σ) := by
  intro c i hc
  simp only [planarHistoryRealizationSpin, decide_eq_true_eq] at hc ⊢
  have hle : c - TiltedIsing.unitVec i ≤ c := by
    fin_cases i <;> simp [TiltedIsing.unitVec, Prod.le_def]
  rcases hc with h | ⟨w, hw, hs, p, hp⟩
  · left
    have hl : planarHistoryLevel (c - TiltedIsing.unitVec i) = planarHistoryLevel c - 1 := by
      fin_cases i <;> simp [planarHistoryLevel, TiltedIsing.unitVec] <;> ring
    omega
  · exact Or.inr ⟨w, hw, hs, p, hle.trans hp⟩

/-- A large equal-slope period cannot compare two points of the data box
unless its translation is zero. This is stronger than injectivity of the
period map on that box and prevents spurious occupied constraints. -/
theorem planarHistory_period_comparison (N : ℕ+) (B : ℕ)
    (hN : 4 * B < (N : ℕ)) (c w : Cube)
    (hc : c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B))
    (hw : w ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B))
    (p : HexCoord) (hp : c ≤ w + physicalPeriods N N N p) : p = 0 := by
  rcases p with ⟨a, b⟩
  simp only [Set.mem_Icc, Prod.le_def] at hc hw
  change c.1 ≤ w.1 + a * (N : ℕ) ∧
    c.2.1 ≤ w.2.1 + b * (N : ℕ) ∧
    c.2.2 ≤ w.2.2 + (-(a * (N : ℕ)) - b * (N : ℕ)) at hp
  have hN' : 4 * (B : ℤ) < (N : ℕ) := by exact_mod_cast hN
  have ha : 0 ≤ a := by
    by_contra hn
    have : a ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a - 1 by omega) (show (0 : ℤ) ≤ (N : ℕ) by omega)]
  have hb : 0 ≤ b := by
    by_contra hn
    have : b ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -b - 1 by omega) (show (0 : ℤ) ≤ (N : ℕ) by omega)]
  have hab : a + b ≤ 0 := by
    by_contra hn
    have : 1 ≤ a + b := by omega
    nlinarith [mul_nonneg (show 0 ≤ a + b - 1 by omega) (show (0 : ℤ) ≤ (N : ℕ) by omega)]
  have : a = 0 ∧ b = 0 := by omega
  simp [this.1, this.2]

/-- All finite local spin constraints are preserved in a sufficiently large
auxiliary torus. The input monotonicity is the coordinatewise down-set law. -/
theorem planarHistoryRealizationSpin_agrees (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (hσ : Antitone σ) (hN : 4 * B < (N : ℕ))
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    ∀ c ∈ W, planarHistoryRealizationSpin N B W σ c = σ c := by
  intro c hc
  apply Bool.eq_iff_iff.mpr
  simp only [planarHistoryRealizationSpin, decide_eq_true_eq]
  constructor
  · rintro (hl | ⟨w, hw, hs, p, hp⟩)
    · have := hW c hc
      simp only [Set.mem_Icc, Prod.le_def, planarHistoryLevel] at this hl
      omega
    · have he := planarHistory_period_comparison N B hN c w (hW c hc) (hW w hw) p hp
      subst p
      simp only [map_zero, add_zero] at hp
      exact (Bool.le_iff_imp.mp (hσ hp)) hs
  · intro hs
    exact Or.inr ⟨c, hc, hs, 0, by simp⟩

/-- The auxiliary down-set has uniform diagonal ends, not merely periodic
local data. This supplies every sorting direction's fiber ends. -/
theorem planarHistoryRealizationSpin_bounds (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    ∀ c, (planarHistoryLevel c ≤ -3 * (B : ℤ) - 1 →
      planarHistoryRealizationSpin N B W σ c = true) ∧
      (3 * (B : ℤ) < planarHistoryLevel c →
      planarHistoryRealizationSpin N B W σ c = false) := by
  intro c
  constructor
  · intro hc
    exact decide_eq_true (Or.inl hc)
  · intro hc
    unfold planarHistoryRealizationSpin
    apply decide_eq_false
    rintro (hl | ⟨w, hw, _, p, hp⟩)
    · omega
    · have hsum : planarHistoryLevel c ≤ planarHistoryLevel (w + physicalPeriods N N N p) :=
        add_le_add (add_le_add hp.1 hp.2.1) hp.2.2
      rw [realizationLevel_period] at hsum
      have := hW w hw
      simp only [Set.mem_Icc, Prod.le_def, planarHistoryLevel] at this hsum hc
      omega

end
end TiltedIsing.Impl.Sos
end

/-!
## Construction helpers

Namespace and implicit variables are those of the declarations above.

```lean
theorem planarHistory_period_comparison (N: ℕ+) (B: ℕ)
 (hN: 4 * B < (N: ℕ)) (c w: Cube)
 (hc: c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B))
 (hw: w ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B))
 (p: HexCoord) (hp: c ≤ w + physicalPeriods N N N p): p = 0
```

```lean
theorem planarHistoryRealizationSpin_agrees (N: ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool) (hσ : Antitone σ) (hN: 4 * B < (N: ℕ))
 (hW: ∀ c ∈ W, c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B)):
 ∀ c ∈ W, planarHistoryRealizationSpin N B W σ c = σ c
```

```lean
theorem planarHistoryRealizationSpin_bounds (N: ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool)
 (hW: ∀ c ∈ W, c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B)):
 ∀ c, (planarHistoryLevel c ≤ -3 * (B: ℤ) - 1 →
 planarHistoryRealizationSpin N B W σ c = true) ∧
 (3 * (B: ℤ) < planarHistoryLevel c →
 planarHistoryRealizationSpin N B W σ c = false)
```

* Input local data are `W` and `σ`; `hW` locates them in the finite box.
* The auxiliary period size is `N`; `hN` is a proved sufficient construction
 regime, not the small-locality source threshold.
* `Antitone σ` is the planar down-set condition. `planarHistory_antitone`
 derives it from the geometric monotonicity convention.
* Agreement preserves occupied and vacant spins; bounds give occupied and
 vacant diagonal half-spaces. These are construction helpers.
-/

/-!
## Verbatim interface supplement

Headers are in the module namespace and section context.

### `planarHistoryLevel`

```lean
def planarHistoryLevel (c : Cube) : ℤ
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryRealizationSpin`

```lean
def planarHistoryRealizationSpin (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) : Bool
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryRealizationSpin_periodic`

```lean
theorem planarHistoryRealizationSpin_periodic (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) (p : HexCoord) :
    planarHistoryRealizationSpin N B W σ (c + physicalPeriods N N N p) =
      planarHistoryRealizationSpin N B W σ c
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.

### `planarHistoryRealizationSpin_monotone`

```lean
theorem planarHistoryRealizationSpin_monotone (N : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) : Monotone3 (planarHistoryRealizationSpin N B W σ)
```

* The explicit typed binders specify this helper's actual carrier and hypotheses.
* Universal and existential binders retain their displayed scope and order.
* The final proposition or defined object is exactly the displayed interface.
* The source role and derivation are documented beside the declaration above.
-/
