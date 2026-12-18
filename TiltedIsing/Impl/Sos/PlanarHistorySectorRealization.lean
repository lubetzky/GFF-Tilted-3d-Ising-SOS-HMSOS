-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryRealization

/-! # Local monotone data realized at prescribed physical periods

§4.2 [`sec:sos-canonical`]. Periodic down-closure realizes
local spin data whenever its physical coordinate width is smaller than
all three positive period scales. The input data have no prescribed
periodicity and no physical-sector extension premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- The exact integral level annihilating both prescribed physical periods. -/
def planarHistory_sectorLevel (n Θ₁ Θ₂ : ℕ+) (c : Cube) : ℤ :=
  (Θ₁ : ℕ) * c.1 + (Θ₂ : ℕ) * c.2.1 + (n : ℕ) * c.2.2

/-- The prescribed physical level is coordinatewise increasing. -/
theorem planarHistory_sectorLevel_mono (n Θ₁ Θ₂ : ℕ+) : Monotone (planarHistory_sectorLevel n Θ₁ Θ₂) := by
  intro c d hcd
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hcd.1 (by positivity))
    (mul_le_mul_of_nonneg_left hcd.2.1 (by positivity)))
    (mul_le_mul_of_nonneg_left hcd.2.2 (by positivity))

/-- Complete actual physical periods preserve that integral level. -/
theorem planarHistory_sectorLevel_period (n Θ₁ Θ₂ : ℕ+) (c : Cube) (p : HexCoord) :
    planarHistory_sectorLevel n Θ₁ Θ₂ (c + physicalPeriods n Θ₁ Θ₂ p) =
      planarHistory_sectorLevel n Θ₁ Θ₂ c := by
  simp [planarHistory_sectorLevel, physicalPeriods]
  ring

/-- Narrow local data cannot become ordered through a nonzero prescribed
period. This derives the gluing compatibility from physical coordinates. -/
theorem planarHistory_sectorPeriod_comparison (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (o c w : Cube)
    (hn : 2 * (B : ℤ) < (n : ℕ)) (hθ₁ : 2 * (B : ℤ) < (Θ₁ : ℕ))
    (hθ₂ : 2 * (B : ℤ) < (Θ₂ : ℕ))
    (hc : ∀ j, cubeCoord o j - B ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + B)
    (hw : ∀ j, cubeCoord o j - B ≤ cubeCoord w j ∧ cubeCoord w j ≤ cubeCoord o j + B)
    (p : HexCoord) (hp : c ≤ w + physicalPeriods n Θ₁ Θ₂ p) : p = 0 := by
  rcases p with ⟨a, b⟩
  have hc₀ := hc 0
  have hc₁ := hc 1
  have hc₂ := hc 2
  have hw₀ := hw 0
  have hw₁ := hw 1
  have hw₂ := hw 2
  simp only [cubeCoord] at hc₀ hc₁ hc₂ hw₀ hw₁ hw₂
  change c.1 ≤ w.1 + a * (n : ℕ) ∧ c.2.1 ≤ w.2.1 + b * (n : ℕ) ∧
    c.2.2 ≤ w.2.2 + (-(a * (Θ₁ : ℕ)) - b * (Θ₂ : ℕ)) at hp
  have ha : 0 ≤ a := by
    by_contra hh
    have hh' : a ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -a-1 by omega) (show (0 : ℤ) ≤ (n : ℕ) by omega)]
  have hb : 0 ≤ b := by
    by_contra hh
    have hh' : b ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -b-1 by omega) (show (0 : ℤ) ≤ (n : ℕ) by omega)]
  have ha0 : a = 0 := by
    by_contra hh
    have hh' : 1 ≤ a := by omega
    nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) (show (0 : ℤ) ≤ (Θ₁ : ℕ) by omega),
      mul_nonneg hb (show (0 : ℤ) ≤ (Θ₂ : ℕ) by omega)]
  have hb0 : b = 0 := by
    by_contra hh
    have hh' : 1 ≤ b := by omega
    nlinarith [mul_nonneg (show 0 ≤ b-1 by omega) (show (0 : ℤ) ≤ (Θ₂ : ℕ) by omega),
      mul_nonneg ha (show (0 : ℤ) ≤ (Θ₁ : ℕ) by omega)]
  simp [ha0, hb0]

/-- The exact absolute level bound used only to supply the two slab ends. -/
def planarHistory_sectorLevelBound (n Θ₁ Θ₂ : ℕ+) (B : ℕ) : ℕ :=
  ((Θ₁ : ℕ) + (Θ₂ : ℕ) + (n : ℕ)) * B

/-- A finite absolute cube box bounds the whole prescribed integral level. -/
theorem planarHistory_sectorLevel_box (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (c : Cube)
    (hc : c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) ≤ planarHistory_sectorLevel n Θ₁ Θ₂ c ∧
    planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ planarHistory_sectorLevelBound n Θ₁ Θ₂ B := by
  have hlo := planarHistory_sectorLevel_mono n Θ₁ Θ₂ hc.1
  have hhi := planarHistory_sectorLevel_mono n Θ₁ Θ₂ hc.2
  dsimp [planarHistory_sectorLevel, planarHistory_sectorLevelBound] at *
  push_cast at *
  constructor <;> nlinarith

/-- Periodic down-closure at the original physical periods, with complete
occupied lower and vacant upper ends. -/
def planarHistory_sectorSpin (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) : Bool :=
  decide (planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) - 1 ∨
    ∃ w ∈ W, σ w = true ∧ ∃ p : HexCoord, c ≤ w + physicalPeriods n Θ₁ Θ₂ p)

/-- Prescribed period offsets are retained exactly on the whole lift. -/
theorem planarHistory_sectorSpin_periodic (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) (c : Cube) (p : HexCoord) :
    planarHistory_sectorSpin n Θ₁ Θ₂ B W σ (c + physicalPeriods n Θ₁ Θ₂ p) =
      planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c := by
  unfold planarHistory_sectorSpin
  congr 1
  apply propext
  rw [planarHistory_sectorLevel_period]
  constructor
  · rintro (h | ⟨w, hw, hs, q, hq⟩)
    · exact Or.inl h
    · right
      refine ⟨w, hw, hs, q-p, ?_⟩
      have hh := add_le_add_right hq (-physicalPeriods n Θ₁ Θ₂ p)
      simpa [map_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hh
  · rintro (h | ⟨w, hw, hs, q, hq⟩)
    · exact Or.inl h
    · right
      refine ⟨w, hw, hs, q+p, ?_⟩
      simpa [map_add, add_comm, add_left_comm, add_assoc] using add_le_add_right hq (physicalPeriods n Θ₁ Θ₂ p)

/-- Down-closure derives all three monotone directions. -/
theorem planarHistory_sectorSpin_monotone (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool) : Monotone3 (planarHistory_sectorSpin n Θ₁ Θ₂ B W σ) := by
  intro c i hc
  simp only [planarHistory_sectorSpin, decide_eq_true_eq] at hc ⊢
  have hle : c - TiltedIsing.unitVec i ≤ c := by fin_cases i <;> simp [TiltedIsing.unitVec, Prod.le_def]
  rcases hc with hc | ⟨w, hw, hs, p, hp⟩
  · exact Or.inl ((planarHistory_sectorLevel_mono n Θ₁ Θ₂ hle).trans hc)
  · exact Or.inr ⟨w, hw, hs, p, hle.trans hp⟩

/-- The constructed spin has a complete occupied lower level and a
complete vacant upper level, independently of the input's far-away data. -/
theorem planarHistory_sectorSpin_bounds (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) (c : Cube) :
    (planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) - 1 →
      planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = true) ∧
    ((planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) < planarHistory_sectorLevel n Θ₁ Θ₂ c →
      planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = false) := by
  constructor
  · intro hc
    exact decide_eq_true (Or.inl hc)
  · intro hc
    unfold planarHistory_sectorSpin
    apply decide_eq_false
    rintro (hl | ⟨w, hw, _, p, hp⟩)
    · have hB : (0 : ℤ) ≤ planarHistory_sectorLevelBound n Θ₁ Θ₂ B := by positivity
      omega
    · have hh := planarHistory_sectorLevel_mono n Θ₁ Θ₂ hp
      rw [planarHistory_sectorLevel_period] at hh
      exact (not_le_of_gt hc) (hh.trans (planarHistory_sectorLevel_box n Θ₁ Θ₂ B w (hW w hw)).2)

/-- Narrow local data agree with the constructed original-sector spin.
Compatibility with all nonzero prescribed periods is proved internally. -/
theorem planarHistory_sectorSpin_agrees (n Θ₁ Θ₂ : ℕ+) (B b : ℕ) (o : Cube) (W : Finset Cube)
    (σ : Cube → Bool) (hσ : Antitone σ)
    (hn : 2 * (b : ℤ) < (n : ℕ)) (hθ₁ : 2 * (b : ℤ) < (Θ₁ : ℕ)) (hθ₂ : 2 * (b : ℤ) < (Θ₂ : ℕ))
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B))
    (hlocal : ∀ c ∈ W, ∀ j, cubeCoord o j - b ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + b) :
    ∀ c ∈ W, planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = σ c := by
  intro c hc
  apply Bool.eq_iff_iff.mpr
  simp only [planarHistory_sectorSpin, decide_eq_true_eq]
  constructor
  · rintro (hl | ⟨w, hw, hs, p, hp⟩)
    · have hh := (planarHistory_sectorLevel_box n Θ₁ Θ₂ B c (hW c hc)).1
      omega
    · have he := planarHistory_sectorPeriod_comparison n Θ₁ Θ₂ b o c w hn hθ₁ hθ₂ (hlocal c hc) (hlocal w hw) p hp
      subst p
      simp only [map_zero, add_zero] at hp
      exact (Bool.le_iff_imp.mp (hσ hp)) hs
  · intro hs
    exact Or.inr ⟨c, hc, hs, 0, by simp⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySectorRealization

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_sectorLevel`

```lean
def planarHistory_sectorLevel (n Θ₁ Θ₂ : ℕ+) (c: Cube): ℤ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevel_mono`

```lean
theorem planarHistory_sectorLevel_mono (n Θ₁ Θ₂ : ℕ+): Monotone (planarHistory_sectorLevel n Θ₁ Θ₂)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevel_period`

```lean
theorem planarHistory_sectorLevel_period (n Θ₁ Θ₂ : ℕ+) (c: Cube) (p: HexCoord):
 planarHistory_sectorLevel n Θ₁ Θ₂ (c + physicalPeriods n Θ₁ Θ₂ p) =
 planarHistory_sectorLevel n Θ₁ Θ₂ c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorPeriod_comparison`

```lean
theorem planarHistory_sectorPeriod_comparison (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (o c w: Cube)
 (hn: 2 * (B: ℤ) < (n: ℕ)) (hθ₁ : 2 * (B: ℤ) < (Θ₁ : ℕ))
 (hθ₂ : 2 * (B: ℤ) < (Θ₂ : ℕ))
 (hc: ∀ j, cubeCoord o j - B ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + B)
 (hw: ∀ j, cubeCoord o j - B ≤ cubeCoord w j ∧ cubeCoord w j ≤ cubeCoord o j + B)
 (p: HexCoord) (hp: c ≤ w + physicalPeriods n Θ₁ Θ₂ p): p = 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevelBound`

```lean
def planarHistory_sectorLevelBound (n Θ₁ Θ₂ : ℕ+) (B: ℕ): ℕ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevel_box`

```lean
theorem planarHistory_sectorLevel_box (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (c: Cube)
 (hc: c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B)):
 -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B: ℤ) ≤ planarHistory_sectorLevel n Θ₁ Θ₂ c ∧
 planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ planarHistory_sectorLevelBound n Θ₁ Θ₂ B
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin`

```lean
def planarHistory_sectorSpin (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool) (c: Cube): Bool
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin_periodic`

```lean
theorem planarHistory_sectorSpin_periodic (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool) (c: Cube) (p: HexCoord):
 planarHistory_sectorSpin n Θ₁ Θ₂ B W σ (c + physicalPeriods n Θ₁ Θ₂ p) =
 planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin_monotone`

```lean
theorem planarHistory_sectorSpin_monotone (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool): Monotone3 (planarHistory_sectorSpin n Θ₁ Θ₂ B W σ)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin_bounds`

```lean
theorem planarHistory_sectorSpin_bounds (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool)
 (hW: ∀ c ∈ W, c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B)) (c: Cube):
 (planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B: ℤ) - 1 →
 planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = true) ∧
 ((planarHistory_sectorLevelBound n Θ₁ Θ₂ B: ℤ) < planarHistory_sectorLevel n Θ₁ Θ₂ c →
 planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = false)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin_agrees`

```lean
theorem planarHistory_sectorSpin_agrees (n Θ₁ Θ₂ : ℕ+) (B b: ℕ) (o: Cube) (W: Finset Cube)
 (σ : Cube → Bool) (hσ : Antitone σ)
 (hn: 2 * (b: ℤ) < (n: ℕ)) (hθ₁ : 2 * (b: ℤ) < (Θ₁ : ℕ)) (hθ₂ : 2 * (b: ℤ) < (Θ₂ : ℕ))
 (hW: ∀ c ∈ W, c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B))
 (hlocal: ∀ c ∈ W, ∀ j, cubeCoord o j - b ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + b):
 ∀ c ∈ W, planarHistory_sectorSpin n Θ₁ Θ₂ B W σ c = σ c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
