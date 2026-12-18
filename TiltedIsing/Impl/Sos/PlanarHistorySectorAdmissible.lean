-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistorySectorRealization
public import TiltedIsing.Impl.Sos.PlanarHistoryAdmissible

/-! # Admissibility of prescribed-sector local realizations, §4.2 [`sec:sos-canonical`]. The periodic down-set
has explicit complete slab ends. Local reference constraints therefore
produce an actual admissible reference without a global input-sector
extension premise.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
open scoped Classical
noncomputable section

/-- A concrete finite admissibility slab for the prescribed-sector down-set. -/
def planarHistory_sectorSlab (n Θ₁ Θ₂ : ℕ+) (B : ℕ) : ℕ :=
  planarHistory_sectorLevelBound n Θ₁ Θ₂ B + (Θ₁ : ℕ) + (Θ₂ : ℕ) + (n : ℕ) + 3

/-- The prescribed bottom slab lies inside the constructed occupied level. -/
theorem planarHistory_sectorLevel_bottom (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (c : Cube)
    (hc : TiltedIsing.InBottomSlab n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B) c) :
    planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) - 1 := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  let A : ℝ := (Θ₁ : ℝ) * ((c.1 : ℝ) + 1/2) + (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1/2)
  have hdiv : (A / (n : ℝ)) * (n : ℝ) = A := div_mul_cancel₀ _ hn.ne'
  change (c.2.2 : ℝ) + 1/2 < -(planarHistory_sectorSlab n Θ₁ Θ₂ B : ℝ) - A / (n : ℝ) at hc
  have hm := mul_lt_mul_of_pos_right hc hn
  have hM : (0 : ℝ) ≤ (planarHistory_sectorSlab n Θ₁ Θ₂ B : ℝ) := by positivity
  have hNM := mul_le_mul_of_nonneg_right hn1 hM
  have hlevel : (planarHistory_sectorLevel n Θ₁ Θ₂ c : ℝ) ≤
      -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℝ) - 1 := by
    simp only [one_mul] at hNM
    dsimp [A] at hdiv
    simp only [planarHistory_sectorSlab, Nat.cast_add, Nat.cast_ofNat] at hNM hm
    simp only [planarHistory_sectorLevel, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith [show (0 : ℝ) ≤ (Θ₁ : ℝ) by positivity,
      show (0 : ℝ) ≤ (Θ₂ : ℝ) by positivity]
  exact_mod_cast hlevel

/-- The prescribed top slab lies inside the constructed vacant level. -/
theorem planarHistory_sectorLevel_top (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (c : Cube)
    (hc : TiltedIsing.InTopSlab n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B) c) :
    (planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℤ) < planarHistory_sectorLevel n Θ₁ Θ₂ c := by
  have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  let A : ℝ := (Θ₁ : ℝ) * ((c.1 : ℝ) + 1/2) + (Θ₂ : ℝ) * ((c.2.1 : ℝ) + 1/2)
  have hdiv : (A / (n : ℝ)) * (n : ℝ) = A := div_mul_cancel₀ _ hn.ne'
  change (planarHistory_sectorSlab n Θ₁ Θ₂ B : ℝ) - A / (n : ℝ) < (c.2.2 : ℝ) + 1/2 at hc
  have hm := mul_lt_mul_of_pos_right hc hn
  have hM : (0 : ℝ) ≤ (planarHistory_sectorSlab n Θ₁ Θ₂ B : ℝ) := by positivity
  have hNM := mul_le_mul_of_nonneg_right hn1 hM
  have hlevel : (planarHistory_sectorLevelBound n Θ₁ Θ₂ B : ℝ) <
      (planarHistory_sectorLevel n Θ₁ Θ₂ c : ℝ) := by
    simp only [one_mul] at hNM
    dsimp [A] at hdiv
    simp only [planarHistory_sectorSlab, Nat.cast_add, Nat.cast_ofNat] at hNM hm
    simp only [planarHistory_sectorLevel, Int.cast_add, Int.cast_mul, Int.cast_natCast]
    nlinarith [show (0 : ℝ) ≤ (Θ₁ : ℝ) by positivity,
      show (0 : ℝ) ≤ (Θ₂ : ℝ) by positivity]
  exact_mod_cast hlevel

/-- The actual prescribed-period local realization belongs to its concrete
finite tilted slab; all three directional ends follow from admissibility. -/
theorem planarHistory_sectorSpin_admissible (n Θ₁ Θ₂ : ℕ+) (B : ℕ) (W : Finset Cube)
    (σ : Cube → Bool)
    (hW : ∀ c ∈ W, c ∈ Set.Icc (-(B : ℤ), -(B : ℤ), -(B : ℤ)) (B, B, B)) :
    planarHistory_sectorSpin n Θ₁ Θ₂ B W σ ∈
      TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c
    constructor
    · convert planarHistory_sectorSpin_periodic n Θ₁ Θ₂ B W σ c (1,0) using 1 <;>
        first | rfl | (congr 1; ext <;> simp [physicalPeriods] <;> ring)
    · convert planarHistory_sectorSpin_periodic n Θ₁ Θ₂ B W σ c (0,1) using 1 <;>
        first | rfl | (congr 1; ext <;> simp [physicalPeriods] <;> ring)
  · intro c hc
    exact (planarHistory_sectorSpin_bounds n Θ₁ Θ₂ B W σ hW c).1 (planarHistory_sectorLevel_bottom n Θ₁ Θ₂ B c hc)
  · intro c hc
    exact (planarHistory_sectorSpin_bounds n Θ₁ Θ₂ B W σ hW c).2 (planarHistory_sectorLevel_top n Θ₁ Θ₂ B c hc)

/-- A narrow local patch has an actual compatible reference at the
prescribed physical periods. No physical-sector extension is assumed. -/
theorem planarHistory_prescribedSector_realization (n Θ₁ Θ₂ : ℕ+) (b : ℕ) (o : Cube)
    (φ : PlanarFootprintReference) (W : Finset Cube)
    (hn : 2 * (b : ℤ) < (n : ℕ)) (hθ₁ : 2 * (b : ℤ) < (Θ₁ : ℕ)) (hθ₂ : 2 * (b : ℤ) < (Θ₂ : ℕ))
    (hlocal : ∀ c ∈ W, ∀ j, cubeCoord o j - b ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + b) :
    ∃ ψ : PeriodicTorusSurface n Θ₁ Θ₂, IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = φ.spin c := by
  obtain ⟨B, hB⟩ := planarHistory_finite_box W
  let σ := planarHistory_sectorSpin n Θ₁ Θ₂ B W φ.spin
  have ha := planarHistory_sectorSpin_admissible n Θ₁ Θ₂ B W φ.spin hB
  have hm := planarHistory_antitone σ (planarHistory_sectorSpin_monotone n Θ₁ Θ₂ B W φ.spin)
  have hi (i : Fin 3) : AntitoneIn i σ := by
    intro c
    apply hm
    fin_cases i <;> simp [stepCube, setCubeCoord, cubeCoord, Prod.le_def]
  exact ⟨⟨σ, planarHistory_sectorSlab n Θ₁ Θ₂ B, ha⟩, ⟨hi 0, hi 1, hi 2⟩,
    planarHistory_sectorSpin_agrees n Θ₁ Θ₂ B b o W φ.spin (planarHistory_antitone φ.spin φ.monotone)
      hn hθ₁ hθ₂ hB hlocal⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistorySectorAdmissible

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_sectorSlab`

```lean
def planarHistory_sectorSlab (n Θ₁ Θ₂ : ℕ+) (B: ℕ): ℕ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevel_bottom`

```lean
theorem planarHistory_sectorLevel_bottom (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (c: Cube)
 (hc: TiltedIsing.InBottomSlab n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B) c):
 planarHistory_sectorLevel n Θ₁ Θ₂ c ≤ -(planarHistory_sectorLevelBound n Θ₁ Θ₂ B: ℤ) - 1
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorLevel_top`

```lean
theorem planarHistory_sectorLevel_top (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (c: Cube)
 (hc: TiltedIsing.InTopSlab n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B) c):
 (planarHistory_sectorLevelBound n Θ₁ Θ₂ B: ℤ) < planarHistory_sectorLevel n Θ₁ Θ₂ c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_sectorSpin_admissible`

```lean
theorem planarHistory_sectorSpin_admissible (n Θ₁ Θ₂ : ℕ+) (B: ℕ) (W: Finset Cube)
 (σ : Cube → Bool)
 (hW: ∀ c ∈ W, c ∈ Set.Icc (-(B: ℤ), -(B: ℤ), -(B: ℤ)) (B, B, B)):
 planarHistory_sectorSpin n Θ₁ Θ₂ B W σ ∈
 TiltedIsing.tiltedConfigs n Θ₁ Θ₂ (planarHistory_sectorSlab n Θ₁ Θ₂ B)
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_prescribedSector_realization`

```lean
theorem planarHistory_prescribedSector_realization (n Θ₁ Θ₂ : ℕ+) (b: ℕ) (o: Cube)
 (φ : PlanarFootprintReference) (W: Finset Cube)
 (hn: 2 * (b: ℤ) < (n: ℕ)) (hθ₁ : 2 * (b: ℤ) < (Θ₁ : ℕ)) (hθ₂ : 2 * (b: ℤ) < (Θ₂ : ℕ))
 (hlocal: ∀ c ∈ W, ∀ j, cubeCoord o j - b ≤ cubeCoord c j ∧ cubeCoord c j ≤ cubeCoord o j + b):
 ∃ ψ : PeriodicTorusSurface n Θ₁ Θ₂, IsMonotoneSurface ψ.1 ∧ ∀ c ∈ W, ψ.1 c = φ.spin c
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
