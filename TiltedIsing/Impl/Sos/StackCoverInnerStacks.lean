-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.InnerStackIntersection
public import TiltedIsing.Impl.Sos.InnerFootprint

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris

/-- The two neighboring inner sorting columns crossed by one transverse wall edge. -/
def innerStackColumnPair (_H : Cube → Bool) (axis : Fin 3)
    (normalLevel fixedTransverse : ℤ) : Square × Square :=
  if axis = 0 then
    ((normalLevel - 1, fixedTransverse), (normalLevel, fixedTransverse))
  else
    ((fixedTransverse, normalLevel - 1), (fixedTransverse, normalLevel))

/-- A nonempty wall row of an HMSOS surface, constructed directly from its two adjacent
`x₂`-sorting columns. Its common-face intersection with the monotone reference is then handled by
`sosStackCover_innerStackIntersection` (the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
noncomputable def innerWallStackOfHmsosEdge
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (H : Cube → Bool)
    (hH : IsHMSOSSurface H) (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (axis : Fin 3) (haxis : axis = 0 ∨ axis = 2)
    (normalLevel fixedTransverse : ℤ)
    (hne : innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).1 ≠
      innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).2) :
    InnerWallStack n Θ₁ Θ₂ M H := by
  classical
  by_cases haxis0 : axis = 0
  · subst axis
    let m₀ := innerColumnMagnetization H (normalLevel - 1, fixedTransverse)
    let m₁ := innerColumnMagnetization H (normalLevel, fixedTransverse)
    have hne' : m₀ ≠ m₁ := by simpa [m₀, m₁, innerStackColumnPair] using hne
    by_cases h01 : m₀ < m₁
    · refine {
        intermediateCarrier := hperiodic
        intermediateHmsos := hH
        axis := 0
        axis_cases := Or.inl rfl
        orientationPositive := false
        normalLevel := normalLevel
        fixedTransverse := fixedTransverse
        firstX₂ := m₀
        lastX₂ := m₁ - 1
        ordered := by omega
        wallFaces := ?_ }
      intro x₂ hx
      have hx := Finset.mem_Icc.mp hx
      constructor
      · change H (normalLevel - 1, x₂, fixedTransverse) = false
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          (normalLevel - 1) x₂ fixedTransverse]
        change decide (x₂ < m₀) = false
        exact decide_eq_false_iff_not.mpr (by omega)
      · change H ((normalLevel - 1, x₂, fixedTransverse) + TiltedIsing.unitVec 0) = true
        rw [show (normalLevel - 1, x₂, fixedTransverse) + TiltedIsing.unitVec 0 =
          (normalLevel, x₂, fixedTransverse) by simp [TiltedIsing.unitVec]]
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          normalLevel x₂ fixedTransverse]
        change decide (x₂ < m₁) = true
        exact decide_eq_true_iff.mpr (by omega)
    · have h10 : m₁ < m₀ := by
        rcases lt_or_gt_of_ne hne' with h | h
        · exact (h01 h).elim
        · exact h
      refine {
        intermediateCarrier := hperiodic
        intermediateHmsos := hH
        axis := 0
        axis_cases := Or.inl rfl
        orientationPositive := true
        normalLevel := normalLevel
        fixedTransverse := fixedTransverse
        firstX₂ := m₁
        lastX₂ := m₀ - 1
        ordered := by omega
        wallFaces := ?_ }
      intro x₂ hx
      have hx := Finset.mem_Icc.mp hx
      constructor
      · change H (normalLevel - 1, x₂, fixedTransverse) = true
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          (normalLevel - 1) x₂ fixedTransverse]
        change decide (x₂ < m₀) = true
        exact decide_eq_true_iff.mpr (by omega)
      · change H ((normalLevel - 1, x₂, fixedTransverse) + TiltedIsing.unitVec 0) = false
        rw [show (normalLevel - 1, x₂, fixedTransverse) + TiltedIsing.unitVec 0 =
          (normalLevel, x₂, fixedTransverse) by simp [TiltedIsing.unitVec]]
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          normalLevel x₂ fixedTransverse]
        change decide (x₂ < m₁) = false
        exact decide_eq_false_iff_not.mpr (by omega)
  · have haxis2 : axis = 2 := by
      rcases haxis with hzero | htwo
      · exact False.elim (haxis0 hzero)
      · exact htwo
    subst axis
    let m₀ := innerColumnMagnetization H (fixedTransverse, normalLevel - 1)
    let m₁ := innerColumnMagnetization H (fixedTransverse, normalLevel)
    have hne' : m₀ ≠ m₁ := by simpa [m₀, m₁, innerStackColumnPair] using hne
    by_cases h01 : m₀ < m₁
    · refine {
        intermediateCarrier := hperiodic
        intermediateHmsos := hH
        axis := 2
        axis_cases := Or.inr rfl
        orientationPositive := false
        normalLevel := normalLevel
        fixedTransverse := fixedTransverse
        firstX₂ := m₀
        lastX₂ := m₁ - 1
        ordered := by omega
        wallFaces := ?_ }
      intro x₂ hx
      have hx := Finset.mem_Icc.mp hx
      constructor
      · change H (fixedTransverse, x₂, normalLevel - 1) = false
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          fixedTransverse x₂ (normalLevel - 1)]
        change decide (x₂ < m₀) = false
        exact decide_eq_false_iff_not.mpr (by omega)
      · change H ((fixedTransverse, x₂, normalLevel - 1) + TiltedIsing.unitVec 2) = true
        rw [show (fixedTransverse, x₂, normalLevel - 1) + TiltedIsing.unitVec 2 =
          (fixedTransverse, x₂, normalLevel) by simp [TiltedIsing.unitVec]]
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          fixedTransverse x₂ normalLevel]
        change decide (x₂ < m₁) = true
        exact decide_eq_true_iff.mpr (by omega)
    · have h10 : m₁ < m₀ := by
        rcases lt_or_gt_of_ne hne' with h | h
        · exact (h01 h).elim
        · exact h
      refine {
        intermediateCarrier := hperiodic
        intermediateHmsos := hH
        axis := 2
        axis_cases := Or.inr rfl
        orientationPositive := true
        normalLevel := normalLevel
        fixedTransverse := fixedTransverse
        firstX₂ := m₁
        lastX₂ := m₀ - 1
        ordered := by omega
        wallFaces := ?_ }
      intro x₂ hx
      have hx := Finset.mem_Icc.mp hx
      constructor
      · change H (fixedTransverse, x₂, normalLevel - 1) = true
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          fixedTransverse x₂ (normalLevel - 1)]
        change decide (x₂ < m₀) = true
        exact decide_eq_true_iff.mpr (by omega)
      · change H ((fixedTransverse, x₂, normalLevel - 1) + TiltedIsing.unitVec 2) = false
        rw [show (fixedTransverse, x₂, normalLevel - 1) + TiltedIsing.unitVec 2 =
          (fixedTransverse, x₂, normalLevel) by simp [TiltedIsing.unitVec]]
        rw [innerColumnMagnetization_graph n Θ₁ Θ₂ M H hH hperiodic
          fixedTransverse x₂ normalLevel]
        change decide (x₂ < m₁) = false
        exact decide_eq_false_iff_not.mpr (by omega)

/-- The actual common faces of the row constructed from neighboring HMSOS columns are empty
or one interval, and the interval is represented by the repository's `StraightRow`
(the proof of Lemma 3.20 [`lem:sos-stack-cover`]). -/
theorem innerWallStackOfHmsosEdge_commonFaces
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ M) (H : Cube → Bool)
    (hH : IsHMSOSSurface H) (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (axis : Fin 3) (haxis : axis = 0 ∨ axis = 2)
    (normalLevel fixedTransverse : ℤ)
    (hne : innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).1 ≠
      innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).2) :
    innerStackCommonFaces φ.1
        (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
          normalLevel fixedTransverse hne) = ∅ ∨
      ∃ (lo hi : ℤ) (J : TiltedIsing.Impl.Lozenge.StraightRow), innerStackCommonFaces φ.1
          (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
            normalLevel fixedTransverse hne) = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection
          (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
            normalLevel fixedTransverse hne)
          (innerStackCommonFaces φ.1
            (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
              normalLevel fixedTransverse hne)) := by
  exact sosStackCover_innerStackIntersection n Θ₁ Θ₂ M φ H
    (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
      normalLevel fixedTransverse hne)

/-!
## `innerWallStackOfHmsosEdge`

### Adjacent inner sorting columns

```lean
def innerStackColumnPair (_H : Cube → Bool) (axis : Fin 3)
    (normalLevel fixedTransverse : ℤ) : Square × Square
```

* The inner intermediate reference is `H`.
* The normal axis and fixed transverse coordinates are `axis`, `normalLevel`, and
  `fixedTransverse`.
* The conclusion is the adjacent pair of transverse columns crossed by the wall bond.

### Constructed HMSOS wall stack

```lean
noncomputable def innerWallStackOfHmsosEdge
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ) (H : Cube → Bool)
    (hH : IsHMSOSSurface H) (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (axis : Fin 3) (haxis : axis = 0 ∨ axis = 2)
    (normalLevel fixedTransverse : ℤ)
    (hne : innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).1 ≠
      innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).2) :
    InnerWallStack n Θ₁ Θ₂ M H
```

* Source's periodic HMSOS intermediate surface: `H`, `hH`, and `hperiodic`.
* Source's row orientation and normal level: `axis`, `haxis`, `normalLevel`, and
  `fixedTransverse`.
* The nonempty neighboring-column height interval: `hne`.
* The constructed finite wall row, with endpoint spins certified throughout its interval:
  `InnerWallStack`, including `wallFaces`.

```text
'TiltedIsing.Impl.Sos.innerWallStackOfHmsosEdge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

### Common-face interval for a constructed row

```lean
theorem innerWallStackOfHmsosEdge_commonFaces
    (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (φ : PeriodicMonotoneReference n Θ₁ Θ₂ M) (H : Cube → Bool)
    (hH : IsHMSOSSurface H) (hperiodic : H ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (axis : Fin 3) (haxis : axis = 0 ∨ axis = 2)
    (normalLevel fixedTransverse : ℤ)
    (hne : innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).1 ≠
      innerColumnMagnetization H (innerStackColumnPair H axis normalLevel fixedTransverse).2) :
    innerStackCommonFaces φ.1
        (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
          normalLevel fixedTransverse hne) = ∅ ∨
      ∃ (lo hi : ℤ) (J : TiltedIsing.Impl.Lozenge.StraightRow), innerStackCommonFaces φ.1
          (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
            normalLevel fixedTransverse hne) = Finset.Icc lo hi ∧
        J.tiles = innerStackDiagonalProjection
          (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
            normalLevel fixedTransverse hne)
          (innerStackCommonFaces φ.1
            (innerWallStackOfHmsosEdge n Θ₁ Θ₂ M H hH hperiodic axis haxis
              normalLevel fixedTransverse hne))
```

* `φ` is the periodic monotone reference.
* `H`, `hH`, and `hperiodic` give the periodic HMSOS intermediate surface.
* `axis`, `haxis`, `normalLevel`, `fixedTransverse`, and `hne` identify a nonempty wall row
  between neighboring `x₂`-sorting columns.
* The conclusion is the empty-or-interval common-face alternative and its actual `StraightRow`.

```text
'TiltedIsing.Impl.Sos.innerWallStackOfHmsosEdge_commonFaces' depends on axioms:
  [propext, Classical.choice, Quot.sound]
```

`innerStackColumnPair` has no axioms; its body is the displayed coordinate pair.
-/

end TiltedIsing.Impl.Sos

end
