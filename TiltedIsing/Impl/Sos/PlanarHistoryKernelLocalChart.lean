-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryKernelComparison
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalSectorChart
public import TiltedIsing.Impl.Sos.PlanarHistoryCanonicalCoefficients

/-! # Uniform common chart for a restricted SOS kernel.
The period threshold is chosen after
β and the fixed local radius, before every reference or decoration. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open scoped Classical
noncomputable section

/-- A bounded local tiling window has a uniformly bounded physical face
box, including when the allowed pattern window is empty. -/
theorem sosKernelWindow_faceBox {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Ω : Finset (HexVertex × HexVertex)) (center : DiagonalPoint) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
      periodDistance true (triangleCenter a.2) center ≤ r) :
    ∃ L U : Fin 3 → ℤ,
      (∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
        ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
      ∀ j, ((U j-L j : ℤ) : ℝ) ≤ 30*r+31 := by
  let A := (planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Ω).toFinset
  by_cases hA : A.Nonempty
  · refine ⟨planarHistory_faceBoxLower A hA, planarHistory_faceBoxUpper A hA, ?_, ?_⟩
    · intro q hq j
      exact planarHistory_faceBox_bounds A hA q
        ((planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Ω).mem_toFinset.mpr hq) j
    · apply planarHistory_faceBox_width A hA (30*r+31)
      intro q hq s hs j
      have hq' := (planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Ω).mem_toFinset.mp hq
      have hs' := (planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Ω).mem_toFinset.mp hs
      exact planarHistory_face_coordinate_width_of_centroid_bounds (planarHistory_reference φ hφ)
        center r q s hq'.1 hs'.1 (hb _ hq'.2).1 (hb _ hs'.2).1 j
  · refine ⟨fun _ => 0, fun _ => 0, ?_, ?_⟩
    · intro q hq
      exact False.elim (hA ⟨q, (planarHistory_patternFaces_finite (planarHistory_reference φ hφ) Ω).mem_toFinset.mpr hq⟩)
    · intro j
      simp only [sub_self, Int.cast_zero]
      linarith

/-- Source period quantifiers construct all chart and embedding data
uniformly, before a reference, finite window or history is chosen. -/
theorem sosRestrictedKernel_commonChart (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (β r : ℝ) (hr : 0 ≤ r) :
    ∃ N : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
        (Ω : Finset (HexVertex × HexVertex)) (center : DiagonalPoint),
      (∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
        periodDistance true (triangleCenter a.2) center ≤ r) →
      ∃ (L U : Fin 3 → ℤ) (G : PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U),
        (∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
          ∀ j : Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
        6*(r+historyRadius β+10) < (n : ℝ) := by
  let c := sosCanonicalSlopeLower K hK
  have hc := (sosCanonicalSlopeLower_properties K hK).1
  let D := max ((30*r+45)/c) (6*(r+historyRadius β+10))
  refine ⟨⌈D⌉₊+1, ?_⟩
  intro n Θ₁ Θ₂ hn hs φ hφ Ω center hb
  have hnR : D < (n : ℝ) := (Nat.le_ceil D).trans_lt (by
    exact_mod_cast (show ⌈D⌉₊ < (n : ℕ) by omega))
  have hwidth : 30*r+31+14 < c*(n : ℝ) := by
    have hh := (div_lt_iff₀ hc).mp ((le_max_left _ _).trans_lt hnR)
    linarith
  have htube := (le_max_right _ _).trans_lt hnR
  have hslope := (sosCanonicalSlopeLower_properties K hK).2.2 _ hs
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast n.pos
  have hθ₁ := (le_div_iff₀ hnpos).mp hslope.1
  have hθ₂ := (le_div_iff₀ hnpos).mp hslope.2
  obtain ⟨L, U, hbox, hw⟩ := sosKernelWindow_faceBox φ hφ Ω center r hr hb
  exact ⟨L, U, planarHistory_boxCopyGeometry n Θ₁ Θ₂ c hc
    (sosCanonicalSlopeLower_properties K hK).2.1 hθ₁ hθ₂ L U (30*r+31) hw hwidth, hbox, htube⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosKernelWindow_faceBox`

```lean
theorem sosKernelWindow_faceBox {n Θ₁ Θ₂ : ℕ+}
 (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Ω : Finset (HexVertex × HexVertex)) (center: DiagonalPoint) (r: ℝ) (hr: 0 ≤ r)
 (hb: ∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r):
 ∃ L U: Fin 3 → ℤ,
 (∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
 ∀ j, ((U j-L j: ℤ): ℝ) ≤ 30*r+31
```

### `sosRestrictedKernel_commonChart`

```lean
theorem sosRestrictedKernel_commonChart (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (β r: ℝ) (hr: 0 ≤ r):
 ∃ N: ℕ, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
 (Ω : Finset (HexVertex × HexVertex)) (center: DiagonalPoint),
 (∀ a ∈ Ω, periodDistance true (triangleCenter a.1) center ≤ r ∧
 periodDistance true (triangleCenter a.2) center ≤ r) →
 ∃ (L U: Fin 3 → ℤ) (G: PlanarHistoryBoxCopyGeometry n Θ₁ Θ₂ L U),
 (∀ q ∈ {q ∈ orientedReferenceFaces φ.1 | SosFinitePlanarHistory.faceTile q ∈ Ω},
 ∀ j: Fin 3, L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j) ∧
 6*(r+historyRadius β+10) < (n: ℝ)
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/
