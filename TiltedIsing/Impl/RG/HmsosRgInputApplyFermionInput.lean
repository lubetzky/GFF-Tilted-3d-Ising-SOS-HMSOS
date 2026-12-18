-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.HmsosRgAdmissible
public import TiltedIsing.Impl.RG.PropFermionInput

/-!
# Apply the RG fermion-input proposition to HMSOS

The normalized-liquid-weight Grassmann clause in §4 [`sec:model-grassmann`]. The assembled HMSOS coefficient family is an `RGAdmissible`
family, so the generic fermion-input theorem applies on its eventual beta range.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

/-- The conclusion type of the torus formulation of `prop:fermion-input`,
written as a type so the HMSOS application can retain its full source
statement without treating a theorem constant as a proposition. -/
def HmsosRgFermionInputConclusion {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) : Prop :=
  propFermionInputTorusCoefficientSourceProperty D β hβ ξ hξ ∧
    (∀ (T : RGTorusShape) (P : RGTorusPattern T),
      (rgTorusPatternSupport P).card = 2 * rgTorusPatternSize P) ∧
    ((∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1)
        (A : RGTorusEdgeOrbit T → ℂ)
        (v : TiltedIsing.Impl.Lozenge.QuotientHexVertex
          (rgPeriodLattice T.basis)) (t : ℂ),
        rgBerezin D β hβ ξ hξ T hT w y hy (rgTorusSourceShift A v t) =
          Complex.exp t * rgBerezin D β hβ ξ hξ T hT w y hy A) ∧
      (∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) (hy : y 0 = 1),
        AnalyticOnNhd ℂ (fun A : RGTorusEdgeOrbit T → ℂ =>
          rgBerezin D β hβ ξ hξ T hT w y hy A) Set.univ)) ∧
    (∀ C : RGCoefficientSplitCertificate D β hβ ξ hξ,
      ∀ (T : RGTorusShape) (hT : T ∈ D.tori)
        (root : TiltedIsing.Impl.Lozenge.QuotientHexVertex (rgPeriodLattice T.basis))
        (m : ℕ),
        ((rgTorusRootedPatterns T root m
          (fun P => C.torusFatPart T hT P ≠ 0)).ncard : ℝ) ≤
          Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ)))

/-- Clause (iii) of `prop:fermion-input` (Proposition 4.6 [`prop:fermion-input`]): the rooted labelled count of the
patterns with nonzero fat coefficient is at most `e^{(ε_β + C/n) m}` (`m` the number of dimers,
`m ≤ |S|`). It follows from the `fat` support clause of the coefficient certificate and the
rooted-count bound of the admissible family; it holds for every coefficient certificate. -/
theorem rgFatRootedCount_of_certificate {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (β : ℝ) (hβ : β ∈ D.betaRange)
    (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (C : RGCoefficientSplitCertificate D β hβ ξ hξ)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (root : TiltedIsing.Impl.Lozenge.QuotientHexVertex (rgPeriodLattice T.basis)) (m : ℕ) :
    ((rgTorusRootedPatterns T root m (fun P => C.torusFatPart T hT P ≠ 0)).ncard : ℝ) ≤
      Real.exp ((D.epsilon β + D.shapeConstant / ((T.scale : ℕ) : ℝ)) * (m : ℝ)) := by
  have hsubset : rgTorusRootedPatterns T root m (fun P => C.torusFatPart T hT P ≠ 0) ⊆
      rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P) :=
    fun P hP => ⟨hP.1, C.torus_fat_support T hT P hP.2.1, hP.2.2⟩
  have hcount := Set.ncard_le_ncard hsubset (Set.toFinite _)
  have hcast : ((rgTorusRootedPatterns T root m (fun P => C.torusFatPart T hT P ≠ 0)).ncard : ℝ)
      ≤ ((rgTorusRootedPatterns T root m (fun P => D.torusFat β ξ T hT P)).ncard : ℝ) := by
    exact_mod_cast hcount
  exact hcast.trans (D.torus_fat_root_count β hβ ξ hξ T hT root m)

/-- The full eventually-large-temperature source type for the applied
fermion-input conclusion. -/
def HmsosRgInputApplyConclusion
    (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K) : Prop :=
  ∀ᶠ β : ℝ in Filter.atTop,
    ∃ hβ : β ∈ (hmsosRgAdmissible K hK).betaRange,
      HmsosRgFermionInputConclusion (hmsosRgAdmissible K hK) β hβ () (by
        change () ∈ Set.univ
        simp)

/-- `thm:history-rg-input#apply-fermion-input`, §4 [`sec:model-grassmann`]. For every
compact positive slope range and all sufficiently large inverse temperatures,
the actual HMSOS `RGAdmissible` family satisfies the full torus form of
`prop:fermion-input`. Its `LiquidHoneycombWeights` argument carries the
positive normalized liquid weights required in the source. -/
theorem hmsosRgInput_applyFermionInput
    (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K) :
    HmsosRgInputApplyConclusion K hK := by
  filter_upwards [Filter.eventually_ge_atTop (hmsosRgVerifiedCore K hK).betaThreshold]
    with β hβ
  have hβD : β ∈ (hmsosRgAdmissible K hK).betaRange := by
    change β ∈ Set.Ici (hmsosRgVerifiedCore K hK).betaThreshold
    exact hβ
  have hξ : () ∈ (hmsosRgAdmissible K hK).parameterRange := by
    change () ∈ Set.univ
    simp
  obtain ⟨h1, h2, h3⟩ := propFermionInput (hmsosRgAdmissible K hK) β hβD () hξ
  exact ⟨hβD, h1, h2, h3, fun C T hT root m =>
    rgFatRootedCount_of_certificate (hmsosRgAdmissible K hK) β hβD () hξ C T hT root m⟩

/-!
## Statement — `thm:history-rg-input#apply-fermion-input`

Lean statement, verbatim:

```lean
theorem hmsosRgInput_applyFermionInput
    (K : Set (ℝ × ℝ))
    (hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K) :
    HmsosRgInputApplyConclusion K hK
```

* Source hypothesis: `K` and `hK` are the compact set of positive physical
  slopes; normalized positive liquid weights are quantified as
  `LiquidHoneycombWeights` inside `HmsosRgFermionInputConclusion`.
* Source quantifier: `∀ᶠ β : ℝ in atTop` is the sufficiently-large-
  temperature clause; for each such `β`, the witness `hβ` places it in the
  verified core's beta range.
* Source quantifiers: for each allowed `β`, the parameter `ξ` is the singleton
  `()`, and `hξ` proves membership in the singleton parameter range; all torus
  shapes, patterns, liquid twists, edge sources, and quotient vertices are
  quantified by `HmsosRgFermionInputConclusion`.
* Conclusion, thin/fat bounds: the first conjunct is
  `propFermionInputTorusCoefficientSourceProperty`; its coefficient
  certificate contains the bounds and torus entropy correction.
* Conclusion, support balance: the second conjunct states the exact
  two-triangles-per-lozenge support cardinality.
* Conclusion, source covariance and analyticity: the third conjunct gives the
  exact vertex gauge shift identity and analyticity of the full Berezin
  generating function on the complete finite source space.
* Conclusion, clause (iii) (rooted labelled count of the `fat` supports, Proposition 4.6 [`prop:fermion-input`]): the fourth conjunct states, for every coefficient certificate `C`,
  every torus shape, root and size `m`, that the rooted patterns of size `m` with nonzero fat
  coefficient number at most `exp((ε_β + C/n) m)`, with `C` the family's `shapeConstant` and `n`
  the torus scale; `rgFatRootedCount_of_certificate` proves it from `C.torus_fat_support` and
  `D.torus_fat_root_count`. The source writes the exponent with `|S| = 2m ≥ m`, so this is the
  stronger form. The labels are the labelled patterns `RGTorusPattern T`.
* Constant scope: all rate, fatness, rooted-count, and common-bulk constants
  are those carried by the verified core's `RGAdmissible` certificate and the
  generic `propFermionInput` conclusion.

-/

end TiltedIsing.Impl.RG

end
