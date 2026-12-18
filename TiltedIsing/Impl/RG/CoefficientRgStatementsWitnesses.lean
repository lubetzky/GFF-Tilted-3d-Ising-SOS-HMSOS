-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgStatementsLocalLimit
public import TiltedIsing.Impl.RG.TemperatureIndexedFamily

/-! # Exact marked-tail clause of `thm:coefficient-rg`

The admissible family is temperature indexed
(`TemperatureIndexedFamily`, the `RG/TemperatureIndexedFamily.lean`); every
finite-torus object at temperature `β` is the one of the slice `F.slice β`.
The compact slope set is fixed first; the torus threshold
`n₀` is chosen after `β`. -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge
open MeasureTheory Filter Topology
open scoped BigOperators Classical

noncomputable section

local instance coefficientRgWitnessVerticesFintype (T : RGTorusShape) :
    Fintype (QuotientHexVertex (rgPeriodLattice T.basis)) := by
  letI : Finite (QuotientHexVertex (rgPeriodLattice T.basis)) := T.quotient_finite
  exact Fintype.ofFinite _

local instance coefficientRgWitnessMatchingsFintype (T : RGTorusShape) :
    Fintype (RGTorusPerfectEdgeMatching T) := Fintype.ofFinite _

/-! ### Temperature-indexed boundary data, -/

/-- A point of the common parameter range lies in the parameter range of
every temperature slice. -/
theorem coefficientRgMemSliceParameterRange {Ξ : Type} [TopologicalSpace Ξ]
    (F : TemperatureIndexedFamily Ξ) {ξ : Ξ} (hξ : ξ ∈ F.parameterRange) (β : ℝ) :
    ξ ∈ (F.slice β).parameterRange := by
  rw [F.parameterRange_eq β]
  exact hξ

/-- A compact slope set inside the common parameter range lies in the
parameter range of every temperature slice. -/
theorem coefficientRgSlopeMemSlice {F : TemperatureIndexedFamily (ℝ × ℝ)}
    {K : Set (ℝ × ℝ)} (hK : K ⊆ F.parameterRange)
    {p : ℝ × ℝ} (hp : p ∈ K) (β : ℝ) : p ∈ (F.slice β).parameterRange := by
  rw [F.parameterRange_eq β]
  exact hK hp

/-- The source premise of `def:rg-admissible` (Definition 4.3 [`def:rg-admissible`]: "We work with a collection of quotients of the hexagonal lattice
by period lattices `B_n ℤ²` ... The collection includes the diagonal tori") for the
diagonal tori of `thm:coefficient-rg` (i) (Theorem 5.1 [`thm:coefficient-rg`]), with the
temperature-dependent torus threshold (§4 [`sec:model-grassmann`]; Theorem 5.15 [`thm:torus-first-step`]): on a fixed neighbourhood `U` of the compact slope set, for all large
`β`, the slice at `β` contains every diagonal torus of period at least
`n₀(β)` whose winding ratios lie in `U`. -/
def CoefficientRgContainsDiagonalTori (F : TemperatureIndexedFamily (ℝ × ℝ))
    (K : Set (ℝ × ℝ)) : Prop :=
  ∃ U : Set (ℝ × ℝ), U ∈ 𝓝ˢ K ∧
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ U →
        (n, Θ₁, Θ₂) ∈ (F.slice β).diagonalTori

/-- A marked collection on every temperature slice, with the two marked
asymptotic controls of condition (W) holding along the active slices
(Definition 4.4 [`def:rg-witness`]). -/
structure CoefficientRgMarkedFamily (F : TemperatureIndexedFamily (ℝ × ℝ)) where
  slice : ∀ β : ℝ, RGMarkedWitnessBounds (F.slice β)
  epsilonMarked_tendsto_zero :
    Tendsto (fun β => (slice β).epsilonMarked β) atTop (𝓝 0)
  markedRadius_tendsto_top :
    Tendsto (fun β => (slice β).markedRadius β) atTop atTop

/-! ### Compact liquid weight sets, Remark 4.5 [`rem:rg-sources`]; Theorem 5.1 [`thm:coefficient-rg`] -/

/-- Coordinates `(a, b, c)` of positive liquid edge weights in `ℝ³`. -/
def coefficientRgLiquidWeightCoordinates (w : LiquidHoneycombWeights) : Fin 3 → ℝ :=
  fun i => if i = 0 then w.a else if i = 1 then w.b else w.c

/-- A fixed compact set of positive liquid edge weights, normalized by
`max_r ω_r = 1` (the normalization is part of `LiquidHoneycombWeights`).
Every element is strictly liquid, so the compact image lies in the open
liquid region (Remark 4.5 [`rem:rg-sources`]; Theorem 5.1 [`thm:coefficient-rg`]). -/
structure CoefficientRgCompactLiquidWeightSet where
  weights : Set LiquidHoneycombWeights
  coordinates_compact : IsCompact (coefficientRgLiquidWeightCoordinates '' weights)

/-- The exponential witness-tail assertion at one temperature slice, for
the canonical laws at every weight of the fixed compact set `W` and every
slope of `K`, and for the exact-sector laws. The sector nonemptiness witness
is returned as typing data for the normalized sector law, Theorem 5.1 [`thm:coefficient-rg`]. -/
def CoefficientRgMarkedTailBound
    (F : RGAdmissible (ℝ × ℝ))
    {β : ℝ} (hβ : β ∈ F.betaRange)
    (K : Set (ℝ × ℝ)) (hKsubset : K ⊆ F.parameterRange)
    (W : CoefficientRgCompactLiquidWeightSet)
    (marked : RGMarkedWitnessBounds F) (C c : ℝ) (n₀ : ℕ) : Prop :=
  (∀ T (hT : T ∈ F.tori), n₀ ≤ (T.scale : ℕ) →
    ∀ θ : ℝ × ℝ, (hθ : θ ∈ K) →
    ∀ w ∈ W.weights,
      ∃ hne : Nonempty (RGTorusPerfectEdgeMatching T),
        ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
          ∀ s : ℕ, 1 ≤ s →
            coefficientRgPMFEventMass
              (coefficientRgCanonicalLaw F hβ (hKsubset hθ) T hT w hne)
              (fun M => coefficientRgMarkedTailEvent marked hβ
                (hKsubset hθ) T hT x s M) ≤
                C * Real.exp (-c * max (s : ℝ) (F.fatSize β))) ∧
  (∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
    (hθ : (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K) →
    (hdiag : (n, Θ₁, Θ₂) ∈ F.diagonalTori) →
    let θ : ℝ × ℝ := (((Θ₁ : ℕ) : ℝ) / (n : ℕ),
      ((Θ₂ : ℕ) : ℝ) / (n : ℕ))
    let hξ : θ ∈ F.parameterRange := hKsubset hθ
    let T := coefficientRgSelectedDiagonalTorus F n Θ₁ Θ₂ hdiag
    ∃ hk : ∃ M : RGTorusPerfectEdgeMatching T,
      rgTorusPerfectMatchingOrientationCounts M =
        coefficientRgDiagonalCounts n Θ₁ Θ₂,
      ∀ x : QuotientHexVertex (rgPeriodLattice T.basis),
        ∀ s : ℕ, 1 ≤ s →
          coefficientRgPMFEventMass
            (coefficientRgSectorLaw F hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              (coefficientRgDiagonalCounts n Θ₁ Θ₂) hk)
            (fun M => coefficientRgMarkedTailEvent marked hβ hξ T
              (coefficientRgSelectedDiagonalTorus_mem F n Θ₁ Θ₂ hdiag)
              x s M) ≤ C * Real.exp (-c * max (s : ℝ) (F.fatSize β)))

/-- Conclusion (iii) of `thm:coefficient-rg` (Theorem 5.1 [`thm:coefficient-rg`]) and
the proof of Theorem 5.1 [`thm:coefficient-rg`] (§5.8 [`sec:rg-proof-completion`]). The compact slope set, the
fixed compact set of liquid weights and the marked family precede the
constants `C, c` and the temperature threshold `β₀`; the torus threshold
`n₀ = n₀(β, K)` is chosen after `β`. The bound is uniform in
the root, the size threshold, the slope in `K` and the weight in `W`. -/
def CoefficientRgMarkedTailCompletionStatement
    (F : TemperatureIndexedFamily (ℝ × ℝ)) (K : Set (ℝ × ℝ))
    (_hK : TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
    (hKrange : K ⊆ F.parameterRange) : Prop :=
  ∀ (W : CoefficientRgCompactLiquidWeightSet) (marked : CoefficientRgMarkedFamily F),
    ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
      ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
        ∃ n₀ : ℕ,
          CoefficientRgMarkedTailBound (F.slice β) hβ K
            (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W
            (marked.slice β) C c n₀

end

end TiltedIsing.Impl.RG

/-! ## `CoefficientRgMarkedTailCompletionStatement`

Verbatim Lean statement:

```lean
def CoefficientRgMarkedTailCompletionStatement
 (F: TemperatureIndexedFamily (ℝ × ℝ)) (K: Set (ℝ × ℝ))
 (_hK: TiltedIsing.Impl.Lozenge.CompactPositiveSlopes K)
 (hKrange: K ⊆ F.parameterRange): Prop :=
 ∀ (W: CoefficientRgCompactLiquidWeightSet) (marked: CoefficientRgMarkedFamily F),
 ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
 ∀ β : ℝ, β₀ ≤ β → (hβ : β ∈ (F.slice β).betaRange) →
 ∃ n₀ : ℕ,
 CoefficientRgMarkedTailBound (F.slice β) hβ K
 (fun _ hp => coefficientRgSlopeMemSlice hKrange hp β) W
 (marked.slice β) C c n₀
```

Source: Theorem 5.1 [`thm:coefficient-rg`] (conclusion (iii)), Definition 4.4 [`def:rg-witness`]
(condition (W)), §5.8 [`sec:rg-proof-completion`] (the proof of Theorem 5.1 [`thm:coefficient-rg`]).

* `F: TemperatureIndexedFamily` — : the torus collection may
 depend on `β`; the slice `F.slice β` supplies every finite-torus object at
 `β`. (`CoefficientRgContainsDiagonalTori` is a premise of the parent statement.)
* `K, hK, hKrange` — "Fix a compact set `K ⊂ {ρ ∈ (0,1)³ : ∑ρ_r = 1}`" (Theorem 5.1 [`thm:coefficient-rg`]), fixed first.
* `∀ W` — "the canonical laws at liquid weights in a fixed compact set"
 (Theorem 5.1 [`thm:coefficient-rg`]) is a UNIVERSAL statement over a fixed compact set of liquid
 weights: the constants are chosen after `W` and the bound holds for every
 `w ∈ W`. The densitywise weights of
 conclusion (i) are a separate existential in the parent statement.
* `∀ marked` — the marked collection of condition (W) precedes all
 constants, since its asymptotic controls carry no rate.
* `∃ C c β₀` before `∀ β` — "For sufficiently large `β`, the following hold uniformly for `ρ ∈ K`" (Theorem 5.1 [`thm:coefficient-rg`]); `C, c` do not depend on `β`.
* `∃ n₀` AFTER `∀ β` — "for all sufficiently large tori" (Theorem 5.1 [`thm:coefficient-rg`]); make `n₀ = n₀(β, K)` (NOTE 14:40 (a)).
* `CoefficientRgMarkedTailBound` — both laws, all roots `x` and thresholds
 `s ≥ 1`, all slopes of `K` and weights of `W`; noncontractible witnesses
 are included because membership in the marked collection does not see
 contractibility (Theorem 5.1 [`thm:coefficient-rg`]).
-/

end
