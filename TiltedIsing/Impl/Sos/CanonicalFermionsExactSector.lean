-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsSignedExpansion

/-! # Exact fixed-sector SOS generating function
§4.2 [`sec:sos-canonical`]. The completion identity in the
conclusion identifies the finite matching weights with complete physical
SOS history partitions. The honeycomb-parity input is used only for the sign cancellation. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open Filter Topology TiltedIsing.Impl.Dimers
open scoped Classical
noncomputable section

/-- The matching source expectation on the physical sector. The weights
are the literal SOS completion; the source node below proves they are
exactly the physical two-step fiber partitions, §4.2 [`sec:sos-canonical`]. -/
def sosCanonicalNu (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (A : PeriodicTile n Θ₁ Θ₂ → ℂ) : ℂ :=
  sosCanonicalPhysicalSourceSum K hK B (fun M => exactSectorMatchingSource M A) /
    sosCanonicalPhysicalSourceSum K hK B (fun _ => 0)

/-- Exact SOS fixed-sector coefficient ratio, including nonvanishing
and the identification of its polynomial with the actual Berezin integral.
Conditional on the mixed-envelope statement and exactly the honeycomb-parity input. -/
theorem sosCanonicalFermions_exactSector_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) (hInput : HoneycombTorusParitySignInput)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
      ((Θ₁ : ℝ)/(n : ℝ), (Θ₂ : ℝ)/(n : ℝ)) ∈ K →
      ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
      (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
        sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
          ∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) ∧
      (∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
        let w := fun r => (ω r : ℂ)
        let k := exactSectorTargetExponent n Θ₁ Θ₂
        (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ≠ 0 ∧
        ∀ A : PeriodicTile n Θ₁ Θ₂ → ℂ,
          sosCanonicalNu K hK B A =
            (sosCanonicalSectorPolynomial K hK B (fun M => exactSectorMatchingSource M A) w).coeff k /
              (sosCanonicalSectorPolynomial K hK B (fun _ => 0) w).coeff k ∧
          ∀ y : Fin 3 → ℂ, y 0 = 1 →
            sosCanonicalBerezin K hK B ω y A =
              MvPolynomial.eval (fun i : Fin 2 => y i.succ)
                (sosCanonicalSectorPolynomial K hK B
                  (fun M => exactSectorMatchingSource M A) w)) := by
  filter_upwards [sosCanonicalFermions_completionIdentity_of_mixedEnvelopes hMixed K hK,
    sosCanonicalSectorCoefficientRatio_of_mixedEnvelopes hMixed hInput K hK,
    sosCanonicalSectorPolynomial_eval hMixed K hK] with β hc hr he
  obtain ⟨Nc, hc⟩ := hc
  obtain ⟨Nr, hr⟩ := hr
  obtain ⟨Ne, he⟩ := he
  refine ⟨max Nc (max Nr Ne), ?_⟩
  intro n Θ₁ Θ₂ hn hs B
  have hnc := (le_max_left Nc (max Nr Ne)).trans hn
  have hnr := (le_max_left Nr Ne).trans ((le_max_right Nc (max Nr Ne)).trans hn)
  have hne := (le_max_right Nr Ne).trans ((le_max_right Nc (max Nr Ne)).trans hn)
  refine ⟨(hc n Θ₁ Θ₂ hnc hs B).2, ?_⟩
  intro ω hω
  have hratio := hr n Θ₁ Θ₂ hnr hs B ω hω
  refine ⟨hratio.1, ?_⟩
  intro A
  exact ⟨(hratio.2 (fun M => exactSectorMatchingSource M A)).symm,
    fun y hy => he n Θ₁ Θ₂ hne hs B ω hω y hy A⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `sosCanonicalNu`

```lean
def sosCanonicalNu (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (A: PeriodicTile n Θ₁ Θ₂ → ℂ): ℂ
```

### `sosCanonicalFermions_exactSector_of_mixedEnvelopes`

```lean
theorem sosCanonicalFermions_exactSector_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement) (hInput: HoneycombTorusParitySignInput)
 (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K):
 ∀ᶠ β : ℝ in atTop, ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n: ℕ) →
 ((Θ₁ : ℝ)/(n: ℝ), (Θ₂ : ℝ)/(n: ℝ)) ∈ K →
 ∀ B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
 (∀ (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1),
 sosCanonicalCompletion K hK B (physicalFootprintReference φ hφ).matching.descend =
 ∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ, ENNReal.ofReal (Real.exp (-β * h.excess))) ∧
 (∀ (ω : Fin 3 → ℝ), (∀ r, 0 < ω r) →
 let w
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/

/-!

## Source clause map — `thm:history-rg-input#exact-sector`

* §4.2 [`sec:sos-canonical`]: `sosCanonicalBerezin` uses the actual canonical SOS coordinate coefficient; `sosCanonicalSectorPolynomial_eval` proves the signed polynomial is its Berezin generating function.
*: `hInput: HoneycombTorusParitySignInput` is exactly the frozen honeycomb-parity input (`External/HoneycombTorusParitySign.lean`); it is used by the fixed-count sign factorization. Neither the weighted-bulk input nor the free-liquid input is used.
* Conditional scope: `hMixed: SosMixedEnvelopesStatement` is exactly the requested added internal condition. The helper remains mixed-envelope-conditional and conditional on the honeycomb-parity input.
* Standing compact slopes and source scales: `K,hK`, eventual β, subsequent `n₀`, all n, Θ₁, Θ₂ and B, with slope membership as printed/.
* All edge sources are the universal A. The observable is `sosCanonicalNu`, the standing normalized restriction of the completion to the prescribed counts (§4 [`sec:model-grassmann`]). Its first conclusion identifies every physical reference weight with the literal complete SOS two-step partition.
* The target exponents are `exactSectorTargetExponent`, exactly `(n Θ₂,n²)` after y₁=1. The ratio equality and its independently proved nonzero denominator are the next conjuncts.
* Arbitrary twists, including singular matrices: the universal y with y₁=1 in the final polynomial/Berezin equality; no inverse, determinant nonvanishing or nonsingularity premise occurs.
-/
