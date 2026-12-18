-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.CanonicalFermionsPlanarBounds
public import TiltedIsing.Impl.Sos.CanonicalFermionsSourceBounds
public import TiltedIsing.Impl.Sos.CanonicalFermionsSourceAlgebra
public import TiltedIsing.Impl.Sos.CanonicalFermionsBulkWindow

/-! # The four SOS fermion coefficient and source properties
§4.2 [`sec:sos-canonical`], with the specification at Proposition 4.6 [`prop:fermion-input`].
The native planar and torus pattern carriers retain actual orientations;
`CanonicalFermionsRGCarriers` supplies the generic RG edge-orbit adapters.
All internal histories are summed before any coefficient estimate. -/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.RG
open TiltedIsing.Impl.Dimers TiltedIsing.Impl.Grassmann Filter Topology
open scoped Classical
noncomputable section
local instance grassmannBoundsSites (n Θ₁ Θ₂ : ℕ+) : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
local instance grassmannBoundsTileFintype (n Θ₁ Θ₂ : ℕ+) : Fintype (PeriodicTile n Θ₁ Θ₂) := Fintype.ofFinite _
local instance grassmannBoundsTileEq (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- The source's four properties, on the actual physical SOS coefficients.
Absolute constants are scoped in each bound before every geometric datum;
all rates tend to zero and can be simultaneously enlarged by their finite sum.
The torus entropy clause includes the required size/geometry and correction.
The planar clauses have no period correction. -/
structure SosCanonicalGrassmannBounds : Prop where
  thinRate : Tendsto (fun β : ℝ => Real.exp (-(1/8:ℝ)*β^(2/5:ℝ))) atTop (𝓝 0)
  fatRate : ∀ C : ℝ, Tendsto (fun β : ℝ => C*Real.exp (-β/64)/2) atTop (𝓝 0)
  minimumSize : Tendsto (fun β : ℝ => 2*Real.sqrt β) atTop atTop
  radius : Tendsto historyRadius atTop atTop
  fieldCount : ∀ P : SosPlanarHistoryPattern, (rgPlanarPatternSupportFinset P.toRG).card = 2*P.tiles.card
  planarLabelled : ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : SosPlanarHistoryPattern) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
      (∀ r, ‖y r‖ = 1) →
      ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.1 w y 0‖ ≤
        Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.tiles.card:ℕ):ℝ)) ∧
      ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.2 w y 0‖ ≤
        Real.exp ((C*Real.exp (-β/64)/2)*((2*P.tiles.card:ℕ):ℝ))
  planarGeometry : ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β/2),
    ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P : SosPlanarHistoryPattern), (sosPlanarEnlargedParts β P).2.2 ≠ 0 →
      2*Real.sqrt β < (P.tiles.card : ℝ) ∧
      IsFat (coveredRegion (P.tiles : Set _)) ⟨η β,hη⟩ ⟨historyRadius β/2,hr⟩
  planarEntropy : ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
    ∀ (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (root : HexVertex) (s : ℕ+),
      (sosPlanarRootedFatFamily β root s).Finite ∧
      ((sosPlanarRootedFatFamily β root s).ncard : ℝ) ≤ Real.exp (e β*(s:ℝ))
  torusEntropy : ∃ (C : ℝ) (η e : ℝ → ℝ), 0 < C ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K),
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β/2) (N : ℕ),
    ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) → ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
    ∀ B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
    (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
      (sosCanonicalCoefficients K hK B P).1 =
        (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2 ∧
      (sosCanonicalCoefficients K hK B P).1 ≤ ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card)) ∧
      (sosCanonicalCoefficients K hK B P).2.1 ≤ ENNReal.ofReal (Real.exp (-(1/4:ℝ)*β^(2/5:ℝ)*P.card)) ∧
      (sosCanonicalCoefficients K hK B P).2.2 ≤ ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card))) ∧
    (∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
      ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
      (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
      2*Real.sqrt β < (P.card:ℝ) ∧
      IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _) ⟨η β,hη⟩ ⟨historyRadius β/2,hr⟩) ∧
    (∀ (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
      Finite (sosCanonicalRootedFatPatterns K hK B root s) ∧
      (Nat.card (sosCanonicalRootedFatPatterns K hK B root s):ℝ) ≤ Real.exp ((e β+1/(n:ℝ))*(s:ℝ)))
  torusSources : ∃ C : ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
    ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
      (n Θ₁ Θ₂ : ℕ+) (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
      (P F : Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ),
      (∀ r, 0 < ω r ∧ ω r ≤ 1) → ∀ (y : Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
      ∀ (A : PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
      (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) → (∀ e ∈ P, e ∉ F → A e = 0) →
      let a := sosCanonicalCoefficients K hK B P
      ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
        Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.card:ℕ):ℝ))*Real.exp (ρ*(P∩F).card) ∧
      ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
        Real.exp ((C*Real.exp (-β/64)/2)*((2*P.card:ℕ):ℝ))*Real.exp (ρ*(P∩F).card)
  torusAlgebra : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (H A : Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) × Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) → ℂ),
    HmsosPatternAlgebraSourceProperty (exactSectorBipartiteGraph n Θ₁ Θ₂)
      (sosCanonicalCoordinateCoefficient K hK B) H A
  planarAlgebra : ∀ (m : ℕ) (G : FiniteBipartiteGraph m) (b u : Fin m ↪ HexCoord)
    (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (H A : Fin (m+m) × Fin (m+m) → ℂ),
    HmsosPatternAlgebraSourceProperty (completeWindowGraph (m+m)) (sosBulkWindowCoefficient G b u β Ω) H A
  torusEntire : ∀ (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ) (y : Fin 3 → ℂ),
    Differentiable ℂ (fun A : PeriodicTile n Θ₁ Θ₂ → ℂ =>
      exactSectorInteractionScalar (sosCanonicalCoefficients K hK B P).1 P ω y A)
  entire : ∀ (β : ℝ) (P : RGPlanarPattern) (a : ENNReal) (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ),
    Differentiable ℂ (fun A => sosRGPlanarLabelledScalar β P a w y A)

/-- All four source properties for the actual SOS coefficient families.
The only additional premise is exactly `SosMixedEnvelopesStatement`.
No external input is used by these finite coefficient/source statements. -/
theorem sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes
    (hMixed : SosMixedEnvelopesStatement) : SosCanonicalGrassmannBounds := by
  refine ⟨?_, ?_, ?_, ?_, sosPlanarHistoryPattern_fieldCount, sosCanonicalPlanarLabelledBounds,
    sosPlanarEnlargedParts_fatGeometry_of_mixedEnvelopes hMixed, sosPlanarRootedFatFamily_count,
    sosCanonicalFermions_entropyCombination_of_mixedEnvelopes hMixed,
    sosCanonicalFermions_sourceBounds_of_mixedEnvelopes hMixed,
    sosCanonicalFermions_finiteSourceAlgebra_of_mixedEnvelopes hMixed, ?_, sosCanonicalInteraction_entire, sosRGPlanarLabelledScalar_entire⟩
  · exact Real.tendsto_exp_atBot.comp
      ((tendsto_const_mul_atBot_of_neg (by norm_num : (-(1/8:ℝ)) < 0)).2
        (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/5)))
  · intro C
    have hh := ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<64))).const_mul C).div_const 2
    simpa only [Function.comp_def, id_eq, neg_div, mul_zero, zero_div] using hh
  · exact (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<2)).2 Real.tendsto_sqrt_atTop
  · exact witnessPowerScale_atTop (by norm_num)
  · intro m G b u β Ω H A
    let c := sosBulkWindowCoefficient G b u β Ω
    obtain ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount⟩ := patternAlgebra
      (completeWindowGraph (m+m)) c H A
    refine ⟨hBerezin, hPhase, hTaylor, hMonomial, hIntegral, hCount, ?_⟩
    intro P F ρ hρ hA hzero
    exact hmsosPatternSourceCoefficient_norm_le c P H A F ρ hA hzero

end
end TiltedIsing.Impl.Sos
end

/-!
## Remaining downstream

The statements below are verbatim in the enclosing namespace and section
context of this module. Definitions retain the literal bodies given above.
Construction helpers are not separately registered source nodes.

### `SosCanonicalGrassmannBounds`

```lean
structure SosCanonicalGrassmannBounds: Prop where
 thinRate: Tendsto (fun β : ℝ => Real.exp (-(1/8:ℝ)*β^(2/5:ℝ))) atTop (𝓝 0)
 fatRate: ∀ C: ℝ, Tendsto (fun β : ℝ => C*Real.exp (-β/64)/2) atTop (𝓝 0)
 minimumSize: Tendsto (fun β : ℝ => 2*Real.sqrt β) atTop atTop
 radius: Tendsto historyRadius atTop atTop
 fieldCount: ∀ P: SosPlanarHistoryPattern, (rgPlanarPatternSupportFinset P.toRG).card = 2*P.tiles.card
 planarLabelled: ∃ C: ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: SosPlanarHistoryPattern) (w: LiquidHoneycombWeights) (y: Fin 3 → ℂ),
 (∀ r, ‖y r‖ = 1) →
 ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.1 w y 0‖ ≤
 Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.tiles.card:ℕ):ℝ)) ∧
 ‖sosRGPlanarLabelledScalar β P.toRG (sosPlanarEnlargedParts β P).2.2 w y 0‖ ≤
 Real.exp ((C*Real.exp (-β/64)/2)*((2*P.tiles.card:ℕ):ℝ))
 planarGeometry: ∃ η : ℝ → ℝ, Tendsto η atTop (𝓝 0) ∧
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β/2),
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: SosPlanarHistoryPattern), (sosPlanarEnlargedParts β P).2.2 ≠ 0 →
 2*Real.sqrt β < (P.tiles.card: ℝ) ∧
 IsFat (coveredRegion (P.tiles: Set _)) ⟨η β,hη⟩ ⟨historyRadius β/2,hr⟩
 planarEntropy: ∃ e: ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (root: HexVertex) (s: ℕ+),
 (sosPlanarRootedFatFamily β root s).Finite ∧
 ((sosPlanarRootedFatFamily β root s).ncard: ℝ) ≤ Real.exp (e β*(s:ℝ))
 torusEntropy: ∃ (C: ℝ) (η e: ℝ → ℝ), 0 < C ∧ Tendsto η atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 0) ∧
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K),
 ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr: 0 < historyRadius β/2) (N: ℕ),
 ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n:ℕ) → ((Θ₁:ℝ)/(n:ℝ),(Θ₂:ℝ)/(n:ℝ)) ∈ K →
 ∀ B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β,
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 (sosCanonicalCoefficients K hK B P).1 =
 (sosCanonicalCoefficients K hK B P).2.1 + (sosCanonicalCoefficients K hK B P).2.2 ∧
 (sosCanonicalCoefficients K hK B P).1 ≤ ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.1 ≤ ENNReal.ofReal (Real.exp (-(1/4:ℝ)*β^(2/5:ℝ)*P.card)) ∧
 (sosCanonicalCoefficients K hK B P).2.2 ≤ ENNReal.ofReal (Real.exp (C*Real.exp (-β/64)*P.card))) ∧
 (∀ P: Finset (PeriodicTile n Θ₁ Θ₂),
 ((honeycombTorus n Θ₁ Θ₂).induce (periodicPatternSupport n Θ₁ Θ₂ P: Set _)).Connected →
 (sosCanonicalCoefficients K hK B P).2.2 ≠ 0 →
 2*Real.sqrt β < (P.card:ℝ) ∧
 IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P: Set _) ⟨η β,hη⟩ ⟨historyRadius β/2,hr⟩) ∧
 (∀ (root: QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s: ℕ+),
 Finite (sosCanonicalRootedFatPatterns K hK B root s) ∧
 (Nat.card (sosCanonicalRootedFatPatterns K hK B root s):ℝ) ≤ Real.exp ((e β+1/(n:ℝ))*(s:ℝ)))
 torusSources: ∃ C: ℝ, 0 < C ∧ ∀ᶠ β : ℝ in atTop,
 ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 (n Θ₁ Θ₂ : ℕ+) (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P F: Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ),
 (∀ r, 0 < ω r ∧ ω r ≤ 1) → ∀ (y: Fin 3 → ℂ), (∀ r, ‖y r‖ = 1) →
 ∀ (A: PeriodicTile n Θ₁ Θ₂ → ℂ) (ρ : ℝ),
 (∀ e ∈ P ∩ F, ‖A e‖ ≤ ρ) → (∀ e ∈ P, e ∉ F → A e = 0) →
 let a := sosCanonicalCoefficients K hK B P
 ‖exactSectorInteractionScalar a.2.1 P ω y A‖ ≤
 Real.exp ((-(1/8:ℝ)*β^(2/5:ℝ))*((2*P.card:ℕ):ℝ))*Real.exp (ρ*(P∩F).card) ∧
 ‖exactSectorInteractionScalar a.2.2 P ω y A‖ ≤
 Real.exp ((C*Real.exp (-β/64)/2)*((2*P.card:ℕ):ℝ))*Real.exp (ρ*(P∩F).card)
 torusAlgebra: ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (H A: Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) × Fin (Fintype.card (DiagonalTorus n Θ₁ Θ₂)) → ℂ),
 HmsosPatternAlgebraSourceProperty (exactSectorBipartiteGraph n Θ₁ Θ₂)
 (sosCanonicalCoordinateCoefficient K hK B) H A
 planarAlgebra: ∀ (m: ℕ) (G: FiniteBipartiteGraph m) (b u: Fin m ↪ HexCoord)
 (β : ℝ) (Ω : Finset (HexVertex × HexVertex)) (H A: Fin (m+m) × Fin (m+m) → ℂ),
 HmsosPatternAlgebraSourceProperty (completeWindowGraph (m+m)) (sosBulkWindowCoefficient G b u β Ω) H A
 torusEntire: ∀ (K: Set (ℝ × ℝ)) (hK: CompactPositiveSlopes K)
 {n Θ₁ Θ₂ : ℕ+} {β : ℝ} (B: SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
 (P: Finset (PeriodicTile n Θ₁ Θ₂)) (ω : Fin 3 → ℝ) (y: Fin 3 → ℂ),
 Differentiable ℂ (fun A: PeriodicTile n Θ₁ Θ₂ → ℂ =>
 exactSectorInteractionScalar (sosCanonicalCoefficients K hK B P).1 P ω y A)
 entire: ∀ (β : ℝ) (P: RGPlanarPattern) (a: ENNReal) (w: LiquidHoneycombWeights) (y: Fin 3 → ℂ),
 Differentiable ℂ (fun A => sosRGPlanarLabelledScalar β P a w y A)
```

### `sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes`

```lean
theorem sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes
 (hMixed: SosMixedEnvelopesStatement): SosCanonicalGrassmannBounds
```

* Source role and locations are in the module and declaration docstrings.
* Every hypothesis and quantified datum is the corresponding typed binder above; their displayed order is retained.
* Physical history carriers retain both stages, actual intermediate references, unordered defect families, energies and source tests. Windows and references never add a summation multiplicity.
* The final proposition or record fields give the conclusion clauses verbatim. Geometry premises on construction helpers are derived by the source-facing common-chart/realization nodes.
* Any `hMixed` binder is exactly `SosMixedEnvelopesStatement`; such a declaration remains a conditional helper. Only explicitly named frozen external input Props are additional external conditions.
-/

/-!

## Source clause map — `thm:history-rg-input#grassmann-bounds`

* §4.2 [`sec:sos-canonical`]; Proposition 4.6 [`prop:fermion-input`]: the verbatim source property is the public record `SosCanonicalGrassmannBounds` above, proved by `sosCanonicalFermions_grassmannBounds_of_mixedEnvelopes`.
* Only added hypothesis: `hMixed : SosMixedEnvelopesStatement`. No external input is needed for these finite coefficient and source properties. The bulk free-law expectation separately uses exactly the weighted-bulk input in `CanonicalFermionsBulkIdentity`.
* Balanced connected supports: `SosPlanarHistoryPattern`, `toRG`, the finite bipartite coordinate patterns and the connected torus test in `torusEntropy` retain the actual partial matchings. Each paired-edge factor has one black and one white field. `fieldCount` is exactly |S(P)|=2|P|; the torus version is `rgTorusPatternSupport_card`, with the actual `sosRGTorusParts` adapter preserving pattern cardinality.
* Clause (i): `planarLabelled` includes the actual liquid edge product and the exp(−β^(2/5)|S|/8) thin bound. `torusSources` at A=0 gives the same bound on all canonical torus coefficients. `thinRate` proves the rate tends to zero.
* Clause (ii): `planarGeometry` and `torusEntropy` give the diverging minimum size and actual planar/torus fatness, with their vanishing errors. `minimumSize` and `radius` prove both scales diverge. The fat numerical exponent is C exp(−β/64)|S|/2 and `fatRate` proves this rate vanishes for every absolute C.
* Clause (iii): `planarEntropy` counts intrinsic patterns with no reference/history labels and no period correction, using one common torus for every finite family. `torusEntropy` gives the canonical count with correction 1/n. Replacing s by |S|/2 gives the identical field-count bound; different patterns with the same vertex set remain distinct.
* Clause (iv): `torusSources` retains exactly exp(ρ|P∩F|), hence exp(ρ|P|) for nonnegative source radius. `torusAlgebra` and `planarAlgebra` contain the exact Taylor factor, unnormalized vertex gauge and count-polynomial gauge identities, including singular kernels. `entire` and `torusEntire` give entire dependence of the actual fully summed coefficients.
* Constants in each field precede every geometric datum; every rate is explicitly vanishing. A common rate can be their finite sum. The statement does not assert that a fixed positive source radius vanishes with β.
-/
