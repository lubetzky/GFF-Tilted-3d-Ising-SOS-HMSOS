-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.MixedEnvelopesExpansionNode
public import TiltedIsing.Impl.Sos.MixedEnvelopesFatNode

/-! # Assembly of the periodic SOS mixed envelopes

Proposition 3.22 [`prop:sos-mixed-envelopes`]. All numerical, expansion, splitting and counting dependencies
are discharged here. Reference independence is a named hypothesis of a
helper.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface TiltedIsing.Impl.Tetris
open Filter Topology
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable
local instance mixedNodeTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

/-- Reference independence on a common connected periodic lozenge pattern,
separately for the actual full, thin and fat sums (the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]).
The fixed quotient retains the source period identifications. -/
def SosEnlargedCoefficientLocality : Prop :=
  ∀ (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)),
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1 →
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P

/-- The periodic statement of the mixed-envelope proposition, Proposition 3.22 [`prop:sos-mixed-envelopes`].
The carrier and scales are the actual enlarged-history ones. Every constant
precedes the temperature, periods, references, patterns and roots. -/
def SosMixedEnvelopesStatement : Prop :=
  SosEnlargedCoefficientLocality ∧
  ∃ (c C D : ℝ) (C₀ : ℕ) (η : ℝ → ℝ),
    0 < c ∧ 0 < C ∧ 0 < D ∧ 0 < C₀ ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ (L : AddSubgroup HexCoord) (s : ℕ) (root : QuotientHexVertex L),
      (TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) ∧
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2),
      (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-β * h.excess))) =
          ∑' G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
            ∏ P ∈ G.1, sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P) ∧
        ∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P +
              sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ∧
          sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
          (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
            2 * Real.sqrt β < (P.card : ℝ) ∧
            IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
              ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩)) ∧
      (∀ (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).Finite ∧
        ((sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((η β + D / flatTorusSystole n Θ₁ Θ₂) * (s : ℝ)))

/-- Assemble the proved expansion, exact split, both numerical envelopes and
both rooted counts. Only the reference-independence statement is assumed;
this is a helper, not the unconditional source node. -/
theorem sosMixedEnvelopes_of_locality
    (hlocality : SosEnlargedCoefficientLocality) : SosMixedEnvelopesStatement := by
  obtain ⟨C, β₀, hC, hbudget⟩ := sosEnlargedCoefficient_uniformBudget
  obtain ⟨β₁, hthin⟩ := sosMixedEnvelopes_thinEnvelope_bound
  obtain ⟨C₀, hC₀, hcount⟩ := TorusPatterns.rootedPatternCount_torus
  obtain ⟨_, D, η, _, hD, hη, hfat⟩ := sosMixedEnvelopes_fatGeometryEntropy_node
  refine ⟨hlocality, 1 / 4, C, D, C₀, η,
    by norm_num, hC, hD, hC₀, hη, hcount, ?_⟩
  filter_upwards [hfat, eventually_ge_atTop β₀, eventually_ge_atTop β₁]
    with β hfat hβ₀ hβ₁
  obtain ⟨hη, hr, hgeom, hentropy⟩ := hfat
  refine ⟨hη, hr, ?_, hentropy⟩
  intro n Θ₁ Θ₂ φ hφ S
  refine ⟨(sosMixedEnvelopes_enlargedExpansion_node (φ := φ) (hφ := hφ) S).2.2, ?_⟩
  intro P
  exact ⟨sosEnlargedCoefficient_eq_thin_add_fat S P,
    hthin β hβ₁ n Θ₁ Θ₂ φ hφ S P,
    (hbudget β hβ₀ n Θ₁ Θ₂ φ hφ S P).1,
    (hbudget β hβ₀ n Θ₁ Θ₂ φ hφ S P).2,
    fun hne => ⟨(hgeom n Θ₁ Θ₂ φ hφ S P hne).1,
      (hgeom n Θ₁ Θ₂ φ hφ S P hne).2.1⟩⟩

end
end TiltedIsing.Impl.Sos
end

/-!
## Continuation helpers

Lean statement, verbatim:

```lean
theorem sosMixedEnvelopes_of_locality
    (hlocality : SosEnlargedCoefficientLocality) : SosMixedEnvelopesStatement
```

Expanded source-clause definition, verbatim:

```lean
def SosEnlargedCoefficientLocality : Prop :=
  ∀ (β : ℝ) (n Θ₁ Θ₂ : ℕ+) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1)
    (P : Finset (PeriodicTile n Θ₁ Θ₂)),
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage φ.1 →
    (P : Set _) ⊆ projectPeriodicTile n Θ₁ Θ₂ '' surfacePlaquetteImage ψ.1 →
    ((honeycombTorus n Θ₁ Θ₂).induce
      (periodicPatternSupport n Θ₁ Θ₂ P : Set _)).Connected →
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
      sosEnlargedCoefficients (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedThinCoefficient (φ := ψ) (hφ := hψ) S P ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P =
      sosEnlargedFatCoefficient (φ := ψ) (hφ := hψ) S P
```

Expanded source-clause definition, verbatim:

```lean
def SosMixedEnvelopesStatement : Prop :=
  SosEnlargedCoefficientLocality ∧
  ∃ (c C D : ℝ) (C₀ : ℕ) (η : ℝ → ℝ),
    0 < c ∧ 0 < C ∧ 0 < D ∧ 0 < C₀ ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ (L : AddSubgroup HexCoord) (s : ℕ) (root : QuotientHexVertex L),
      (TorusPatterns.rootedLozengePatterns root s).ncard ≤ C₀ ^ s) ∧
    ∀ᶠ β : ℝ in atTop, ∃ (hη : 0 < η β) (hr : 0 < historyRadius β / 2),
      (∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1) (S : SosEnlargedCoefficientScales n Θ₁ Θ₂ β),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
          ENNReal.ofReal (Real.exp (-β * h.excess))) =
          ∑' G : EnlargedGas.PatternCollection (PeriodicTile n Θ₁ Θ₂),
            ∏ P ∈ G.1, sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P) ∧
        ∀ P : Finset (PeriodicTile n Θ₁ Θ₂),
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P =
            sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P +
              sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ∧
          sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (-c * β ^ (2 / 5 : ℝ) * P.card)) ∧
          sosEnlargedCoefficients (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
          sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-β / 64) * P.card)) ∧
          (sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) S P ≠ 0 →
            2 * Real.sqrt β < (P.card : ℝ) ∧
            IsFatTorusPattern n Θ₁ Θ₂ (periodicTilePattern n Θ₁ Θ₂ P : Set _)
              ⟨η β, hη⟩ ⟨historyRadius β / 2, hr⟩)) ∧
      (∀ (n Θ₁ Θ₂ : ℕ+) (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℕ+),
        (sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).Finite ∧
        ((sosRootedEnlargedFatPatterns β n Θ₁ Θ₂ root s).ncard : ℝ) ≤
          Real.exp ((η β + D / flatTorusSystole n Θ₁ Θ₂) * (s : ℝ)))
```

* Source locality, Proposition 3.22 [`prop:sos-mixed-envelopes`]; the proof of Proposition 3.22 [`prop:sos-mixed-envelopes`]: the sole hypothesis is the explicitly defined `SosEnlargedCoefficientLocality`, comparing all three actual sums on common connected periodic patterns and retaining the fixed quotient.
* Constants: in `SosMixedEnvelopesStatement`, `c,C,D,C₀,η` precede β and all quotient, reference, pattern and root data.
* Exact enlarged expansion, Proposition 3.22 [`prop:sos-mixed-envelopes`]: the first per-reference equality is the tsum over actual histories reindexed by disjoint enlarged pattern collections.
* Nonnegativity and split, Proposition 3.22 [`prop:sos-mixed-envelopes`]: all sums take values in ENNReal and the full coefficient is exactly thin plus fat.
* Displayed envelopes, eq. (3.22) [`eq:sos-mixed-envelopes`]: thin decay has exponent `c β^(2/5)`; both full and fat coefficients have the proved rate `C exp(-β/64)`.
* Thin rooted count, Proposition 3.22 [`prop:sos-mixed-envelopes`]: the ordinary count holds on every quotient with absolute `C₀`.
* Fat minimum/fatness, Proposition 3.22 [`prop:sos-mixed-envelopes`]: nonzero fat coefficient implies `|P| > 2 sqrt β` and fatness with error `η β → 0` and radius `R/2`.
* Quotient entropy, Proposition 3.22 [`prop:sos-mixed-envelopes`]: distinct rooted fat patterns have rate `η β + D/λ`, including noncontractible supports. The scale object includes the source systole regime.
* All histories already summed, Proposition 3.22 [`prop:sos-mixed-envelopes`]: the numerical bounds apply directly to the ENNReal coefficient sums.
* Scope: this conditional helper does not claim the parent node; its reference-independence hypothesis is not discharged. Its exact definition and full conclusion are included below.

-/
