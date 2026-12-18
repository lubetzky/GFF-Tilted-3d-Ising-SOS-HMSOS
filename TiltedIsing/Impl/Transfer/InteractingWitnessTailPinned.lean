-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.DeletedDeterminantNormalization
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailNodes

/-! # Interacting witness tails with the source's normalization `𝓜_N` pinned

Contrast with `InteractingWitnessTailNodes.lean` (the two node Props there quantify an
abstract normalization family `Mn`; with `Mn := 𝒵_N^can(0)` the lower bound is trivial and the
insertion bound is conclusion-shaped). Here both nodes are restated with the source's
`𝓜_N = e^{V_N(p_D + Re Δ)}` of `lem:deleted-determinant-comparison` (Lemma 5.38 [`lem:deleted-determinant-comparison`]), built from

* the volume `V_N = |det 𝖡_N|` of the torus (`rgTorusVolume`, §5.5.2 [`sec:finite-volume-sources`]),
* the pressure `p_D` of a dispersion `D` (`dispersionPressure`, Lemma 5.38 [`lem:deleted-determinant-comparison`]),
* a bulk scalar `Δ` (Proposition 5.37 [`prop:last-mode-source-formula`]).

The source's `D` (a matched physical dispersion, `thm:matched-bulk-flow`) and `Δ` are existential in
the source, and depend on `β`, the model parameter `ξ` and the weights `w` only: never on `N`, on the
torus, or on the character. They are therefore families `Dsp β ξ w`, `Δ β ξ w` shared by the two
nodes. Since `𝓜_N` depends on the torus only through `V_N`, the pair of nodes is no longer satisfiable
by `𝓜_N := 𝒵_N^can(0)`: it asserts `𝒵_N^can(0) ≍ e^{V_N φ}` with a bulk `φ` (the content of
`eq:canonical-normalization-bound`) and the bound of every twisted insertion by `e^{V_N φ}` (the content
of `lem:one-insertion-rg`).

* `CanonicalNormalizationBoundPinned`: `eq:canonical-normalization-bound` (eq. (5.51) [`eq:canonical-normalization-bound`]), both
  halves; NOT proved.
* `CanonicalNormalizationLowerBoundPinned`: its lower half, the half used in
  `thm:interacting-witness-tail` (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]); NOT proved.
* `WitnessInsertionUniformBoundPinned`: `prop:witness-first-integration` composed with
  `lem:one-insertion-rg` (`eq:one-insertion-unnormalized`, Lemma 5.47 [`lem:one-insertion-rg`]), with `𝓜_N` pinned; NOT proved.
* `interactingWitnessCanonicalTail_of_pinnedNodes`, `hmsosInteractingWitnessTail_of_pinnedNodes`:
  the canonical assertion and the HMSOS prescribed-sector clause of `thm:interacting-witness-tail`
  from the pinned nodes (CONDITIONAL helpers). The abstract-`Mn` helpers of
  `InteractingWitnessTailNodes.lean` are used only inside their proofs.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- A family of dispersions `D_{β,ξ,w}` on the Fourier torus (the matched physical dispersion of
`thm:matched-bulk-flow` for the parameters `β, ξ` and the weights `w`; §5.5.2 [`sec:finite-volume-sources`]). -/
abbrev RgDispersionFamily (Ξ : Type) : Type :=
  ℝ → Ξ → LiquidHoneycombWeights → FourierTorus → ℂ

/-- A family of bulk scalars `Δ_{β,ξ,w}` (Proposition 5.37 [`prop:last-mode-source-formula`]). -/
abbrev RgBulkScalarFamily (Ξ : Type) : Type :=
  ℝ → Ξ → LiquidHoneycombWeights → ℂ

/-- The source's normalization `𝓜_N = e^{V_N(p_D + Re Δ)}` (Lemma 5.38 [`lem:deleted-determinant-comparison`]) as a normalization family. -/
def rgPinnedNormalization {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) : RgInsertionNormalization D :=
  fun β ξ T _ w => rgDeletedDeterminantNormalization T (Dsp β ξ w) (Δ β ξ w)

/-- `eq:canonical-normalization-bound` (eq. (5.51) [`eq:canonical-normalization-bound`]), uniform over a compact set `K` of
normalized liquid weights: `c 𝓜_N ≤ 𝒵_N^can(0) ≤ C 𝓜_N` with `𝓜_N = e^{V_N(p_D + Re Δ)}`.
NOT proved here. Quantifier order: `K`, then `c, C`; `β` large; `N = N(β)`; then `ξ, T, w`. -/
def CanonicalNormalizationBoundPinned {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) :
    Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K,
        c * rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights) ≤
          ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights P ∧
        ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights P ≤
          C * rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights)

/-- The lower half of `eq:canonical-normalization-bound` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]) with `𝓜_N` pinned.
NOT proved here. -/
def CanonicalNormalizationLowerBoundPinned {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set NormalizedLiquidWeight) (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) :
    Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K,
        c₂ * rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
            (Δ β ξ w.toLiquidHoneycombWeights) ≤
          ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights P

/-- The composite of `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) and `lem:one-insertion-rg`
(`eq:one-insertion-unnormalized`, Lemma 5.47 [`lem:one-insertion-rg`], with `q = C e^{-c₁ max(s, B_β)}`) at the level of the
unnormalized twisted Berezin integral, with `𝓜_N = e^{V_N(p_D + Re Δ)}` pinned:
`|[t] 𝔷_N^θ[t]| ≤ C e^{-c₁ max(s,B_β)} 𝓜_N`, uniformly in the unit character (singular ones
included, eq. (5.63) [`eq:one-insertion-positive`]). NOT proved here. Quantifier order as in `WitnessInsertionUniformBound`. -/
def WitnessInsertionUniformBoundPinned {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ) : Prop :=
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
              w.toLiquidHoneycombWeights y‖ ≤
            C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) *
              rgDeletedDeterminantNormalization T (Dsp β ξ w.toLiquidHoneycombWeights)
                (Δ β ξ w.toLiquidHoneycombWeights)

theorem canonicalNormalizationLowerBoundPinned_of_bound {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ}
    {Δ : RgBulkScalarFamily Ξ} (h : CanonicalNormalizationBoundPinned D K Dsp Δ) :
    CanonicalNormalizationLowerBoundPinned D K Dsp Δ := by
  obtain ⟨c, C, hc, -, hev⟩ := h
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev] with β hβ hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  exact ⟨N, fun ξ hξ T hT hNT w hw => (hN ξ hξ T hT hNT w hw).1⟩

theorem canonicalNormalizationLowerBound_of_pinned {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {K : Set NormalizedLiquidWeight} {Dsp : RgDispersionFamily Ξ}
    {Δ : RgBulkScalarFamily Ξ} (h : CanonicalNormalizationLowerBoundPinned D K Dsp Δ) :
    CanonicalNormalizationLowerBound D K (rgPinnedNormalization D Dsp Δ) := by
  obtain ⟨c₂, hc₂, hev⟩ := h
  refine ⟨c₂, hc₂, ?_⟩
  filter_upwards [hev] with β hβ hβmem
  obtain ⟨N, hN⟩ := hβ hβmem
  exact ⟨N, fun ξ hξ T hT hNT w hw =>
    ⟨rgDeletedDeterminantNormalization_pos _ _ _, hN ξ hξ T hT hNT w hw⟩⟩

theorem witnessInsertionUniformBound_of_pinned {Ξ : Type} [TopologicalSpace Ξ]
    {D : RGAdmissible Ξ} {marked : RGMarkedEnvelopeBounds D} {K : Set NormalizedLiquidWeight}
    {Dsp : RgDispersionFamily Ξ} {Δ : RgBulkScalarFamily Ξ}
    (h : WitnessInsertionUniformBoundPinned D marked K Dsp Δ) :
    WitnessInsertionUniformBound D marked K (rgPinnedNormalization D Dsp Δ) :=
  h

/-- The canonical assertion of `thm:interacting-witness-tail` (Theorem 5.48 [`thm:interacting-witness-tail`]) from the pinned
nodes (CONDITIONAL on `hNorm`, `hIns`; `hInput` is the external parity-sign input, `hdiag`
the diagonal-lattice hypothesis of the four-character reconstruction). The dispersion family `Dsp`
and the bulk scalars `Δ` are shared by the two nodes, as in the source. -/
theorem interactingWitnessCanonicalTail_of_pinnedNodes
    (hInput : HoneycombTorusParitySignInput)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hdiag : ∀ T ∈ D.tori, ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (Dsp : RgDispersionFamily Ξ) (Δ : RgBulkScalarFamily Ξ)
    (hNorm : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      CanonicalNormalizationLowerBoundPinned D K Dsp Δ)
    (hIns : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      WitnessInsertionUniformBoundPinned D marked K Dsp Δ) :
    InteractingWitnessCanonicalTail D marked :=
  interactingWitnessCanonicalTail_of_nodes hInput D marked hdiag (rgPinnedNormalization D Dsp Δ)
    (fun K hK => canonicalNormalizationLowerBound_of_pinned (hNorm K hK))
    (fun K hK => witnessInsertionUniformBound_of_pinned (hIns K hK))

/-- The prescribed-sector clause of `thm:interacting-witness-tail` for the HMSOS family from the pinned
nodes (CONDITIONAL on `hNorm`, `hIns`, `hTS`; `hInput` is the external parity-sign input). -/
theorem hmsosInteractingWitnessTail_of_pinnedNodes
    (hInput : HoneycombTorusParitySignInput)
    (hTS : CoefficientRgTunedCentralSectorStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Dsp : RgDispersionFamily Unit) (Δ : RgBulkScalarFamily Unit)
    (hNorm : ∀ K' : Set NormalizedLiquidWeight, IsCompact K' →
      CanonicalNormalizationLowerBoundPinned (hmsosRgAdmissible K hK) K' Dsp Δ)
    (hIns : ∀ K' : Set NormalizedLiquidWeight, IsCompact K' →
      WitnessInsertionUniformBoundPinned (hmsosRgAdmissible K hK)
        (hmsosRgMarkedEnvelopeBounds K hK) K' Dsp Δ) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, ∃ hβ : β ∈ (hmsosRgAdmissible K hK).betaRange, ∃ N : ℕ,
        ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (T : RGTorusShape) (hT : T ∈ (hmsosRgAdmissible K hK).tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              interactingWitnessSectorProbability
                ((hmsosRgAdmissible K hK).torusCoefficient β () T hT)
                (physicalTorusOrientationCounts n Θ₁ Θ₂)
                (hmsosRgSixClassWitnessFamily K hK β T hT) x s ≤
                  C * Real.exp (-c * max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β)) :=
  hmsosInteractingWitnessTail_of_nodes hInput hTS K hK
    (rgPinnedNormalization (hmsosRgAdmissible K hK) Dsp Δ)
    (fun K' hK' => canonicalNormalizationLowerBound_of_pinned (hNorm K' hK'))
    (fun K' hK' => witnessInsertionUniformBound_of_pinned (hIns K' hK'))

/-! ### Statements

* `interactingWitnessCanonicalTail_of_pinnedNodes` (CONDITIONAL helper). Source: the proof of
  `thm:interacting-witness-tail` (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]), canonical assertion (Theorem 5.48 [`thm:interacting-witness-tail`]).
  Statement: `InteractingWitnessCanonicalTail D marked` from the external input
  `HoneycombTorusParitySignInput`, the diagonal-lattice hypothesis `hdiag`, and, for one shared pair of
  families `(Dsp, Δ)`, the pinned nodes `CanonicalNormalizationLowerBoundPinned D K Dsp Δ` and
  `WitnessInsertionUniformBoundPinned D marked K Dsp Δ` for every compact `K`. Constants: `C = 4C'/c₂`,
  `c = c₁`, depending on `K` only. Premises `hNorm`, `hIns` are NOT discharged.
* `hmsosInteractingWitnessTail_of_pinnedNodes` (CONDITIONAL helper): the HMSOS prescribed-sector clause,
  same premises plus `CoefficientRgTunedCentralSectorStatement`; `hdiag` is discharged by
  `hmsosRgShapePeriods_lattice`.
* Why the pinning removes the defect: `𝓜_N = e^{V_N(p_D + Re Δ)}` depends on the torus only through
  `V_N = |det 𝖡_N|`, and `Dsp`, `Δ` are functions of `(β, ξ, w)` only. Hence `𝓜_N := 𝒵_N^can(0)` is not
  an instance, and the pair of nodes asserts both `𝒵_N^can(0) ≳ e^{V_N φ}` and
  `|[t]𝔷_N^θ[t]| ≲ e^{-c₁ max(s,B_β)} e^{V_N φ}` for every unit twist separately, with the same bulk `φ`.
-/

end

end TiltedIsing.Impl.Transfer
