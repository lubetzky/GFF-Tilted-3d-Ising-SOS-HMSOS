-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessFourCharacter
public import TiltedIsing.Impl.Transfer.InteractingWitnessTailAssembly

/-! # Interacting witness tails: the canonical assertion from the source's nodes

`thm:interacting-witness-tail`, canonical assertion (Theorem 5.48 [`thm:interacting-witness-tail`]), the proof of Theorem 5.48 [`thm:interacting-witness-tail`].
This module replaces the bundled premise `CoefficientRgWitnessInsertionStatement` of
`InteractingWitnessTailCanonical.lean` by its source nodes.

The bundle contained four pieces. Their status:

* the four-character reconstruction `eq:four-character-canonical` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]) at the RG
  torus carrier: PROVEN (`rgFourCharacterReconstruction_of_diagonal`, from the external
  input `HoneycombTorusParitySignInput`) for tori whose period lattice is a diagonal lattice, in
  particular for the whole HMSOS family; it is not a premise;
* the canonical normalization lower bound `eq:canonical-normalization-bound`
  (the proof of Theorem 5.39 [`thm:canonical-local-limit`]): the Prop `CanonicalNormalizationLowerBound`, NOT proved;
* `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) composed with `lem:one-insertion-rg`
  (Lemma 5.47 [`lem:one-insertion-rg`]), the bound `|[t] Z^theta[t]| <= C e^{-c_1 max(s,B_beta)} M_N` uniformly in the
  unit character `theta`: the Prop `WitnessInsertionUniformBound`, NOT proved. It is stated at the
  level of the unnormalized twisted Berezin integral `witnessInsertionBerezin`, because the
  repository has no Lean object for the first-integrated insertion `Q_{x,s}` (see the statement);
* the exact insertion (`lem:overlapping-witness-insertion`) and the division by the canonical
  partition function: PROVEN earlier (`canonicalNumerator_eq_sum_witnessInsertionBerezin`) and here
  (`canonicalExpectation_le_of_twistData`).

Also proved here: the arithmetic of step `#marked-node-sum` of `prop:witness-first-integration`
(the proof of Proposition 5.46 [`prop:witness-first-integration`]), `markedNodeSum_eq`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- A normalization family `M_N` (Lemma 5.38 [`lem:deleted-determinant-comparison`], `lem:deleted-determinant-comparison`): a
positive real for every `(β, ξ, T, w)`. The source's `M_N = e^{V_N(p_D + Re Δ)}` is determined by the
weights and the zero-source flow; the repository has no Lean definition of it, so the nodes below
quantify over an abstract family shared by both nodes. -/
abbrev RgInsertionNormalization {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) : Type :=
  ∀ (_β : ℝ) (_ξ : Ξ) (T : RGTorusShape), T ∈ D.tori → LiquidHoneycombWeights → ℝ

/-- The lower half of `eq:canonical-normalization-bound` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]), uniform over a compact
set `K` of normalized liquid weights: `c₂ M_N ≤ Z^can_N(0)`, with `Z^can_N(0)` the positive canonical
partition function `∑_M F(M) ∏_r ω_r^{N_r(M)}`. NOT proved here (consumes `prop:last-mode-source-formula`,
`lem:deleted-determinant-comparison`, `eq:four-character-canonical`, `eq:twist-dominated-by-positive`). -/
def CanonicalNormalizationLowerBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set NormalizedLiquidWeight) (Mn : RgInsertionNormalization D) : Prop :=
  ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
    ∀ (ξ : Ξ), ξ ∈ D.parameterRange → ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K,
        0 < Mn β ξ T hT w.toLiquidHoneycombWeights ∧
        c₂ * Mn β ξ T hT w.toLiquidHoneycombWeights ≤
          ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights P

/-- The composite of `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) and `lem:one-insertion-rg`
(Lemma 5.47 [`lem:one-insertion-rg`]) at the level of the unnormalized twisted Berezin integral with the merged witness
insertion (the coefficient of `t` in `𝔷_N^θ[t]`, Lemma 5.45 [`lem:overlapping-witness-insertion`]): for every unit twist `y`, every
triangle `x` and every `s ≥ 1`,
`|[t]𝔷_N^θ[t]| ≤ C e^{-c₁ max(s,B_β)} 𝓜_N`  (eq. (5.61) [`eq:witness-insertion-smallness`] with `q = C e^{-c₁ max(s,B_β)}`
inserted in `eq:one-insertion-unnormalized`).
NOT proved here. Quantifier order: compact `K` fixed first, then `C, c₁`; `β` large; `N = N(β)`; then
`ξ, T`, `w ∈ K`, and the unit twist `y` (uniformly in the character, singular ones included,
eq. (5.63) [`eq:one-insertion-positive`]); `x, s` last (the constants do not depend on `x`, `s`). -/
def WitnessInsertionUniformBound {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) (K : Set NormalizedLiquidWeight)
    (Mn : RgInsertionNormalization D) : Prop :=
  ∃ C c₁ : ℝ, 0 < C ∧ 0 < c₁ ∧ ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
    ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
      N ≤ (T.scale : ℕ) → ∀ w ∈ K, ∀ y : Fin 3 → ℂ, IsUnitTwist y →
        ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s),
          ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
              w.toLiquidHoneycombWeights y‖ ≤
            C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) *
              Mn β ξ T hT w.toLiquidHoneycombWeights

/-- Step `#marked-node-sum` of `prop:witness-first-integration` (the proof of Proposition 5.46 [`prop:witness-first-integration`]), arithmetic
part: `∑_{m ≥ m₀} e^{-κ m} = e^{-κ m₀}/(1 - e^{-κ})` for `κ = p - 2v > 0`. The analytic input of the
step is the marked-node estimate `∑_{|U| = m} (marked thin/fat nodes) ≤ C e^{-p m}`
(the proof of Proposition 5.46 [`prop:witness-first-integration`]), which is NOT proved here. -/
theorem markedNodeSum_eq (κ : ℝ) (hκ : 0 < κ) (m₀ : ℕ) :
    ∑' m : ℕ, Real.exp (-κ * ((m₀ + m : ℕ) : ℝ)) = Real.exp (-κ * m₀) / (1 - Real.exp (-κ)) := by
  have hr0 : 0 ≤ Real.exp (-κ) := (Real.exp_pos _).le
  have hr1 : Real.exp (-κ) < 1 := by
    rw [Real.exp_lt_one_iff]; linarith
  have h : ∀ m : ℕ, Real.exp (-κ * ((m₀ + m : ℕ) : ℝ)) =
      Real.exp (-κ * m₀) * Real.exp (-κ) ^ m := by
    intro m
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [h]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]
  ring

/-- The division by the canonical partition function in the proof of `thm:interacting-witness-tail`
(the proof of Theorem 5.48 [`thm:interacting-witness-tail`]), at a fixed torus and weights, from the data of the four-character
reconstruction, the normalization lower bound and the twisted insertion bound. -/
theorem canonicalExpectation_le_of_twistData
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (w : LiquidHoneycombWeights)
    (C c₁ c₂ Mn : ℝ) (hc₂ : 0 < c₂) (hMn : 0 < Mn)
    (hden : c₂ * Mn ≤ ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P)
    (y : Fin 4 → Fin 3 → ℂ) (c : Fin 4 → ℂ) (hc : ∀ j, ‖c j‖ ≤ 1)
    (hrec : ∀ A : RGTorusPerfectEdgeMatching T → ℝ,
      ∑ P : RGTorusPerfectEdgeMatching T, ((liquidEdgeWeightProduct w P : ℝ) : ℂ) * (A P : ℂ) =
      ∑ j : Fin 4, c j * ∑ P : RGTorusPerfectEdgeMatching T,
        (rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w (y j) P) * (A P : ℂ))
    (hbound : ∀ (j : Fin 4) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
      (hs : 1 ≤ s), ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y j)‖ ≤
        C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) * Mn)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s) :
    interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT) w
        (marked.marked β ξ T hT) x s ≤
      4 * C / c₂ * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) := by
  have hZ : 0 < ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P :=
    lt_of_lt_of_le (mul_pos hc₂ hMn) hden
  have hnum := canonicalNumerator_eq_sum_witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
    w y c hrec
  set num : ℝ := ∑' P : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P *
      interactingWitnessCount (marked.marked β ξ T hT) x s P.1 with hnumdef
  set E : ℝ := C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) * Mn with hEdef
  have habs : |num| ≤ 4 * E := by
    have h1 : |num| = ‖(num : ℂ)‖ := by simp
    rw [h1, hnum]
    calc ‖∑ j : Fin 4, c j * witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y j)‖
        ≤ ∑ j : Fin 4, ‖c j * witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, E := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖c j‖ * ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y j)‖
              ≤ 1 * E := mul_le_mul (hc j) (hbound j x s hs) (norm_nonneg _) zero_le_one
            _ = E := one_mul E
      _ = 4 * E := by simp
  unfold interactingWitnessCanonicalExpectation
  rw [div_le_iff₀ hZ]
  calc num ≤ |num| := le_abs_self _
    _ ≤ 4 * E := habs
    _ = (4 * C / c₂ * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))) * (c₂ * Mn) := by
        rw [hEdef]; field_simp
    _ ≤ (4 * C / c₂ * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))) *
          ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P := by
        refine mul_le_mul_of_nonneg_left hden ?_
        have hE : 0 ≤ E :=
          (norm_nonneg (witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y 0))).trans
            (hbound 0 x s hs)
        have hC : 0 ≤ C := by
          by_contra hneg
          push Not at hneg
          have : E < 0 := by
            rw [hEdef]
            exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (Real.exp_pos _)) hMn
          linarith
        positivity

/-- First assertion of `thm:interacting-witness-tail` (Theorem 5.48 [`thm:interacting-witness-tail`], exponential form) from the
source's nodes (CONDITIONAL on `hNorm` and `hIns`; the four-character reconstruction is proved, from
the external input `hInput`, for tori with diagonal period lattice, `hdiag`). The three
steps of the proof of Theorem 5.48 [`thm:interacting-witness-tail`] appear as: the exact insertion composed with the reconstruction
(`canonicalNumerator_eq_sum_witnessInsertionBerezin`), the RG bound and the normalization
(`hIns`, `hNorm`), and the division (`canonicalExpectation_le_of_twistData`).

Quantifier order (as in `InteractingWitnessCanonicalTail`): compact `K` of normalized liquid weights
fixed first; then `C = 4C'/c₂`, `c = c₁` (depending on `K`); `β` large; `N = N(β)`;
`ξ, T, w ∈ K, x, s ≥ 1`. -/
theorem interactingWitnessCanonicalTail_of_nodes
    (hInput : HoneycombTorusParitySignInput)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hdiag : ∀ T ∈ D.tori, ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (Mn : RgInsertionNormalization D)
    (hNorm : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      CanonicalNormalizationLowerBound D K Mn)
    (hIns : ∀ K : Set NormalizedLiquidWeight, IsCompact K →
      WitnessInsertionUniformBound D marked K Mn) :
    InteractingWitnessCanonicalTail D marked := by
  intro K hK
  obtain ⟨c₂, hc₂, hevN⟩ := hNorm K hK
  obtain ⟨C, c₁, hC, hc₁, hevI⟩ := hIns K hK
  refine ⟨4 * C / c₂, c₁, by positivity, hc₁, ?_⟩
  filter_upwards [hevN, hevI] with β hβN hβI hβmem
  obtain ⟨N₁, hN₁⟩ := hβN hβmem
  obtain ⟨N₂, hN₂⟩ := hβI hβmem
  refine ⟨max N₁ N₂, fun ξ hξ T hT hNT w hw x s hs => ?_⟩
  obtain ⟨hMn, hden⟩ := hN₁ ξ hξ T hT ((le_max_left _ _).trans hNT) w hw
  have hbd := hN₂ ξ hξ T hT ((le_max_right _ _).trans hNT) w hw
  obtain ⟨n, Θ₁, Θ₂, hL⟩ := hdiag T hT
  obtain ⟨y, c, hy, hc, hrec⟩ := rgFourCharacterReconstruction_of_diagonal hInput n Θ₁ Θ₂ hL
    w.toLiquidHoneycombWeights
  exact canonicalExpectation_le_of_twistData D marked β hβmem ξ hξ T hT
    w.toLiquidHoneycombWeights C c₁ c₂ (Mn β ξ T hT w.toLiquidHoneycombWeights) hc₂ hMn hden
    y c hc hrec (fun j x s hs => hbd (y j) (hy j) x s hs) x s hs

/-- The prescribed-sector clause of `thm:interacting-witness-tail` for the HMSOS family with the record
`hmsosRgMarkedEnvelopeBounds`, from the source's nodes (CONDITIONAL on `hNorm`, `hIns`, `hTS`;
`hInput` is the external parity-sign input). The diagonal-lattice hypothesis is discharged by
`hmsosRgShapePeriods_lattice`. Same conclusion as `hmsosInteractingWitnessTail_of_coefficientRg`. -/
theorem hmsosInteractingWitnessTail_of_nodes
    (hInput : HoneycombTorusParitySignInput)
    (hTS : CoefficientRgTunedCentralSectorStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K)
    (Mn : RgInsertionNormalization (hmsosRgAdmissible K hK))
    (hNorm : ∀ K' : Set NormalizedLiquidWeight, IsCompact K' →
      CanonicalNormalizationLowerBound (hmsosRgAdmissible K hK) K' Mn)
    (hIns : ∀ K' : Set NormalizedLiquidWeight, IsCompact K' →
      WitnessInsertionUniformBound (hmsosRgAdmissible K hK) (hmsosRgMarkedEnvelopeBounds K hK)
        K' Mn) :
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
                  C * Real.exp (-c * max (s : ℝ) ((hmsosRgAdmissible K hK).fatSize β)) := by
  let D := hmsosRgAdmissible K hK
  have hdiag : ∀ T ∈ D.tori, ∃ n Θ₁ Θ₂ : ℕ+,
      rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ := fun T hT =>
    ⟨_, _, _, hmsosRgShapePeriods_lattice T hT⟩
  have hcan := interactingWitnessCanonicalTail_of_nodes hInput D (hmsosRgMarkedEnvelopeBounds K hK)
    hdiag Mn hNorm hIns
  obtain ⟨C, c, hC, hc, hexp⟩ :=
    interactingWitnessSectorTail_of_canonicalTail hTS D (hmsosRgMarkedEnvelopeBounds K hK) hcan K hK
  refine ⟨C, c, hC, hc, ?_⟩
  filter_upwards [hexp, hmsosRgInput_applyFermionInput K hK] with β h ⟨hβ, _⟩
  obtain ⟨N, hN⟩ := h hβ
  refine ⟨hβ, N, fun n Θ₁ Θ₂ hn hslopes T hT hscale hL x s hs => ?_⟩
  have harg : () ∈ D.parameterRange := by
    change () ∈ Set.univ
    simp
  exact hN () harg n Θ₁ Θ₂ hn hslopes T hT hscale hL x s hs

end
end TiltedIsing.Impl.Transfer
end

/-!
## `interactingWitnessCanonicalTail_of_nodes` (CONDITIONAL helper)

Source: `thm:interacting-witness-tail`, canonical assertion, Theorem 5.48 [`thm:interacting-witness-tail`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`].

Lean statement:

```lean
theorem interactingWitnessCanonicalTail_of_nodes
    (hInput : HoneycombTorusParitySignInput)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hdiag : ∀ T ∈ D.tori, ∃ n Θ₁ Θ₂ : ℕ+, rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂)
    (Mn : RgInsertionNormalization D)
    (hNorm : ∀ K : Set NormalizedLiquidWeight, IsCompact K → CanonicalNormalizationLowerBound D K Mn)
    (hIns : ∀ K : Set NormalizedLiquidWeight, IsCompact K → WitnessInsertionUniformBound D marked K Mn) :
    InteractingWitnessCanonicalTail D marked
```

* Premises and where they are discharged. `hInput`: external input. `hdiag`: true for the HMSOS
  family (`hmsosRgShapePeriods_lattice`). `hNorm`: `eq:canonical-normalization-bound`, lower half, the proof of Theorem 5.39 [`thm:canonical-local-limit`] (needs `prop:last-mode-source-formula`, `lem:deleted-determinant-comparison`): NOT proved.
  `hIns`: `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) composed with `lem:one-insertion-rg`
  (Lemma 5.47 [`lem:one-insertion-rg`]), at the level of the unnormalized twisted Berezin integral: NOT proved. `Mn` is the
  source's `𝓜_N` of `lem:deleted-determinant-comparison`, abstract here.
* Quantifier order: `D, marked`; `Mn`; compact `K` (inside `hNorm`, `hIns` and the conclusion); then `c₂`
  (norm.), `C, c₁` (insertion); `β` large; `N = N(β)`; then `ξ, T, w ∈ K`, unit twist `y`, `x`, `s ≥ 1`.
* Constants: `C_out = 4C/c₂`, `c_out = c₁`.
* Why `WitnessInsertionUniformBound` is at the integral level. The first-integrated insertion `Q_{x,s}`
  of `prop:witness-first-integration` has no Lean object: the repository's first-step output
  (`TorusFirstStepFiniteConclusion`, `RG/TorusFirstStepFiniteConclusion.lean`) is the exponential
  `exp(C₀ + S V)` of the connected logarithm of the zero insertion only. A faithful Lean `Q_{x,s}`
  needs (i) `Y_B := map(field lift)(map(Fourier)(B_{x,s} e^{V}))` fed to
  `firstStepGaussianConvolutionPartial`, (ii) the normalized quotient with `exp(C₀ + S V)`, (iii) a
  spatial kernel `Q^{sp}` with `S Q^{sp} = Q` and the norm of `eq:single-insertion-norm`, and (iv) the
  marked-node tree estimate (the proof of Proposition 5.46 [`prop:witness-first-integration`]). None of (i)--(iv) is available.
-/
