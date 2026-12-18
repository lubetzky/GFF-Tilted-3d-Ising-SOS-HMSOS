-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailStatement
public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertionNode

/-! # Interacting witness tails: the canonical assertion from the coefficient-RG output

Theorem 5.48 [`thm:interacting-witness-tail`], first assertion (canonical completion at liquid
weights in a fixed compact set), the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. The source proof has three steps: the
exact insertion (Lemma 5.45 [`lem:overlapping-witness-insertion`]), its first integration
(Proposition 5.46 [`prop:witness-first-integration`]) and the one-insertion bound
(Lemma 5.47 [`lem:one-insertion-rg`]), whose conclusion, together with the four-character
reconstruction (`eq:four-character-canonical`, the proof of Theorem 5.39 [`thm:canonical-local-limit`]) and the canonical normalization
bound (`eq:canonical-normalization-bound`, the proof of Theorem 5.39 [`thm:canonical-local-limit`]), gives the claim.

This module proves, from the exact insertion (a compiled theorem of this repository,
`overlappingWitnessInsertion_node_of_envelopeBounds`) and an explicit premise recording the analytic
RG output of the last two steps, the canonical assertion. The premise is NOT proved here: it is the
Prop `CoefficientRgWitnessInsertionStatement`, used only in the conditional helper
`interactingWitnessCanonicalTail_of_insertionRg` (never in a source statement).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Grassmann TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers
  TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- The product of the three liquid edge weights over the edges of a matching, with the orientation
multipliers `(c,b,a)` of §5.1 [`sec:fat-determinant`] (the second factor of `interactingWitnessCanonicalWeight`). -/
def liquidEdgeWeightProduct {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) : ℝ :=
  ∏ e ∈ M.1, if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a

theorem interactingWitnessCanonicalWeight_eq {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) :
    interactingWitnessCanonicalWeight coeff w M =
      rgTorusPatternCompletion coeff M.1 * liquidEdgeWeightProduct w M := rfl

/-- A unitary boundary character in the source's twist parametrization: the first orientation
carries weight one and the other two carry unit complex numbers (the hypotheses `y 0 = 1`,
`‖y 1‖ = ‖y 2‖ = 1` of `CoefficientRgTorusFirstStepOutput`; Remark 4.5 [`rem:rg-sources`]; Theorem 5.15 [`thm:torus-first-step`]). -/
def IsUnitTwist (y : Fin 3 → ℂ) : Prop :=
  y 0 = 1 ∧ ‖y 1‖ = 1 ∧ ‖y 2‖ = 1

/-- The unnormalized torus Berezin integral with the merged witness insertion
`1 + t B_{x,s}`, coefficient of `t` (Lemma 5.45 [`lem:overlapping-witness-insertion`]: `Z_N^θ[t]` at the twist `y`, before
normalization): the Berezin integral of `B_{x,s} e^{V_β}` with the actual torus Kasteleyn weights. -/
noncomputable def witnessInsertionBerezin {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 3 → ℂ) : ℂ :=
  berezin (Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis))
    (overlappingWitnessInsertionPolynomialEnv D marked β hβ ξ hξ T hT x s hs w y *
      IsNilpotent.exp
        (rgBerezinFreeSource T w y (fun _ => 0) +
          rgBerezinPatternPotential D β ξ T hT w y (fun _ => 0)))

/-- The analytic RG output of the last two steps of the proof of `thm:interacting-witness-tail`
(CONDITIONAL INPUT; not proved in this repository; never a hypothesis of a source statement).

Source. `prop:witness-first-integration` (Proposition 5.46 [`prop:witness-first-integration`]) bounds the first-integrated insertion by
`C e^{-c₁ max(s,B_β)}`; `lem:one-insertion-rg` (Lemma 5.47 [`lem:one-insertion-rg`], `eq:one-insertion-unnormalized`)
turns this into `|[t]Z_N^θ[t]| ≤ C q 𝓜_N`, uniformly in the unitary character `θ`, singular ones
included; `eq:canonical-normalization-bound` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]) is the lower bound
`c 𝓜_N ≤ Z_N^can(0)`; `eq:four-character-canonical` (the proof of Theorem 5.39 [`thm:canonical-local-limit`]) is the reconstruction of
every positive canonical sum from `4` signed twisted sums with coefficients of modulus at most one
(the parity characters of the source; the coefficients are complex because the common unit phase of
the reference matching, the proof of Theorem 5.39 [`thm:canonical-local-limit`], is absorbed in them).

Form. The normalization `𝓜_N` and the four characters are existential, inside the scope
`β, ξ, T, w` (the characters depend on the torus, `𝓜_N` on the zero-source flow), which is weaker
than the source (where they are the parity characters and `e^{V_N(p_D+Re Δ)}`); constants
`C, c₁, c₂` are chosen after the compact weight set and before `β`; `N` after `β`; the
reconstruction holds for every real observable `A` of the matching (the pattern weights do not enter
it, the proof of Theorem 5.39 [`thm:canonical-local-limit`]). The hypothesis class is the condition (W): the quantifier over
`marked: RGMarkedEnvelopeBounds D` carries the envelope clauses from which the first integration
draws its marked-node estimate (the proof of Proposition 5.46 [`prop:witness-first-integration`]). -/
def CoefficientRgWitnessInsertionStatement : Prop :=
  ∀ (Ξ : Type) [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight), IsCompact K →
    ∃ C c₁ c₂ : ℝ, 0 < C ∧ 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ β : ℝ in atTop, ∀ hβ : β ∈ D.betaRange, ∃ N : ℕ,
        ∀ (ξ : Ξ) (hξ : ξ ∈ D.parameterRange) (T : RGTorusShape) (hT : T ∈ D.tori),
          N ≤ (T.scale : ℕ) → ∀ w ∈ K,
          ∃ (y : Fin 4 → Fin 3 → ℂ) (c : Fin 4 → ℂ) (Mn : ℝ),
            (∀ j, IsUnitTwist (y j)) ∧ (∀ j, ‖c j‖ ≤ 1) ∧ 0 < Mn ∧
            c₂ * Mn ≤ ∑' P : RGTorusPerfectEdgeMatching T,
              interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
                w.toLiquidHoneycombWeights P ∧
            (∀ A : RGTorusPerfectEdgeMatching T → ℝ,
              ∑ P : RGTorusPerfectEdgeMatching T,
                ((liquidEdgeWeightProduct w.toLiquidHoneycombWeights P : ℝ) : ℂ) * (A P : ℂ) =
              ∑ j : Fin 4, c j * ∑ P : RGTorusPerfectEdgeMatching T,
                (rgBerezinMatchingSign P *
                  rgBerezinMatchingEdgeWeight w.toLiquidHoneycombWeights (y j) P) * (A P : ℂ)) ∧
            ∀ (j : Fin 4) (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
              (hs : 1 ≤ s),
              ‖witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs
                  w.toLiquidHoneycombWeights (y j)‖ ≤
                C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) * Mn

theorem interactingWitnessCount_nonneg {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : Finset (RGTorusEdgeOrbit T)) : 0 ≤ interactingWitnessCount family x s M := by
  unfold interactingWitnessCount
  exact Finset.sum_nonneg fun W _ => by split_ifs <;> norm_num

/-- The numerator of the canonical expectation of the witness count is a signed combination of the
twisted Berezin integrals with the merged insertion (exact insertion, the proof of Lemma 5.45 [`lem:overlapping-witness-insertion`], composed
with the reconstruction `eq:four-character-canonical`). -/
theorem canonicalNumerator_eq_sum_witnessInsertionBerezin
    {Ξ : Type} [TopologicalSpace Ξ]
    (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori)
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (w : LiquidHoneycombWeights) (y : Fin 4 → Fin 3 → ℂ) (c : Fin 4 → ℂ)
    (hrec : ∀ A : RGTorusPerfectEdgeMatching T → ℝ,
      ∑ P : RGTorusPerfectEdgeMatching T,
        ((liquidEdgeWeightProduct w P : ℝ) : ℂ) * (A P : ℂ) =
      ∑ j : Fin 4, c j * ∑ P : RGTorusPerfectEdgeMatching T,
        (rgBerezinMatchingSign P * rgBerezinMatchingEdgeWeight w (y j) P) * (A P : ℂ)) :
    (((∑' P : RGTorusPerfectEdgeMatching T,
        interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P *
          interactingWitnessCount (marked.marked β ξ T hT) x s P.1 : ℝ)) : ℂ) =
      ∑ j : Fin 4, c j * witnessInsertionBerezin D marked β hβ ξ hξ T hT x s hs w (y j) := by
  classical
  rw [tsum_fintype, Complex.ofReal_sum]
  have h := hrec (fun P => rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1 *
    interactingWitnessCount (marked.marked β ξ T hT) x s P.1)
  have hL : ∑ P : RGTorusPerfectEdgeMatching T,
      ((interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT) w P *
        interactingWitnessCount (marked.marked β ξ T hT) x s P.1 : ℝ) : ℂ) =
      ∑ P : RGTorusPerfectEdgeMatching T,
        ((liquidEdgeWeightProduct w P : ℝ) : ℂ) *
          ((rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) P.1 *
            interactingWitnessCount (marked.marked β ξ T hT) x s P.1 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [interactingWitnessCanonicalWeight_eq]
    push_cast
    ring
  rw [hL]
  convert h using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hc := (overlappingWitnessInsertion_node_of_envelopeBounds D marked β hβ ξ hξ T hT x s hs
    w (y j)).compositeIdentity
  unfold witnessInsertionBerezin
  rw [hc]

/-- First assertion of `thm:interacting-witness-tail` (Theorem 5.48 [`thm:interacting-witness-tail`]), in its exponential form,
from the exact insertion and the coefficient-RG output `CoefficientRgWitnessInsertionStatement`
(CONDITIONAL on `hRG`; the three steps of the proof of Theorem 5.48 [`thm:interacting-witness-tail`] appear as: the exact insertion
`canonicalNumerator_eq_sum_witnessInsertionBerezin`, the RG bound and normalization from `hRG`, and
the division by the canonical partition function).

Quantifier order. Fix the compact set of normalized liquid weights `K`; then `C, c` (depending on
`K`), then `β` large, then the torus scale threshold `N = N(β)`, then
`ξ, T, w ∈ K, x, s ≥ 1`. -/
theorem interactingWitnessCanonicalTail_of_insertionRg
    (hRG : CoefficientRgWitnessInsertionStatement)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (K : Set NormalizedLiquidWeight) (hK : IsCompact K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
          N ≤ (T.scale : ℕ) → ∀ w ∈ K,
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
            interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights (marked.marked β ξ T hT) x s ≤
              C * Real.exp (-c * max (s : ℝ) (D.fatSize β)) := by
  obtain ⟨C, c₁, c₂, hC, hc₁, hc₂, hev⟩ := hRG Ξ D marked K hK
  refine ⟨4 * C / c₂, c₁, by positivity, hc₁, ?_⟩
  filter_upwards [hev] with β hβ' hβmem
  obtain ⟨N, hN⟩ := hβ' hβmem
  refine ⟨N, fun ξ hξ T hT hNT w hw x s hs => ?_⟩
  obtain ⟨y, c, Mn, _hy, hc, hMn, hden, hrec, hbound⟩ := hN ξ hξ T hT hNT w hw
  have hZ : 0 < ∑' P : RGTorusPerfectEdgeMatching T,
      interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
        w.toLiquidHoneycombWeights P := lt_of_lt_of_le (mul_pos hc₂ hMn) hden
  have hnum := canonicalNumerator_eq_sum_witnessInsertionBerezin D marked β hβmem ξ hξ T hT x s hs
    w.toLiquidHoneycombWeights y c hrec
  set num : ℝ := ∑' P : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
      w.toLiquidHoneycombWeights P *
      interactingWitnessCount (marked.marked β ξ T hT) x s P.1 with hnumdef
  set E : ℝ := C * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β)) * Mn with hEdef
  have habs : |num| ≤ 4 * E := by
    have h1 : |num| = ‖(num : ℂ)‖ := by simp
    rw [h1, hnum]
    calc ‖∑ j : Fin 4, c j * witnessInsertionBerezin D marked β hβmem ξ hξ T hT x s hs
            w.toLiquidHoneycombWeights (y j)‖
        ≤ ∑ j : Fin 4, ‖c j * witnessInsertionBerezin D marked β hβmem ξ hξ T hT x s hs
            w.toLiquidHoneycombWeights (y j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin 4, E := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖c j‖ * ‖witnessInsertionBerezin D marked β hβmem ξ hξ T hT x s hs
                w.toLiquidHoneycombWeights (y j)‖
              ≤ 1 * E :=
                mul_le_mul (hc j) (hbound j x s hs) (norm_nonneg _) zero_le_one
            _ = E := one_mul E
      _ = 4 * E := by simp
  have hEpos : 0 ≤ E := by
    have := (norm_nonneg (witnessInsertionBerezin D marked β hβmem ξ hξ T hT x s hs
      w.toLiquidHoneycombWeights (y 0))).trans (hbound 0 x s hs)
    exact this
  unfold interactingWitnessCanonicalExpectation
  rw [div_le_iff₀ hZ]
  calc num ≤ |num| := le_abs_self _
    _ ≤ 4 * E := habs
    _ = (4 * C / c₂ * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))) * (c₂ * Mn) := by
        rw [hEdef]; field_simp
    _ ≤ (4 * C / c₂ * Real.exp (-c₁ * max (s : ℝ) (D.fatSize β))) *
          ∑' P : RGTorusPerfectEdgeMatching T,
            interactingWitnessCanonicalWeight (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights P := by
        refine mul_le_mul_of_nonneg_left hden ?_
        positivity

end
end TiltedIsing.Impl.Transfer
end

/-!
## `interactingWitnessCanonicalTail_of_insertionRg` (CONDITIONAL helper)

Source: `thm:interacting-witness-tail`, first assertion, Theorem 5.48 [`thm:interacting-witness-tail`]; the proof of Theorem 5.48 [`thm:interacting-witness-tail`]
(exact insertion Lemma 5.45 [`lem:overlapping-witness-insertion`], first integration Proposition 5.46 [`prop:witness-first-integration`], one-insertion bound
Lemma 5.47 [`lem:one-insertion-rg`], four-character reconstruction and normalization in the proof of Theorem 5.39 [`thm:canonical-local-limit`]).

Lean statement:

```lean
theorem interactingWitnessCanonicalTail_of_insertionRg
 (hRG: CoefficientRgWitnessInsertionStatement)
 {Ξ : Type} [TopologicalSpace Ξ] (D: RGAdmissible Ξ) (marked: RGMarkedEnvelopeBounds D)
 (K: Set NormalizedLiquidWeight) (hK: IsCompact K):
 ∃ C c: ℝ, 0 < C ∧ 0 < c ∧
 ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N: ℕ,
 ∀ ξ ∈ D.parameterRange, ∀ (T: RGTorusShape) (hT: T ∈ D.tori),
 N ≤ (T.scale: ℕ) → ∀ w ∈ K,
 ∀ (x: QuotientHexVertex (rgPeriodLattice T.basis)) (s: ℕ), 1 ≤ s →
 interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT)
 w.toLiquidHoneycombWeights (marked.marked β ξ T hT) x s ≤
 C * Real.exp (-c * max (s: ℝ) (D.fatSize β))
```

* Quantifier order: `D`, `marked`, compact `K` of normalized liquid weights; then `C, c` (depending on
 `K`); `β` large; `N = N(β)`; then `ξ, T, w ∈ K, x`, `s ≥ 1`. The bound is on the
 canonical expected count `μ^can(T_{x,s})` (`interactingWitnessCanonicalExpectation`).
* Constants: `C = 4C'/c₂`, `c = c₁` where `C', c₁, c₂` come from `hRG` (before `β`).
* Premise `hRG = CoefficientRgWitnessInsertionStatement`: NOT proved. It records the analytic RG
 output (steps 2 and 3 of the source proof, with the four-character reconstruction and the
 canonical normalization lower bound). To be discharged by the coefficient-RG packets (first
 integration with a marked node: `prop:witness-first-integration`; `lem:one-insertion-rg`;
 `lem:deleted-determinant-comparison`; the parity-sign input of the four-character identity,
 `External/HoneycombTorusParitySign.lean`, transported to the RG torus carrier).
* Used from the record `marked`: the family `marked.marked` and, through the exact insertion, its
 size bound `marked.marked_size`. The envelope clauses of (W) (`thin_bound`, `fat_bound`, supports'
 counts and fatness) are consumed only inside `hRG` (marked-node estimate the proof of Proposition 5.46 [`prop:witness-first-integration`]).
* Proved here (not assumed): the exact insertion identity composed with the reconstruction
 (`canonicalNumerator_eq_sum_witnessInsertionBerezin`, from
 `overlappingWitnessInsertion_node_of_envelopeBounds`), and the division by the canonical partition
 function.
-/
