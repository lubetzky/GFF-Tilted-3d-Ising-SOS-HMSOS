-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Dimers.PatternAlgebraNormalized
import Mathlib.Tactic

/-!
# Common pattern algebra

The finite clauses of Lemma 4.2 [`lem:pattern-algebra`].
The normalized clause carries the common Kasteleyn phase premise. The infinite-volume
sentence is excluded here: it would use the weighted local-statistics input of KOS06, Theorem 4.3
(`WeightedBulkLocalStatisticsInput`).
-/

@[expose] public section

namespace TiltedIsing.Impl.Dimers

open TiltedIsing.Impl.Grassmann
open Classical

/-- The absolute Taylor majorant of the source factors of a pattern, at radius `ρ` on `F₀`.
Each edge contributes the sum of absolute values of the exponential Taylor terms
(the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
noncomputable def bipartiteAbsoluteTaylorFactor {n : ℕ}
    (P F₀ : Finset (Fin n × Fin n)) (ρ : ℝ) : ℝ :=
  ∏ _e ∈ P ∩ F₀, ∑' k : ℕ, ‖(ρ : ℂ) ^ k / (Nat.factorial k : ℂ)‖

/-- The absolute Taylor factor is exactly `exp (ρ |P ∩ F₀|)`, with `ρ` a nonnegative radius. -/
theorem bipartiteAbsoluteTaylorFactor_eq {n : ℕ}
    (P F₀ : Finset (Fin n × Fin n)) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    bipartiteAbsoluteTaylorFactor P F₀ ρ = Real.exp (ρ * ((P ∩ F₀).card : ℝ)) := by
  have hseries : (∑' k : ℕ, ‖(ρ : ℂ) ^ k / (Nat.factorial k : ℂ)‖) = Real.exp ρ := by
    simp only [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hρ, Complex.norm_natCast]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  unfold bipartiteAbsoluteTaylorFactor
  rw [hseries]
  exact bipartitePatternTaylorFactor P F₀ ρ

/-- The bound realized by the absolute Taylor factor for sources supported on `F₀` with
`‖A(e)‖ ≤ ρ` (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartitePatternSource_norm_le {n : ℕ}
    (P F₀ : Finset (Fin n × Fin n)) (A : Fin n × Fin n → ℂ) (ρ : ℝ)
    (hA : ∀ e ∈ P ∩ F₀, ‖A e‖ ≤ ρ) (hzero : ∀ e ∈ P, e ∉ F₀ → A e = 0) :
    ‖∏ e ∈ P, Complex.exp (A e)‖ ≤ Real.exp (ρ * ((P ∩ F₀).card : ℝ)) := by
  classical
  rw [norm_prod]
  have hp : (∏ e ∈ P, ‖Complex.exp (A e)‖) =
      ∏ e ∈ P ∩ F₀, ‖Complex.exp (A e)‖ := by
    symm
    apply Finset.prod_subset (Finset.inter_subset_left)
    intro e he hnot
    have hf : e ∉ F₀ := fun hf => hnot (Finset.mem_inter.mpr ⟨he, hf⟩)
    simp [hzero e he hf]
  rw [hp, ← bipartitePatternTaylorFactor P F₀ ρ]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro e he
  exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hA e he))

/-- The interacting Berezin partition function has the same vertex gauge factor as its
matching expansion (the proof of Lemma 4.2 [`lem:pattern-algebra`]). -/
theorem bipartitePatternBerezinIntegral_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (v : Fin n ⊕ Fin n) (t : ℂ) :
    bipartitePatternBerezinIntegral c K (shiftBipartiteSources A v t) =
      Complex.exp t * bipartitePatternBerezinIntegral c K A := by
  simp only [bipartitePatternBerezinIdentity, bipartitePatternMatchingSum_shift]

/-- The matching generating polynomial for any fixed integer count. Its coefficient of
`z^k` extracts exactly the matchings with prescribed count `k`; taking the count to be an
orientation count gives the extraction in the proof of Lemma 4.2 [`lem:pattern-algebra`]. -/
noncomputable def bipartitePatternCountPolynomial {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (count : BipartitePerfectMatching G → ℕ) : Polynomial ℂ :=
  ∑ M : BipartitePerfectMatching G, Polynomial.monomial (count M)
    (bipartiteMatchingTerm K A M * bipartitePatternPolynomial c M)

/-- Fixed-count extraction is the coefficient of the prescribed power in the matching
count generating polynomial. -/
theorem bipartitePatternCountPolynomial_coeff {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (count : BipartitePerfectMatching G → ℕ) (k : ℕ) :
    (bipartitePatternCountPolynomial c K A count).coeff k =
      bipartitePatternMatchingCount c K A count k := by
  simp only [bipartitePatternCountPolynomial, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial, bipartitePatternMatchingCount, Finset.sum_filter]

/-- The vertex gauge factor commutes with extracting a prescribed count coefficient. -/
theorem bipartitePatternCountPolynomial_coeff_shift {n : ℕ}
    {G : FiniteBipartiteGraph n} (c : BipartitePattern G → ℂ)
    (K A : Fin n × Fin n → ℂ) (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
    (v : Fin n ⊕ Fin n) (t : ℂ) :
    (bipartitePatternCountPolynomial c K (shiftBipartiteSources A v t) count).coeff k =
      Complex.exp t * (bipartitePatternCountPolynomial c K A count).coeff k := by
  simp only [bipartitePatternCountPolynomial_coeff, bipartitePatternMatchingCount_shift]

/-- `lem:pattern-algebra`: the finite Berezin identity, common-phase normalization, absolute
Taylor factor, vertex gauge identities, and gauge identity after fixed-count extraction.
Coefficients range over all nonempty partial matchings, independently of weights and sources;
no sign or invertibility restriction occurs in the unnormalized clause. The infinite-volume
sentence is not included. -/
theorem patternAlgebra {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ) :
    (bipartitePatternBerezinIntegral c K A = bipartitePatternMatchingSum c K A) ∧
    (∀ (θ : ℂ) (hphase : CommonBipartiteKasteleynPhase G K θ)
        (hK : (bipartiteSourceKernel G K 0).det ≠ 0),
      bipartiteFreeExpectation K (fun M => bipartitePatternPolynomial c M *
        Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel G K 0) hK
        (bipartiteSourceInteractionExponential c K A)) ∧
    (∀ (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ), 0 ≤ ρ →
      bipartiteAbsoluteTaylorFactor P.1 F₀ ρ = Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ))) ∧
    (∀ (P : BipartitePattern G) (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
        (if v ∈ bipartiteEdgeSupport P.1 then Complex.exp t else 1) •
          bipartitePatternGrassmannMonomial K A P) ∧
    (∀ (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternBerezinIntegral c K (shiftBipartiteSources A v t) =
        Complex.exp t * bipartitePatternBerezinIntegral c K A) ∧
    (∀ (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      (bipartitePatternCountPolynomial c K A count).coeff k =
          bipartitePatternMatchingCount c K A count k ∧
        (bipartitePatternCountPolynomial c K (shiftBipartiteSources A v t) count).coeff k =
          Complex.exp t * (bipartitePatternCountPolynomial c K A count).coeff k) := by
  exact ⟨bipartitePatternBerezinIdentity c K A,
    fun θ hphase hK => bipartitePatternNormalizedIdentity c K A θ hphase hK,
    fun P F₀ ρ hρ => bipartiteAbsoluteTaylorFactor_eq P.1 F₀ ρ hρ,
    fun P v t => bipartitePatternGrassmannMonomial_shift_indicator P K A v t,
    fun v t => bipartitePatternBerezinIntegral_shift c K A v t,
    fun count k v t => ⟨bipartitePatternCountPolynomial_coeff c K A count k,
      bipartitePatternCountPolynomial_coeff_shift c K A count k v t⟩⟩

/-
Statement — Lemma 4.2 [`lem:pattern-algebra`] (finite clauses; partial source node)

Lean statement, verbatim:

theorem patternAlgebra {n : ℕ} (G : FiniteBipartiteGraph n)
    (c : BipartitePattern G → ℂ) (K A : Fin n × Fin n → ℂ) :
    (bipartitePatternBerezinIntegral c K A = bipartitePatternMatchingSum c K A) ∧
    (∀ (θ : ℂ) (hphase : CommonBipartiteKasteleynPhase G K θ)
        (hK : (bipartiteSourceKernel G K 0).det ≠ 0),
      bipartiteFreeExpectation K (fun M => bipartitePatternPolynomial c M *
        Complex.exp (bipartiteMatchingSourceSum M A)) =
      gaussianExpectation (bipartiteSourceKernel G K 0) hK
        (bipartiteSourceInteractionExponential c K A)) ∧
    (∀ (P : BipartitePattern G) (F₀ : Finset (Fin n × Fin n)) (ρ : ℝ), 0 ≤ ρ →
      bipartiteAbsoluteTaylorFactor P.1 F₀ ρ = Real.exp (ρ * ((P.1 ∩ F₀).card : ℝ))) ∧
    (∀ (P : BipartitePattern G) (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternGrassmannMonomial K (shiftBipartiteSources A v t) P =
        (if v ∈ bipartiteEdgeSupport P.1 then Complex.exp t else 1) •
          bipartitePatternGrassmannMonomial K A P) ∧
    (∀ (v : Fin n ⊕ Fin n) (t : ℂ),
      bipartitePatternBerezinIntegral c K (shiftBipartiteSources A v t) =
        Complex.exp t * bipartitePatternBerezinIntegral c K A) ∧
    (∀ (count : BipartitePerfectMatching G → ℕ) (k : ℕ)
        (v : Fin n ⊕ Fin n) (t : ℂ),
      (bipartitePatternCountPolynomial c K A count).coeff k =
          bipartitePatternMatchingCount c K A count k ∧
        (bipartitePatternCountPolynomial c K (shiftBipartiteSources A v t) count).coeff k =
          Complex.exp t * (bipartitePatternCountPolynomial c K A count).coeff k)

Clause correspondence:
* Finite bipartite graph and equal black/white indexing: `{n : ℕ}` and
  `(G : FiniteBipartiteGraph n)`; `G.edges` is an arbitrary finite edge set.
* Coefficients on ALL nonempty partial matchings: `(c : BipartitePattern G → ℂ)`.
  No connectedness, positivity, or weight/source dependence is imposed on this input.
* Arbitrary edge weights and sources: `(K A : Fin n × Fin n → ℂ)`.
  Nonedges are omitted by `bipartiteSourceKernel`; there is no nonsingularity
  premise on the first, third, fourth, fifth, or sixth clause.
* Berezin identity (Lemma 4.2 [`lem:pattern-algebra`]): first conjunct; the definitions expand to the
  source's integral and signed matching sum, using `berezin` and `pair`.
* Normalized expectation (Lemma 4.2 [`lem:pattern-algebra`]): second conjunct. `θ` and `hphase` are
  scoped to this conjunct; the premise says exactly
  `∀ M, sign(M) * ∏ K = θ * ∏ ‖K‖`. Planarity/hexagonal faces are sufficient
  geometric conditions to provide this phase, not an assumption
  silently discharged here. The algebraic conclusion holds on every graph with
  the stated phase, hence in particular on the source regions with that phase.
* Nonzero free normalizer: `hK` in the second conjunct only.
  `gaussianExpectation` is the normalized Gaussian functional;
  `bipartiteSourceInteractionExponential` is exactly `exp(J_A + V_A)`.
* Exact absolute Taylor factor (the proof of Lemma 4.2 [`lem:pattern-algebra`]): third conjunct, quantified over
  `P`, source edge set `F₀`, and nonnegative radius `ρ`. The definition is a
  product of sums of norms of the actual exponential Taylor coefficients.
* Interaction vertex gauge (the proof of Lemma 4.2 [`lem:pattern-algebra`]): fourth conjunct; `v` and `t` are local
  to each shift, and support membership is the source's support indicator.
* Full partition function gauge (the proof of Lemma 4.2 [`lem:pattern-algebra`]): fifth conjunct, on the actual
  Berezin integral (its equality to the matching sum was proved first).
* Fixed-count extraction (the proof of Lemma 4.2 [`lem:pattern-algebra`]): sixth conjunct. `count` depends on the
  matching alone. Its first equality identifies the polynomial coefficient with
  the restricted matching sum; its second equality is the extracted gauge law.
* The free source is retained separately by `bipartiteFreeSource` in the
  normalized exponential.
* Infinite volume (Lemma 4.2 [`lem:pattern-algebra`]; the proof of Lemma 4.2 [`lem:pattern-algebra`]): deliberately omitted
  (it would use the weighted local-statistics input of KOS06, Theorem 4.3, stated as
  `WeightedBulkLocalStatisticsInput` in `External/WeightedBulkLocalStatistics.lean`; this file does not use it). Thus the aggregate is the
  finite part of the lemma, not a claim of the entire lemma.
* The separate label-truncation node remains `labelTruncation` in
  `Patterns.lean`; no declaration for it is replaced here.

Proof route: row-replacement determinant identity for weighted inserted pairs;
repeated black endpoints vanish; surviving family insertions are exactly the
allowed families in F(M); commute finite sums; cancel the common phase only in
the normalized clause. All exponentials used here are exact terminating series.
-/

end TiltedIsing.Impl.Dimers

end
