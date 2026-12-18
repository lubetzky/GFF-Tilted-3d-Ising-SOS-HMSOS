-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessTailCanonical
public import TiltedIsing.Impl.Lozenge.TorusExactSector
public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertion

/-! # Interacting witness tails: the prescribed-sector assertion from the canonical assertion

Theorem 5.48 [`thm:interacting-witness-tail`], second assertion, the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. The
source argument: the prescribed-sector law `ν_n` is the canonical law at the tuned weights of
`prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]) conditioned on the target sector `𝒞_N`, because the factor
`∏_r ω_r^{N_r(M)}` is constant on the sector; the tuned weights lie in a compact liquid set, so the
canonical assertion applies; `prop:interacting-central-sector` (Proposition 5.42 [`prop:interacting-central-sector`]) gives
`μ^can(𝒞_N) ≥ c_*`; positivity and `1_{ℬ_x(s)} ≤ T_{x,s}` give
`ν_n(ℬ_x(s)) ≤ μ^can(T_{x,s})/μ^can(𝒞_N) ≤ (C/c_*) e^{-c max(s,B_β)}`.

This module proves exactly that deduction, from an explicit premise recording what the source takes
from `prop:fixed-zero-tuning` and `prop:interacting-central-sector` (the Prop
`CoefficientRgTunedCentralSectorStatement`, NOT proved here and used only in conditional helpers),
and the polynomial-tail consequence (Theorem 5.48 [`thm:interacting-witness-tail`]).
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- The canonical probability of the orientation-count sector `{N_r(M) = k_r}` at liquid weights
`w` and coefficients `coeff` (the ratio `μ^can_{N,ω}(𝒞_N)` of eq. (5.55) [`eq:interacting-central-sector`]). -/
def interactingWitnessCanonicalSectorMass {T : RGTorusShape}
    (coeff : RGTorusPattern T → ℝ) (w : LiquidHoneycombWeights) (k : Fin 3 → ℕ) : ℝ :=
  (∑' M : RGTorusPerfectEdgeMatching T,
      if (fun i => (M.1.filter (fun e => e.2 = i)).card) = k then
        interactingWitnessCanonicalWeight coeff w M else 0) /
    (∑' M : RGTorusPerfectEdgeMatching T, interactingWitnessCanonicalWeight coeff w M)

/-- What the proof of Theorem 5.48 [`thm:interacting-witness-tail`] takes from `prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]) and
`prop:interacting-central-sector` (Proposition 5.42 [`prop:interacting-central-sector`]) (CONDITIONAL INPUT; not proved in this
repository; used only in `..._of_...` helpers, never in a source statement).

Content. Fix a compact positive slope set `K`. The tuned liquid weights for the target counts
`(nΘ₁, nΘ₂, n²)` lie in a compact set `Kw` of normalized liquid weights (the tuned weights are within
`C d_β` of the free weights `ω̄(ρ)`, which are continuous and liquid on the compact density set image
of `K`; a common rescaling of the weights changes neither the canonical law nor its sector
conditioning, §5.6 [`sec:interacting-witnesses`]), and the canonical sector probability at the tuned weights is at least
`c_* > 0`, uniformly (`eq:interacting-central-sector`).

Form. `Kw` and `c_*` are chosen after `K` and before `β`; `N` after `β`; the tuned weight may depend
on every datum of the torus (the source: any weights supplied by the tuning). -/
def CoefficientRgTunedCentralSectorStatement : Prop :=
  ∀ (Ξ : Type) [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
    ∃ Kw : Set NormalizedLiquidWeight, IsCompact Kw ∧ ∃ cStar : ℝ, 0 < cStar ∧
      ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
            ∃ w ∈ Kw, cStar ≤ interactingWitnessCanonicalSectorMass
              (D.torusCoefficient β ξ T hT) w.toLiquidHoneycombWeights
              (physicalTorusOrientationCounts n Θ₁ Θ₂)

/-- The canonical assertion of `thm:interacting-witness-tail` (first branch, exponential form), for
an admissible family `D` with its condition-(W) record. This is the property used for the tuned
weights in the proof of Theorem 5.48 [`thm:interacting-witness-tail`]; `interactingWitnessCanonicalTail_of_insertionRg` proves it under the
coefficient-RG output. -/
def InteractingWitnessCanonicalTail {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D) : Prop :=
  ∀ K : Set NormalizedLiquidWeight, IsCompact K →
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
          N ≤ (T.scale : ℕ) → ∀ w ∈ K,
          ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
            interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT)
              w.toLiquidHoneycombWeights (marked.marked β ξ T hT) x s ≤
              C * Real.exp (-c * max (s : ℝ) (D.fatSize β))

/-- The edge-weight product depends on a matching only through its orientation counts: it equals
`ω_c^{N_0} ω_b^{N_1} ω_a^{N_2}` (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]: the factor `∏_r ω_r^{N_r(M)}`). -/
theorem liquidEdgeWeightProduct_eq_prod_counts {T : RGTorusShape} (w : LiquidHoneycombWeights)
    (M : RGTorusPerfectEdgeMatching T) :
    liquidEdgeWeightProduct w M =
      w.c ^ (M.1.filter (fun e => e.2 = 0)).card * w.b ^ (M.1.filter (fun e => e.2 = 1)).card *
        w.a ^ (M.1.filter (fun e => e.2 = 2)).card := by
  classical
  unfold liquidEdgeWeightProduct
  have h : ∀ e : RGTorusEdgeOrbit T, e.2 = 0 ∨ e.2 = 1 ∨ e.2 = 2 := by
    intro e
    rcases e with ⟨_, i⟩
    fin_cases i <;> simp
  rw [← Finset.prod_filter_mul_prod_filter_not M.1 (fun e => e.2 = 0)]
  rw [← Finset.prod_filter_mul_prod_filter_not (M.1.filter fun e => ¬ e.2 = 0)
    (fun e => e.2 = 1)]
  have h0 : ∏ e ∈ M.1.filter (fun e => e.2 = 0),
      (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) =
        w.c ^ (M.1.filter (fun e => e.2 = 0)).card := by
    rw [Finset.prod_congr rfl (g := fun _ => w.c)]
    · simp
    · intro e he
      simp [(Finset.mem_filter.mp he).2]
  have h1 : ∏ e ∈ (M.1.filter fun e => ¬ e.2 = 0).filter (fun e => e.2 = 1),
      (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) =
        w.b ^ (M.1.filter (fun e => e.2 = 1)).card := by
    rw [Finset.prod_congr rfl (g := fun _ => w.b)]
    · rw [Finset.prod_const]
      congr 2
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, b⟩
        exact ⟨a, b⟩
      · rintro ⟨a, b⟩
        exact ⟨⟨a, by simp [b]⟩, b⟩
    · intro e he
      have := (Finset.mem_filter.mp he).2
      have h0' := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      simp [this, h0']
  have h2 : ∏ e ∈ (M.1.filter fun e => ¬ e.2 = 0).filter (fun e => ¬ e.2 = 1),
      (if e.2 = 0 then w.c else if e.2 = 1 then w.b else w.a) =
        w.a ^ (M.1.filter (fun e => e.2 = 2)).card := by
    rw [Finset.prod_congr rfl (g := fun _ => w.a)]
    · rw [Finset.prod_const]
      congr 2
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        refine ⟨a, ?_⟩
        rcases h e with h' | h' | h'
        · exact absurd h' b
        · exact absurd h' c
        · exact h'
      · rintro ⟨a, b⟩
        exact ⟨⟨a, by simp [b]⟩, by simp [b]⟩
    · intro e he
      have h1' := (Finset.mem_filter.mp he).2
      have h0' := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      simp [h1', h0']
  rw [h0, h1, h2]
  ring

/-- The sector comparison of the proof of Theorem 5.48 [`thm:interacting-witness-tail`]: for positive pattern completions, positive liquid
weights and a witness family with `1_{ℬ_x(s)} ≤ T_{x,s}`, the prescribed-sector probability of the
witness event is at most the canonical expected witness count divided by the canonical sector mass.
The only analytic input is `cStar ≤ μ^can(𝒞_N)`. -/
theorem interactingWitnessSectorProbability_le_of_sectorMass
    {T : RGTorusShape} (coeff : RGTorusPattern T → ℝ)
    (hF : ∀ M : RGTorusPerfectEdgeMatching T, 0 < rgTorusPatternCompletion coeff M.1)
    (w : LiquidHoneycombWeights) (k : Fin 3 → ℕ)
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator (interactingWitnessEvent family x s M.1) ≤
        interactingWitnessCount family x s M.1)
    (cStar : ℝ) (hc : 0 < cStar)
    (hmass : cStar ≤ interactingWitnessCanonicalSectorMass coeff w k) :
    interactingWitnessSectorProbability coeff k family x s ≤
      interactingWitnessCanonicalExpectation coeff w family x s / cStar := by
  classical
  have hωpos : ∀ M : RGTorusPerfectEdgeMatching T, 0 < liquidEdgeWeightProduct w M := by
    intro M
    unfold liquidEdgeWeightProduct
    refine Finset.prod_pos fun e _ => ?_
    split_ifs
    · exact w.c_pos
    · exact w.b_pos
    · exact w.a_pos
  set ωk : ℝ := w.c ^ k 0 * w.b ^ k 1 * w.a ^ k 2 with hωk
  have hωkpos : 0 < ωk := by
    have := w.a_pos; have := w.b_pos; have := w.c_pos
    positivity
  have hωsec : ∀ M : RGTorusPerfectEdgeMatching T,
      (fun i => (M.1.filter (fun e => e.2 = i)).card) = k → liquidEdgeWeightProduct w M = ωk := by
    intro M hM
    have h0 : (M.1.filter (fun e => e.2 = 0)).card = k 0 := congrFun hM 0
    have h1 : (M.1.filter (fun e => e.2 = 1)).card = k 1 := congrFun hM 1
    have h2 : (M.1.filter (fun e => e.2 = 2)).card = k 2 := congrFun hM 2
    rw [liquidEdgeWeightProduct_eq_prod_counts, h0, h1, h2]
  unfold interactingWitnessSectorProbability interactingWitnessCanonicalExpectation
    interactingWitnessCanonicalSectorMass at *
  simp only [interactingWitnessSectorWeight, tsum_fintype] at *
  set insec : RGTorusPerfectEdgeMatching T → Prop :=
    fun M => (fun i => (M.1.filter (fun e => e.2 = i)).card) = k with hinsec
  set Zc : ℝ := ∑ M : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight coeff w M with hZcdef
  set Zk : ℝ := ∑ M : RGTorusPerfectEdgeMatching T,
    (if insec M then interactingWitnessCanonicalWeight coeff w M else 0) with hZkdef
  set S : ℝ := ∑ M : RGTorusPerfectEdgeMatching T,
    (if insec M then rgTorusPatternCompletion coeff M.1 else 0) with hSdef
  set Nb : ℝ := ∑ M : RGTorusPerfectEdgeMatching T,
    (if insec M then rgTorusPatternCompletion coeff M.1 else 0) *
      interactingWitnessIndicator (interactingWitnessEvent family x s M.1) with hNbdef
  set numT : ℝ := ∑ M : RGTorusPerfectEdgeMatching T,
    interactingWitnessCanonicalWeight coeff w M * interactingWitnessCount family x s M.1
    with hnumTdef
  have hcw : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < interactingWitnessCanonicalWeight coeff w M := fun M => by
    rw [interactingWitnessCanonicalWeight_eq]
    exact mul_pos (hF M) (hωpos M)
  have hZc_nonneg : 0 ≤ Zc := Finset.sum_nonneg fun M _ => (hcw M).le
  have hZc_pos : 0 < Zc := by
    rcases hZc_nonneg.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, div_zero] at hmass
      linarith
  have hZk : cStar * Zc ≤ Zk := by
    rw [le_div_iff₀ hZc_pos] at hmass
    exact hmass
  have hZk_eq : Zk = ωk * S := by
    rw [hZkdef, hSdef, Finset.mul_sum]
    refine Finset.sum_congr rfl fun M _ => ?_
    by_cases hM : insec M
    · simp only [hM, if_true]
      rw [interactingWitnessCanonicalWeight_eq, hωsec M hM]
      ring
    · simp [hM]
  have hSpos : 0 < S := by
    have : 0 < ωk * S := by rw [← hZk_eq]; exact lt_of_lt_of_le (mul_pos hc hZc_pos) hZk
    exact (pos_iff_pos_of_mul_pos this).mp hωkpos
  have hnumT_nonneg : 0 ≤ numT :=
    Finset.sum_nonneg fun M _ =>
      mul_nonneg (hcw M).le (interactingWitnessCount_nonneg family x s M.1)
  have hNb : ωk * Nb ≤ numT := by
    rw [hNbdef, Finset.mul_sum]
    refine Finset.sum_le_sum fun M _ => ?_
    by_cases hM : insec M
    · simp only [hM, if_true]
      rw [interactingWitnessCanonicalWeight_eq, hωsec M hM]
      have h1 := hle M
      have hFpos := hF M
      calc ωk * (rgTorusPatternCompletion coeff M.1 *
              interactingWitnessIndicator (interactingWitnessEvent family x s M.1))
          = (rgTorusPatternCompletion coeff M.1 * ωk) *
              interactingWitnessIndicator (interactingWitnessEvent family x s M.1) := by ring
        _ ≤ (rgTorusPatternCompletion coeff M.1 * ωk) *
              interactingWitnessCount family x s M.1 :=
            mul_le_mul_of_nonneg_left h1 (mul_pos hFpos hωkpos).le
    · simp only [hM, if_false, zero_mul, mul_zero]
      exact mul_nonneg (hcw M).le (interactingWitnessCount_nonneg family x s M.1)
  rw [div_le_iff₀ hSpos]
  have hNb' : Nb ≤ numT / ωk := by rw [le_div_iff₀ hωkpos]; linarith
  refine hNb'.trans ?_
  rw [div_div, div_mul_eq_mul_div, div_le_div_iff₀ hωkpos (mul_pos hZc_pos hc)]
  have : numT * (Zc * cStar) ≤ numT * (ωk * S) := by
    refine mul_le_mul_of_nonneg_left ?_ hnumT_nonneg
    rw [← hZk_eq]; linarith
  nlinarith [this]

end
end TiltedIsing.Impl.Transfer
end

/-!
## `interactingWitnessSectorProbability_le_of_sectorMass` (UNCONDITIONAL)

Source: the proof of Theorem 5.48 [`thm:interacting-witness-tail`] (the displayed chain `ν_n(ℬ) = μ^can(ℬ ∩ 𝒞_N)/μ^can(𝒞_N) ≤
μ^can(T_{x,s})/μ^can(𝒞_N)`). Lean: for positive pattern completions `hF`, liquid weights `w`, a
family with `1_{ℬ_x(s)} ≤ T_{x,s}` (`hle`) and `cStar ≤ interactingWitnessCanonicalSectorMass`, the
prescribed-sector probability of the event is at most the canonical expected count divided by `cStar`.
No analytic premise: the proof uses that `∏_r ω_r^{N_r(M)}` is constant on the sector
(`liquidEdgeWeightProduct_eq_prod_counts`).

## `CoefficientRgTunedCentralSectorStatement` (PREMISE; NOT proved)

Source: `prop:fixed-zero-tuning` (Proposition 5.40 [`prop:fixed-zero-tuning`]) and `prop:interacting-central-sector`
(Proposition 5.42 [`prop:interacting-central-sector`], `eq:interacting-central-sector`), as invoked in the proof of Theorem 5.48 [`thm:interacting-witness-tail`]. Content: for a fixed
compact positive slope set `K`, there are a compact set `Kw` of normalized liquid weights and
`c_* > 0` (chosen after `K`, before `β`) such that for `β` large and `n ≥ N(β)` the tuned weights of
the target counts `(nΘ₁, nΘ₂, n²)` lie in `Kw` and give canonical sector probability `≥ c_*`.
To be discharged from `CoefficientRgFixedZeroTuningStatement`,
`CoefficientRgInteractingCentralSectorStatement` (in the forms where the tuning constants
`C₀, c₀, C₁` of the central-sector statement are the tuning's, i.e. the `∀ MP C₀ c₀ C₁` form of
`CoefficientRgStatementsCentralSector.lean`), continuity and liquidity of the free weights `ω̄(ρ)` on
the compact density image of `K`, and the rescaling of the largest weight to one (§5.6 [`sec:interacting-witnesses`]).
Not discharged here; not a source statement.

## `InteractingWitnessCanonicalTail D marked` (a Prop, not a theorem)

The first assertion of `thm:interacting-witness-tail` in exponential form for the pair `(D, marked)`;
the hypothesis `hcan` of `interactingWitnessSectorTail_of_canonicalTail`.
-/
