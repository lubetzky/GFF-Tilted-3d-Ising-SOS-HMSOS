-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.InteractingWitnessTailSector
public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailEnvelopeStatement
public import TiltedIsing.Impl.RG.MarkedEnvelopeInsertion

/-! # `thm:interacting-witness-tail`: assembly from the coefficient-RG output

PROVEN UNDER FURTHER ASSUMPTIONS. `interactingWitnessTailEnvelope_of_coefficientRg` proves the
Prop `InteractingWitnessTailEnvelopeStatement` (Theorem 5.48 [`thm:interacting-witness-tail`],
under the condition (W) ) from two explicit premises,
`CoefficientRgWitnessInsertionStatement` (the analytic output of `prop:witness-first-integration`,
`lem:one-insertion-rg`, the four-character reconstruction and the canonical normalization bound) and
`CoefficientRgTunedCentralSectorStatement` (what the proof takes from `prop:fixed-zero-tuning` and
`prop:interacting-central-sector`). Neither premise is proved in this repository. The exact
insertion `lem:overlapping-witness-insertion` is used as a compiled theorem
(`overlappingWitnessInsertion_node_of_envelopeBounds`), through
`canonicalNumerator_eq_sum_witnessInsertionBerezin`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- Elementary: an exponential is dominated by every power, uniformly on `s ≥ 0`
(`e^{-cs} ≤ C_q (1+s)^{-q}`, the last assertion of Theorem 5.48 [`thm:interacting-witness-tail`]). -/
theorem exp_neg_mul_le_poly (c q : ℝ) (hc : 0 < c) (hq : 0 < q) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ s : ℝ, 0 ≤ s → Real.exp (-c * s) ≤ Cq * (1 + s) ^ (-q) := by
  set m : ℝ := max 1 (q / c) with hm
  have hm1 : 1 ≤ m := le_max_left _ _
  have hmq : q / c ≤ m := le_max_right _ _
  have hmpos : 0 < m := lt_of_lt_of_le one_pos hm1
  refine ⟨m ^ q, Real.rpow_pos_of_pos hmpos q, fun s hs => ?_⟩
  have h1s : 0 < 1 + s := by linarith
  have key : (1 + s) ^ q ≤ m ^ q * Real.exp (c * s) := by
    have hu : 0 ≤ c * s / q := by positivity
    have h1 : 1 + s ≤ m * Real.exp (c * s / q) := by
      have hs' : s ≤ m * (c * s / q) := by
        calc s = (q / c) * (c * s / q) := by field_simp
          _ ≤ m * (c * s / q) := mul_le_mul_of_nonneg_right hmq hu
      have := Real.add_one_le_exp (c * s / q)
      nlinarith
    calc (1 + s) ^ q ≤ (m * Real.exp (c * s / q)) ^ q :=
          Real.rpow_le_rpow h1s.le h1 hq.le
      _ = m ^ q * Real.exp (c * s) := by
          rw [Real.mul_rpow hmpos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          field_simp
  have hq' : 0 < (1 + s) ^ q := Real.rpow_pos_of_pos h1s q
  have hmq' : 0 < m ^ q := Real.rpow_pos_of_pos hmpos q
  rw [Real.rpow_neg h1s.le, neg_mul, Real.exp_neg]
  calc (Real.exp (c * s))⁻¹ = m ^ q / (m ^ q * Real.exp (c * s)) := by
        field_simp
    _ ≤ m ^ q / (1 + s) ^ q :=
        div_le_div_of_nonneg_left hmq'.le hq' key
    _ = m ^ q * ((1 + s) ^ q)⁻¹ := div_eq_mul_inv _ _

/-- The all-order polynomial bound of `InteractingWitnessUniformBounds` follows from the exponential
one, for every branch that is monotone in its bound. -/
theorem interactingWitnessUniformBounds_of_exp
    (branch : ℝ → (ℕ → ℝ → Prop) → Prop) (B : ℝ → ℝ)
    (hmono : ∀ β (b₁ b₂ : ℕ → ℝ → Prop), (∀ s v, b₁ s v → b₂ s v) →
      branch β b₁ → branch β b₂)
    (C c : ℝ) (hC : 0 < C) (hc : 0 < c)
    (hexp : ∀ᶠ β : ℝ in atTop,
      branch β (fun s value => value ≤ C * Real.exp (-c * max (s : ℝ) (B β)))) :
    InteractingWitnessUniformBounds branch B := by
  refine ⟨C, c, hC, hc, hexp, fun q hq => ?_⟩
  obtain ⟨Cq, hCq, hpoly⟩ := exp_neg_mul_le_poly c q hc hq
  refine ⟨C * Cq, mul_pos hC hCq, ?_⟩
  filter_upwards [hexp] with β hβ
  refine hmono β _ _ (fun s v hv => ?_) hβ
  have hs : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
  calc v ≤ C * Real.exp (-c * max (s : ℝ) (B β)) := hv
    _ ≤ C * Real.exp (-c * (s : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
        nlinarith [le_max_left (s : ℝ) (B β)]
    _ ≤ C * (Cq * (1 + (s : ℝ)) ^ (-q)) :=
        mul_le_mul_of_nonneg_left (hpoly (s : ℝ) hs) hC.le
    _ = C * Cq * (1 + (s : ℝ)) ^ (-q) := by ring

/-- Second assertion of `thm:interacting-witness-tail` (Theorem 5.48 [`thm:interacting-witness-tail`]), exponential form: the
prescribed-sector probability of the witness event is bounded by `(C/c_*) e^{-c max(s,B_β)}`, for all
triangles `x`, all `s ≥ 1` and all large `n`, from the canonical assertion `hcan` for the family and
the tuned-weight/central-sector input `hTS` (the proof of Theorem 5.48 [`thm:interacting-witness-tail`]). CONDITIONAL on `hTS` and `hcan`.

Quantifier order. `K` compact positive slopes fixed first; then `C, c` (depending on `K`), `β` large, `N = N(β)`, and the torus data. -/
theorem interactingWitnessSectorTail_of_canonicalTail
    (hTS : CoefficientRgTunedCentralSectorStatement)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ) (marked : RGMarkedEnvelopeBounds D)
    (hcan : InteractingWitnessCanonicalTail D marked)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ᶠ β : ℝ in atTop, β ∈ D.betaRange → ∃ N : ℕ,
        ∀ ξ ∈ D.parameterRange, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
            T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
                (physicalTorusOrientationCounts n Θ₁ Θ₂) (marked.marked β ξ T hT) x s ≤
                C * Real.exp (-c * max (s : ℝ) (D.fatSize β)) := by
  obtain ⟨Kw, hKw, cStar, hcStar, hevTS⟩ := hTS Ξ D K hK
  obtain ⟨C, c, hC, hc, hevcan⟩ := hcan Kw hKw
  refine ⟨C / cStar, c, by positivity, hc, ?_⟩
  filter_upwards [hevTS, hevcan] with β h₁ h₂ hβ
  obtain ⟨N₁, hN₁⟩ := h₁ hβ
  obtain ⟨N₂, hN₂⟩ := h₂ hβ
  refine ⟨max N₁ N₂, fun ξ hξ n Θ₁ Θ₂ hn hslope T hT hscale hlat x s hs => ?_⟩
  have hn₁ : N₁ ≤ (n : ℕ) := le_trans (le_max_left _ _) hn
  have hn₂ : N₂ ≤ (T.scale : ℕ) := by
    rw [hscale]; exact le_trans (le_max_right _ _) hn
  obtain ⟨w, hwK, hmass⟩ := hN₁ ξ hξ n Θ₁ Θ₂ hn₁ hslope T hT hscale hlat
  have hcanb := hN₂ ξ hξ T hT hn₂ w hwK x s hs
  have hF : ∀ M : RGTorusPerfectEdgeMatching T,
      0 < rgTorusPatternCompletion (D.torusCoefficient β ξ T hT) M.1 :=
    fun M => D.torusWeight_positive β hβ ξ hξ T hT M
  have hle : ∀ M : RGTorusPerfectEdgeMatching T,
      interactingWitnessIndicator (interactingWitnessEvent (marked.marked β ξ T hT) x s M.1) ≤
        interactingWitnessCount (marked.marked β ξ T hT) x s M.1 := fun M =>
    interactingWitness_event_le_count_of_envelopeBounds D marked w.toLiquidHoneycombWeights β hβ ξ
      hξ T hT (D.fatSize β) (marked.marked_size β hβ ξ hξ T hT) x s hs M.1
  have h := interactingWitnessSectorProbability_le_of_sectorMass
    (D.torusCoefficient β ξ T hT) hF w.toLiquidHoneycombWeights
    (physicalTorusOrientationCounts n Θ₁ Θ₂) (marked.marked β ξ T hT) x s hle cStar hcStar hmass
  refine h.trans ?_
  rw [div_le_iff₀ hcStar]
  calc interactingWitnessCanonicalExpectation (D.torusCoefficient β ξ T hT)
        w.toLiquidHoneycombWeights (marked.marked β ξ T hT) x s
      ≤ C * Real.exp (-c * max (s : ℝ) (D.fatSize β)) := hcanb
    _ = C / cStar * Real.exp (-c * max (s : ℝ) (D.fatSize β)) * cStar := by
        field_simp

/-- Theorem 5.48 [`thm:interacting-witness-tail`]: CONDITIONAL proof, from the coefficient-RG
output `hRG` (`prop:witness-first-integration`, `lem:one-insertion-rg`, four-character
reconstruction, canonical normalization; §5.6 [`sec:interacting-witnesses`]; the proof of Theorem 5.39 [`thm:canonical-local-limit`]) and the tuned
central-sector input `hTS` (`prop:fixed-zero-tuning`, `prop:interacting-central-sector`;
Proposition 5.40 [`prop:fixed-zero-tuning`]; Proposition 5.42 [`prop:interacting-central-sector`]). The exact insertion (Lemma 5.45 [`lem:overlapping-witness-insertion`]) is a compiled theorem. The statement proved is
`InteractingWitnessTailEnvelopeStatement` verbatim, which contains no premise. -/
theorem interactingWitnessTailEnvelope_of_coefficientRg
    (hRG : CoefficientRgWitnessInsertionStatement)
    (hTS : CoefficientRgTunedCentralSectorStatement) :
    InteractingWitnessTailEnvelopeStatement := by
  intro Ξ _ D marked
  have hcan : InteractingWitnessCanonicalTail D marked := fun K hK =>
    interactingWitnessCanonicalTail_of_insertionRg hRG D marked K hK
  refine ⟨fun K hK => ?_, fun K hK => ?_⟩
  · obtain ⟨C, c, hC, hc, hev⟩ := hcan K hK
    refine interactingWitnessUniformBounds_of_exp _ _ ?_ C c hC hc hev
    intro β b₁ b₂ hb h hβ
    obtain ⟨N, hN⟩ := h hβ
    exact ⟨N, fun ξ hξ T hT hNT w hw x s hs => hb _ _ (hN ξ hξ T hT hNT w hw x s hs)⟩
  · obtain ⟨C, c, hC, hc, hev⟩ :=
      interactingWitnessSectorTail_of_canonicalTail hTS D marked hcan K hK
    refine interactingWitnessUniformBounds_of_exp _ _ ?_ C c hC hc hev
    intro β b₁ b₂ hb h hβ
    obtain ⟨N, hN⟩ := h hβ
    exact ⟨N, fun ξ hξ n Θ₁ Θ₂ hn hsl T hT hsc hlat x s hs =>
      hb _ _ (hN ξ hξ n Θ₁ Θ₂ hn hsl T hT hsc hlat x s hs)⟩

/-- The HMSOS instance: the prescribed-sector clause of `thm:interacting-witness-tail` for the
HMSOS family with the record `hmsosRgMarkedEnvelopeBounds` (CONDITIONAL, same premises). -/
theorem hmsosInteractingWitnessTail_of_coefficientRg
    (hRG : CoefficientRgWitnessInsertionStatement)
    (hTS : CoefficientRgTunedCentralSectorStatement)
    (K : Set (ℝ × ℝ)) (hK : CompactPositiveSlopes K) :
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
  hmsosInteractingWitnessTail_of_envelopeStatement
    (interactingWitnessTailEnvelope_of_coefficientRg hRG hTS) K hK

end
end TiltedIsing.Impl.Transfer
end

/-!
## `interactingWitnessTailEnvelope_of_coefficientRg`
## (PROVEN UNDER FURTHER ASSUMPTIONS; conditional on `hRG` and `hTS`)

Source: Theorem 5.48 [`thm:interacting-witness-tail`] (statement), the proof of Theorem 5.48 [`thm:interacting-witness-tail`] (proof).

Lean statement:

```lean
theorem interactingWitnessTailEnvelope_of_coefficientRg
 (hRG: CoefficientRgWitnessInsertionStatement)
 (hTS: CoefficientRgTunedCentralSectorStatement):
 InteractingWitnessTailEnvelopeStatement
```

(`InteractingWitnessTailEnvelopeStatement`, `HmsosInteractingWitnessTailEnvelopeStatement.lean`, is
the source statement with the faithful condition (W); it has no premise beyond
`D` and `marked`.)

* Quantifier order of the conclusion (unchanged from the statement): `Ξ, D, marked`; compact set
 (`K` of normalized liquid weights, resp. compact positive slopes) fixed first; then `C, c` and the
 polynomial constants `C_q`; `β` large; `N = N(β)`; torus data; `x`, `s ≥ 1`.
* Constants: canonical branch `C = 4C'/c₂`, `c = c₁`; sector branch `C/c_*` with `C, c` the canonical
 constants at the compact set `Kw` of `hTS`; `C_q` from `exp_neg_mul_le_poly`.
* Premises and where they are to be discharged. `hRG`: the coefficient-RG packets (see the docstring of
 `interactingWitnessCanonicalTail_of_insertionRg`). `hTS`: the tuning and central-sector
 statements (see the statement in `InteractingWitnessTailSector.lean`). Neither is proved in this
 repository; the exact insertion (`lem:overlapping-witness-insertion`) IS a compiled theorem.
* Not claimed: this is not an unconditional proof of the source theorem and must not be registered
 as one.

## `hmsosInteractingWitnessTail_of_coefficientRg` (CONDITIONAL)

The prescribed-sector clause for the HMSOS family with `hmsosRgMarkedEnvelopeBounds`; same premises,
same conclusion as `hmsosInteractingWitnessTail_of_envelopeStatement`.
-/
