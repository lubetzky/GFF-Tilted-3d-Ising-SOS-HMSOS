-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosInteractingWitnessTailStatement
public import TiltedIsing.Impl.RG.RGMarkedEnvelopeBounds
public import TiltedIsing.Impl.RG.HmsosRgMarkedEnvelopeFinal
import TiltedIsing.Impl.RG.HmsosRgInputApplyFermionInput

/-! # Interacting witness tails with the condition (W) as premise

Theorem 5.48 [`thm:interacting-witness-tail`], with the faithful record `RGMarkedEnvelopeBounds`
 in place of `RGMarkedWitnessBounds` of
`HmsosInteractingWitnessTailStatement.lean`. The two statements are not comparable (the records
differ), so this is a new declaration; the old statement is unchanged. The statement uses the record
only through the marked family `marked.marked`.
-/

@[expose] public section

namespace TiltedIsing.Impl.Transfer

open Filter Topology
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG
open scoped Classical BigOperators

noncomputable section

/-- Theorem 5.48 [`thm:interacting-witness-tail`], for a condition-(W) record
(`it:rg-marked`, Definition 4.4 [`def:rg-witness`]). Body identical to `InteractingWitnessTailStatement` with the premise
`RGMarkedEnvelopeBounds D`. -/
def InteractingWitnessTailEnvelopeStatement : Prop :=
  ∀ (Ξ : Type) [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedEnvelopeBounds D),
    (∀ K : Set NormalizedLiquidWeight, IsCompact K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
            N ≤ (T.scale : ℕ) → ∀ w ∈ K,
            ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
              bound s (interactingWitnessCanonicalExpectation
                (D.torusCoefficient β ξ T hT) w.toLiquidHoneycombWeights
                (marked.marked β ξ T hT) x s)) D.fatSize) ∧
    (∀ K : Set (ℝ × ℝ), CompactPositiveSlopes K →
      InteractingWitnessUniformBounds
        (fun β bound => β ∈ D.betaRange → ∃ N : ℕ,
          ∀ ξ ∈ D.parameterRange, ∀ n Θ₁ Θ₂ : ℕ+, N ≤ (n : ℕ) →
            (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
            ∀ (T : RGTorusShape) (hT : T ∈ D.tori),
              T.scale = n → rgPeriodLattice T.basis = diagonalLattice n Θ₁ Θ₂ →
              ∀ (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ), 1 ≤ s →
                bound s (interactingWitnessSectorProbability (D.torusCoefficient β ξ T hT)
                  (physicalTorusOrientationCounts n Θ₁ Θ₂) (marked.marked β ξ T hT) x s))
        D.fatSize)

/-- Apply the prescribed-sector clause of `thm:interacting-witness-tail` (condition-(W) form) to the
HMSOS family with the record `hmsosRgMarkedEnvelopeBounds`. Counterpart of
`hmsosInteractingWitnessTail_of_statement`. -/
theorem hmsosInteractingWitnessTail_of_envelopeStatement
    (htail : InteractingWitnessTailEnvelopeStatement) (K : Set (ℝ × ℝ))
    (hK : CompactPositiveSlopes K) :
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
  obtain ⟨C, c, hC, hc, hexp, _⟩ :=
    (htail Unit D (hmsosRgMarkedEnvelopeBounds K hK)).2 K hK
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
## `InteractingWitnessTailEnvelopeStatement`

Source: Theorem 5.48 [`thm:interacting-witness-tail`], under the standing hypotheses of
§5.6 [`sec:interacting-witnesses`] (an admissible family `D` and the condition (W), `it:rg-marked`, Definition 4.4 [`def:rg-witness`]).
Lean: the body of `InteractingWitnessTailStatement` (see its statement in
`HmsosInteractingWitnessTailStatement.lean`; quantifier order, compact sets before the constants, and
the two branches are unchanged) with `marked : RGMarkedEnvelopeBounds D`. Premises: none beyond
`D` and the record, both universally quantified inside the statement. It is a statement (a `Prop`),
not a proved result.
-/
