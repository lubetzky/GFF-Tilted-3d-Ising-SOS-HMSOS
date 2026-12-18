-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.MarkedWitnessFamily
public import TiltedIsing.Impl.Lozenge.GeometryMixedEntropy

/-!
# Counting the marked family

The family in §4.1.3 [`sec:hmsos-rg-verification`] counts patterns, not presentations.
Rooting a presentation at a different triangle of the same support
allows the periodic enumeration to count this family directly.
-/

@[expose] public section
namespace TiltedIsing.Impl.RG
open TiltedIsing.Impl.Lozenge Filter Topology
noncomputable section

/-- Actual marked patterns with fixed size and a specified root triangle,
the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. -/
def rootedMarkedWitnesses (C β : ℝ) (n Θ₁ Θ₂ : ℕ+) (s : ℕ)
    (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) :=
  {W : Finset (Sym2 (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))) //
    W ∈ markedWitnessFamily C β n Θ₁ Θ₂ ∧ W.card = s ∧
      root ∈ TorusPatterns.lozengePatternSupport W}

/-- Changing the existential root does not change the pattern or add a
label. Thus the count of marked patterns is bounded by the existing
six-class count with exactly the budgets. -/
def rootedMarkedWitnesses_toPeriodic {C β : ℝ} {n Θ₁ Θ₂ : ℕ+} {s : ℕ}
    {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    (W : rootedMarkedWitnesses C β n Θ₁ Θ₂ s root) :
    periodicSixUnionPatterns n Θ₁ Θ₂ (Sos.historyRadius β)
      (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
      (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) s root := by
  refine ⟨W.val, ?_⟩
  obtain ⟨hsize, oldroot, p, hp⟩ := W.property.1
  have hr : root ∈ TorusPatterns.lozengePatternSupport p.tiles := by
    rw [hp]
    exact W.property.2.2
  refine ⟨{p with
    size_eq := p.size_eq.trans W.property.2.1
    rooted := hr
    remainder_le := p.remainder_le.trans_eq ?_
    exceptional_le := p.exceptional_le.trans_eq ?_}, hp⟩
  all_goals rw [W.property.2.1]

/-- The enumeration map preserves actual patterns and is injective. -/
theorem rootedMarkedWitnesses_toPeriodic_injective {C β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)} :
    Function.Injective (@rootedMarkedWitnesses_toPeriodic C β n Θ₁ Θ₂ s root) := by
  intro W V h
  apply Subtype.ext
  have hh := congrArg (fun Z : periodicSixUnionPatterns n Θ₁ Θ₂ (Sos.historyRadius β)
    (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
    (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) s root => Z.val) h
  simpa only [rootedMarkedWitnesses_toPeriodic] using hh

/-- A finite periodic six-class family bounds the marked count. This
helper transfers the geometric count without counting roots or choices
of presentations as extra members. -/
theorem rootedMarkedWitnesses_card_le {C β : ℝ} {n Θ₁ Θ₂ : ℕ+}
    {s : ℕ} {root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)}
    [Finite (periodicSixUnionPatterns n Θ₁ Θ₂ (Sos.historyRadius β)
      (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
      (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) s root)] :
    Nat.card (rootedMarkedWitnesses C β n Θ₁ Θ₂ s root) ≤
      Nat.card (periodicSixUnionPatterns n Θ₁ Θ₂ (Sos.historyRadius β)
        (C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
        (C * Sos.historyRadius β ^ 2 / Sos.historyLength β) s root) :=
  Nat.card_le_card_of_injective _ rootedMarkedWitnesses_toPeriodic_injective

/-- The periodic enumeration bound for the actual marked family.
This is the counting input for the proof of Lemma 4.12 [`lem:marked-union-envelopes`]. The explicit scale and
systole conditions are exactly those of the `periodicUnions`;
their eventual discharge is separate from the family-to-family map. -/
theorem rootedMarkedWitnesses_count :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∃ C_l : ℝ → ℝ,
      (∀ l, 2 ≤ l → 1 ≤ C_l l ∧ C_l l ≤ C * l ^ 2) ∧
      ∀ (K β : ℝ) (n Θ₁ Θ₂ : ℕ+) (l : ℝ) (s : ℕ+)
        (root : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
      2 ≤ l → l ≤ Sos.historyRadius β / C →
      Sos.historyRadius β ≤ c * flatTorusSystole n Θ₁ Θ₂ →
      K * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) * l ^ 2 ≤ 1 →
      0 ≤ K * Sos.historyRadius β ^ 2 / Sos.historyLength β →
      K * Sos.historyRadius β ^ 2 / Sos.historyLength β ≤ 1 →
      Finite (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) ∧
      (Nat.card (rootedMarkedWitnesses K β n Θ₁ Θ₂ s root) : ℝ) ≤
        C_l l * Real.exp (C * (l⁻¹ ^ 2 + l / Sos.historyRadius β +
          K * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) * l ^ 2 +
          (flatTorusSystole n Θ₁ Θ₂)⁻¹ +
          sixUnionEntropy (K * Sos.historyRadius β ^ 2 / Sos.historyLength β)) * (s : ℝ)) := by
  obtain ⟨C, c, hC, hc, C_l, hCl, hb⟩ := periodicUnions
  refine ⟨C, c, hC, hc, C_l, hCl, ?_⟩
  intro K β n Θ₁ Θ₂ l s root hl hlR hR hδ hκ hκone
  obtain ⟨hf, hcount⟩ := hb n Θ₁ Θ₂ l (Sos.historyRadius β)
    (K * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β))
    (K * Sos.historyRadius β ^ 2 / Sos.historyLength β) s root hl hlR hR hδ hκ hκone
  letI := hf
  refine ⟨Finite.of_injective _ rootedMarkedWitnesses_toPeriodic_injective, ?_⟩
  exact (Nat.cast_le.mpr rootedMarkedWitnesses_card_le).trans hcount

/-- The enlarged remainder still gives a vanishing grid entropy rate,
the proof of Proposition 3.12 [`prop:mixed-envelopes`]. -/
theorem markedRemainder_entropy_vanishing (C : ℝ) :
    Tendsto (fun β : ℝ =>
      1 / witnessEncodingScale β ^ 2 + witnessEncodingScale β / Sos.historyRadius β +
        C * (Sos.historyThinThreshold β + Sos.historyLength β / Sos.historyBudget β) *
          witnessEncodingScale β ^ 2) atTop (𝓝 0) := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := witnessScale_ratios
  have hd := thinFraction_encodingScale_tendsto
  have h := ((h₁.add h₂).add ((hd.add h₃).const_mul C))
  simp only [add_zero, mul_zero] at h
  convert h using 1
  funext β
  simp only [Sos.historyRadius, Sos.historyLength, Sos.historyBudget,
    Sos.historyThinThreshold, witnessRadius, witnessLength, witnessBudget, witnessPowerScale,
    Real.sqrt_eq_rpow]
  ring

end
end TiltedIsing.Impl.RG

/-!

Approach: enlarge the remainder, transfer the two
geometric presentation budgets, re-root without changing actual patterns,
and inject the rooted marked family into the existing periodic family.
Finite unions commute with tiling closure; exceptional selections and
remainders are bounded by sums without any disjointness assumption.

* `TiltedIsing.Impl.RG.markedWitnessFamily`
* `TiltedIsing.Impl.RG.markedWitnessFamily_properties`
* `TiltedIsing.Impl.RG.markedWitnessFamily_mono`
* `TiltedIsing.Impl.RG.PeriodicStackWitnessConclusion.mem_markedWitnessFamily`
* `TiltedIsing.Impl.RG.mem_markedWitnessFamily_of_fatPresentation`
* `TiltedIsing.Impl.Lozenge.markedUnionEnvelopes_closureUnion`
* `TiltedIsing.Impl.Lozenge.markedClassExceptional_sum_le`
* `TiltedIsing.Impl.Lozenge.markedClassExceptional_bound_of_sizeSum`
* `TiltedIsing.Impl.Lozenge.markedRemainder_bound_of_sizeSum`
* `TiltedIsing.Impl.RG.rootedMarkedWitnesses_toPeriodic_injective`
* `TiltedIsing.Impl.RG.rootedMarkedWitnesses_card_le`
* `TiltedIsing.Impl.RG.rootedMarkedWitnesses_count`
* `TiltedIsing.Impl.RG.markedRemainder_entropy_vanishing`

Source-node delivery:
* `lem:marked-union-envelopes#closure-union`:
 `markedUnionEnvelopes_closureUnion`, with its verbatim statement
 in `GeometryMarkedClosure.lean`.
* §4.1 [`sec:history-image-law`]: the definition and two geometric
 containment helpers, with a verbatim definition in
 `MarkedWitnessFamily.lean`. Full node completion is NOT claimed:
 actual nonzero fat-coefficient containment still requires the
 simultaneous six-class construction in the proof of Proposition 3.12 [`prop:mixed-envelopes`]. The source
 geometric construction is not supplied by the conditional helper.

Remaining envelope steps and dependency readiness:
* `eq:disjoint-collection-budget`: requires `#activity-sum`.
* `eq:marked-collection-budget`: requires the activity and disjoint budgets;
 the rooted family-to-periodic-family counting map is now available.
* `#numerical-bounds`: requires those three numerical steps.
* `#fat-support-count`: the closure bridge and boundary-layer theorem are
 available; mixed envelopes and the numerical bounds remain unproved.
* Full `lem:marked-union-envelopes`: requires numerical bounds and fat-support count.
 -/
