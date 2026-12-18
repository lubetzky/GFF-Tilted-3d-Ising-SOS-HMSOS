-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.DefsAdmissible
public import TiltedIsing.Impl.Lozenge.TorusMatching

/-!
# Interacting witness events and their count

The event and count in §5.6 [`sec:interacting-witnesses`], for a fixed marked family on a
finite honeycomb torus. The witness family is supplied independently of the matching
coefficients, so membership includes witnesses whose coefficient is zero.
-/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge

/-- A marked torus witness occurs in a matching when all its lozenges are edges of the matching,
a perfect matching of orientation-labelled edge orbits (§5.6 [`sec:interacting-witnesses`]). -/
def interactingWitnessOccurs {T : RGTorusShape}
    (M : Finset (RGTorusEdgeOrbit T))
    (W : RGTorusPattern T) : Prop :=
  W.1 ⊆ M

/-- The event `cB_x(s)`: the fixed marked family contains an occurring witness rooted at `x` of
size at least `s` (§5.6 [`sec:interacting-witnesses`]). -/
def interactingWitnessEvent {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : Finset (RGTorusEdgeOrbit T)) : Prop :=
  ∃ W ∈ family, x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W ∧
    interactingWitnessOccurs M W

/-- The count `T_{x,s}(M)`, summing the occurrence indicator over the marked witnesses rooted at
`x` whose size is at least `s` (§5.6 [`sec:interacting-witnesses`]). -/
noncomputable def interactingWitnessCount {T : RGTorusShape}
    (family : Finset (RGTorusPattern T))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ)
    (M : Finset (RGTorusEdgeOrbit T)) : ℝ := by
  classical
  exact ∑ W ∈ family.filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W),
    if interactingWitnessOccurs M W then 1 else 0

/-- The real-valued indicator used in the witness-count bound. -/
noncomputable def interactingWitnessIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

/-- The indicator of `cB_x(s)` is bounded by its witness count. The family comes from the
translation-covariant `it:rg-marked` data, and its membership predicate is separate from the
pattern coefficient (§5.6 [`sec:interacting-witnesses`]). -/
theorem interactingWitness_event_le_count
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D) (weights : LiquidHoneycombWeights)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (Bβ : ℝ)
    (hB : ∀ W ∈ marked.marked β ξ T hT,
      Bβ ≤ (rgTorusPatternSize W : ℝ))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : Finset (RGTorusEdgeOrbit T)) :
    interactingWitnessIndicator
        (interactingWitnessEvent (marked.marked β ξ T hT) x s M) ≤
      interactingWitnessCount (marked.marked β ξ T hT) x s M := by
  classical
  by_cases he : interactingWitnessEvent (marked.marked β ξ T hT) x s M
  · obtain ⟨W, hW, hx, hsW, hocc⟩ := he
    have hEvent : interactingWitnessEvent (marked.marked β ξ T hT) x s M :=
      ⟨W, hW, hx, hsW, hocc⟩
    let F := (marked.marked β ξ T hT).filter (fun W =>
      x ∈ rgTorusPatternSupport W ∧ s ≤ rgTorusPatternSize W)
    have hmem : W ∈ F := by
      simp [F, hW, hx, hsW]
    have hsingle :
        (if interactingWitnessOccurs M W then (1 : ℝ) else 0) ≤
          ∑ W ∈ F, if interactingWitnessOccurs M W then (1 : ℝ) else 0 :=
      Finset.single_le_sum (s := F)
        (f := fun W => if interactingWitnessOccurs M W then (1 : ℝ) else 0)
        (fun W _ => by split_ifs <;> norm_num) hmem
    have hcount : (1 : ℝ) ≤
        interactingWitnessCount (marked.marked β ξ T hT) x s M := by
      calc
        1 = (if interactingWitnessOccurs M W then (1 : ℝ) else 0) := by simp [hocc]
        _ ≤ ∑ W ∈ F, if interactingWitnessOccurs M W then (1 : ℝ) else 0 := hsingle
        _ = interactingWitnessCount (marked.marked β ξ T hT) x s M := by
          simp [interactingWitnessCount, F]
    rw [interactingWitnessIndicator, if_pos hEvent]
    exact hcount
  · rw [interactingWitnessIndicator, if_neg he]
    have hcount : 0 ≤ interactingWitnessCount (marked.marked β ξ T hT) x s M := by
      unfold interactingWitnessCount
      positivity
    exact hcount

end TiltedIsing.Impl.RG

/-!
## `sec:interacting-witnesses#witness-count`

Verbatim target declaration:

```lean
theorem interactingWitness_event_le_count
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (marked : RGMarkedWitnessBounds D) (weights : LiquidHoneycombWeights)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    (T : RGTorusShape) (hT : T ∈ D.tori) (Bβ : ℝ)
    (hB : ∀ W ∈ marked.marked β ξ T hT,
      Bβ ≤ (rgTorusPatternSize W : ℝ))
    (x : QuotientHexVertex (rgPeriodLattice T.basis)) (s : ℕ) (hs : 1 ≤ s)
    (M : Finset (RGTorusEdgeOrbit T)) :
    interactingWitnessIndicator
        (interactingWitnessEvent (marked.marked β ξ T hT) x s M) ≤
      interactingWitnessCount (marked.marked β ξ T hT) x s M
```

* `it:rg-marked` holds: `marked : RGMarkedWitnessBounds D`; its translation covariance is a field
  of this source structure.
* `scW_N` is the translation-covariant family of connected patterns: the family is
  `marked.marked β ξ T hT`; connectedness is part of `RGTorusPattern`.
* Witness size is at least `B_β`: `hB`.
* Largest edge weight normalized to one: `weights : LiquidHoneycombWeights`, whose type carries
  the `max_eq_one` field.
* Fixed triangle `x` and `s ≥ 1`: `x`, `s`, `hs`.
* Event definition: `interactingWitnessEvent` is the existential in §5.6 [`sec:interacting-witnesses`].
* Count definition: `interactingWitnessCount` is the finite sum of occurrence indicators in
  §5.6 [`sec:interacting-witnesses`].
* Pointwise indicator inequality and coefficient-independent family membership: the conclusion
  and the separate `family` parameter, which never inspects a coefficient.

The finite quotient is exactly the `RGTorusShape` carrier; no separate finite-quotient sentence
is omitted for this node.

-/

