-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryReferenceSummands

/-! # Well-defined literal planar history sums on a common physical lift

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The coefficients remain the
literal intrinsic history sums. Reference independence is proved by
reindexing their actual decorated histories, with the source tests.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Exhaustive footprint restriction of all three literal coefficient sums.
This does not sum over references, windows, or representation witnesses. -/
theorem planarHistory_parts_restrict_to_pattern (φ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (P : Set OrientedReferenceFace)
    (hP : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆ P) :
    sosPlanarEnlargedCoefficientAt φ β Q =
      (∑' h : SosFinitePlanarPatternHistory φ P,
        if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
    sosPlanarEnlargedThinCoefficientAt φ β Q =
      (∑' h : SosFinitePlanarPatternHistory φ P,
        if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then
          ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
    sosPlanarEnlargedFatCoefficientAt φ β Q =
      (∑' h : SosFinitePlanarPatternHistory φ P,
        if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then
          ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) := by
  have hsup (h : SosFinitePlanarHistory φ) (hi : h.summandIncluded β Q) :
      ∀ d, h.assignedFootprint d ⊆ P :=
    fun d => (h.assignedFootprint_subset_of_summandIncluded β hR Q hi d).trans hP
  refine ⟨?_, ?_, ?_⟩
  · symm
    unfold sosPlanarEnlargedCoefficientAt
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | ∀ d, h.assignedFootprint d ⊆ P})
      (f := fun h => if h.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg hi))
  · symm
    unfold sosPlanarEnlargedThinCoefficientAt
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | ∀ d, h.assignedFootprint d ⊆ P})
      (f := fun h => if h.summandIncluded β Q ∧ h.summandThin β Q then
        ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg (fun hh => hi hh.1)))
  · symm
    unfold sosPlanarEnlargedFatCoefficientAt
    apply tsum_subtype_eq_of_support_subset
      (s := {h : SosFinitePlanarHistory φ | ∀ d, h.assignedFootprint d ⊆ P})
      (f := fun h => if h.summandIncluded β Q ∧ ¬ h.summandThin β Q then
        ENNReal.ofReal (Real.exp (-β * h.excess)) else 0)
    intro h hn
    by_cases hi : h.summandIncluded β Q
    · exact hsup h hi
    · exact False.elim (hn (if_neg (fun hh => hi hh.1)))

/-- Reference independence of the literal full, thin and fat planar
history sums for references carrying the same physical lift of the pattern.
The transport preserves the actual histories, not only their scalar sums. -/
theorem sosPlanarEnlargedParts_eq_of_commonLift (φ ψ : PlanarFootprintReference)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (Q : Finset (HexVertex × HexVertex))
    (hQφ : (Q : Set _) ⊆ φ.tiling) (hQψ : (Q : Set _) ⊆ ψ.tiling)
    (hlift : {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
      {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}) :
    sosPlanarEnlargedCoefficientAt φ β Q = sosPlanarEnlargedCoefficientAt ψ β Q ∧
    sosPlanarEnlargedThinCoefficientAt φ β Q = sosPlanarEnlargedThinCoefficientAt ψ β Q ∧
    sosPlanarEnlargedFatCoefficientAt φ β Q = sosPlanarEnlargedFatCoefficientAt ψ β Q := by
  let P := {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}
  have hPφ : P ⊆ orientedReferenceFaces φ.spin := fun _ hq => hq.1
  have hPψ : P ⊆ orientedReferenceFaces ψ.spin := by
    rw [show P = {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} from hlift]
    exact fun _ hq => hq.1
  have hφ := planarHistory_parts_restrict_to_pattern φ β hR Q P (fun _ hq => hq)
  have hψ := planarHistory_parts_restrict_to_pattern ψ β hR Q P (by rw [← hlift])
  let e := planarHistory_patternHistoryEquiv φ ψ P hPφ hPψ
  have hI (h : SosFinitePlanarPatternHistory φ P) :
      (e h).1.summandIncluded β Q ↔ h.1.summandIncluded β Q :=
    planarHistory_patternHistoryEquiv_included_iff φ ψ P hPφ hPψ Q hQφ hQψ β h
  have hT (h : SosFinitePlanarPatternHistory φ P) :
      (e h).1.summandThin β Q ↔ h.1.summandThin β Q := h.1.rebase_summandThin ψ P h.2 hPψ β Q
  have hE (h : SosFinitePlanarPatternHistory φ P) : (e h).1.excess = h.1.excess :=
    (planarHistory_patternHistoryEquiv_excess φ ψ P hPφ hPψ h).2.2
  refine ⟨?_, ?_, ?_⟩
  · rw [hφ.1, hψ.1, ← e.tsum_eq]
    apply tsum_congr
    intro h
    simp only [hI, hE]
  · rw [hφ.2.1, hψ.2.1, ← e.tsum_eq]
    apply tsum_congr
    intro h
    simp only [hI, hT, hE]
  · rw [hφ.2.2, hψ.2.2, ← e.tsum_eq]
    apply tsum_congr
    intro h
    simp only [hI, hT, hE]

end
end TiltedIsing.Impl.Sos
end

/-!
## Transport construction

The statements below are verbatim in the module's namespace and section
variables. They are construction and transport helpers; no aggregate
`lem:sos-small-locality` or canonical marked-input node is registered here.

* Reference hypotheses: `φ`, `ψ` are actual ended monotone planar
 references; `τ`, `ρ` in generic ingredients carry exactly the listed
 directional orders and sorting ends. No fixed-period assumption is made.
* Pattern hypotheses: `hP` bounds every actual assigned physical footprint;
 `hPφ`, `hPψ` place the same physical pattern in the two references.
 `hQφ`, `hQψ` place the finite lozenge pattern in both actual tilings.
* Source radius regime: `hR` is the construction regime `2 ≤ historyRadius β`.
 It is used to derive exhaustive footprint containment for every summand.
* Local-agreement clauses: ingredients named `of_localAgreement` expose
 their local input; the pattern and whole-history transports derive that
 input from common normal dots and the carried-footprint formula.
* Quantifiers: every explicit history/member/component binder is universal.
 `∃ N₀, ∀ N ≥ N₀` gives arbitrarily large admissible auxiliary sectors,
 with the threshold before the realized reference and every history.
* Actual data conclusions: the field, support, carrier, graph, slice and
 energy equalities preserve their whole physical carriers, both direction
 labels and every creating owner. The intermediate remains the inner
 stage reference. Exact inverse laws preserve both unordered families.
* Enlargement conclusions: closure containment in a common finite pattern
 is used only in the conditional tube ingredient. For included histories,
 exact enlarged union supplies that containment, so `rebase_summandIncluded`
 has no separate closure-preservation premise. High-excess mass and thin/fat
 labels agree separately.
* Coefficient conclusions: the full/thin/fat sums are the literal sums over
 intrinsic histories. `hlift` is equality of the physical oriented lifts;
 the `of_commonLift` theorem does not itself establish diagonal lift-shift
 covariance. Endpoint-preserving realizations derive `hlift` by face
 projection injectivity. These compare planar sums at periodic references,
 not the actual periodic coefficient tests.
* Translation ingredients: `v` acts on actual cube fields, transverse supports,
 retained orders, sorting constraints and physical bond energy. No window
 or realization is introduced as a counting label.

### `planarHistory_parts_restrict_to_pattern`

```lean
theorem planarHistory_parts_restrict_to_pattern (φ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (P: Set OrientedReferenceFace)
 (hP: {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} ⊆ P):
 sosPlanarEnlargedCoefficientAt φ β Q =
 (∑' h: SosFinitePlanarPatternHistory φ P,
 if h.1.summandIncluded β Q then ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedThinCoefficientAt φ β Q =
 (∑' h: SosFinitePlanarPatternHistory φ P,
 if h.1.summandIncluded β Q ∧ h.1.summandThin β Q then
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0) ∧
 sosPlanarEnlargedFatCoefficientAt φ β Q =
 (∑' h: SosFinitePlanarPatternHistory φ P,
 if h.1.summandIncluded β Q ∧ ¬ h.1.summandThin β Q then
 ENNReal.ofReal (Real.exp (-β * h.1.excess)) else 0)
```

### `sosPlanarEnlargedParts_eq_of_commonLift`

```lean
theorem sosPlanarEnlargedParts_eq_of_commonLift (φ ψ : PlanarFootprintReference)
 (β : ℝ) (hR: 2 ≤ historyRadius β) (Q: Finset (HexVertex × HexVertex))
 (hQφ : (Q: Set _) ⊆ φ.tiling) (hQψ : (Q: Set _) ⊆ ψ.tiling)
 (hlift: {q ∈ orientedReferenceFaces φ.spin | SosFinitePlanarHistory.faceTile q ∈ Q} =
 {q ∈ orientedReferenceFaces ψ.spin | SosFinitePlanarHistory.faceTile q ∈ Q}):
 sosPlanarEnlargedCoefficientAt φ β Q = sosPlanarEnlargedCoefficientAt ψ β Q ∧
 sosPlanarEnlargedThinCoefficientAt φ β Q = sosPlanarEnlargedThinCoefficientAt ψ β Q ∧
 sosPlanarEnlargedFatCoefficientAt φ β Q = sosPlanarEnlargedFatCoefficientAt ψ β Q
```

-/
