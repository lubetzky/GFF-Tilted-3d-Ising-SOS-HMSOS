-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PlanarHistoryPeriodicLocalization

/-! # Exhaustive window implementation of the actual periodic coefficient

§3.2.5 [`sec:sos-mixed-coefficients`]; the proof of Lemma 4.13 [`lem:sos-small-locality`]. The actual source sum over
all periodic histories restricts to one proved common physical box. Every
summand remains the actual source connected-union test and physical
Boltzmann weight, separately for the source thin and fat labels.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Interface
open scoped Classical
noncomputable section
local instance planarHistoryPeriodicCoefficientWindowTileEq (n Θ₁ Θ₂ : ℕ+) :
    DecidableEq (PeriodicTile n Θ₁ Θ₂) := Classical.decEq _

variable {n Θ₁ Θ₂ : ℕ+} {β : ℝ}
    (B : SosEnlargedCoefficientScales n Θ₁ Θ₂ β)
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1)
    (Q : Finset (HexVertex × HexVertex)) (hQ : (Q : Set _) ⊆ surfacePlaquetteImage φ.1)
    (L U : Fin 3 → ℤ)
    (hbox : ∀ q ∈ planarHistory_periodicPatternFaces φ hφ Q, ∀ j : Fin 3,
      L j ≤ cubeCoord q.1.1 j ∧ cubeCoord q.1.1 j ≤ U j)
    (hV : ∀ i : Fin 2, Set.InjOn
      (QuotientAddGroup.mk : Square → AxisSquareTorus n Θ₁ Θ₂ (i.castAdd 1))
      (nbhd2 (axisPlanePoint (i.castAdd 1) ''
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube))))

include hQ hbox hV in
/-- Any restriction of source-contributing histories is exhaustively
implemented by the same actual embedded-history window. -/
theorem planarHistory_periodicMassTest_eq_window
    (test : twoStepHistory n Θ₁ Θ₂ φ hφ → Prop) [DecidablePred test] :
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ test h then
        sosEnlargedCoefficientWeight β h else 0) =
    ∑' h : SosEmbeddedHistory φ hφ
      (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube),
      if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ test h.1 then
        sosEnlargedCoefficientWeight β h.1 else 0 := by
  symm
  unfold SosEmbeddedHistory
  apply tsum_subtype_eq_of_support_subset
    (s := {h : twoStepHistory n Θ₁ Θ₂ φ hφ | ∀ c : Cube,
      (QuotientAddGroup.mk c : Cube ⧸ physicalLattice n Θ₁ Θ₂) ∉
        (QuotientAddGroup.mk : Cube → Cube ⧸ physicalLattice n Θ₁ Θ₂) ''
          (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube) →
      h.intermediate c = φ.1 c ∧ h.finalSurface c = φ.1 c})
    (f := fun h => if sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ test h then
      sosEnlargedCoefficientWeight β h else 0)
  intro h hn
  by_cases hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂))
  · exact planarHistory_periodicHistory_localization B φ hφ Q hQ L U hbox hV h hi
  · exact False.elim (hn (if_neg (fun hh => hi hh.1)))

include hQ hbox hV in
/-- All three actual periodic source coefficients are implemented by the
proved common embedded history carrier, with their actual source tests. -/
theorem planarHistory_periodicParts_eq_window :
    sosEnlargedCoefficients (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      (∑' h : SosEmbeddedHistory φ hφ
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube),
        if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
          sosEnlargedCoefficientWeight β h.1 else 0) ∧
    sosEnlargedThinCoefficient (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      (∑' h : SosEmbeddedHistory φ hφ
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube),
        if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧
          sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
          sosEnlargedCoefficientWeight β h.1 else 0) ∧
    sosEnlargedFatCoefficient (φ := φ) (hφ := hφ) B (Q.image (projectPeriodicTile n Θ₁ Θ₂)) =
      (∑' h : SosEmbeddedHistory φ hφ
        (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube),
        if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧
          ¬ sosEnlargedSummandIsThin β h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
          sosEnlargedCoefficientWeight β h.1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · have he := planarHistory_periodicMassTest_eq_window B φ hφ Q hQ L U hbox hV (fun _ => True)
    have he' : (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
        if sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
          sosEnlargedCoefficientWeight β h else 0) =
        (∑' h : SosEmbeddedHistory φ hφ
          (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1) : Set Cube),
          if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) then
            sosEnlargedCoefficientWeight β h.1 else 0) := by
      simpa only [and_true] using he
    refine Eq.trans ?_ he'
    unfold sosEnlargedCoefficients
    apply tsum_congr
    intro h
    by_cases hi : sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂))
    · have hi' : SosEnlargedGraphConnected (sosEnlargedOverlapGraph B h) ∧
          sosEnlargedHistoryUnion B h = (Q.image (projectPeriodicTile n Θ₁ Θ₂) : Set _) := hi
      simp only [if_pos hi', if_pos hi, sosEnlargedCoefficientWeight]
    · have hi' : ¬ (SosEnlargedGraphConnected (sosEnlargedOverlapGraph B h) ∧
          sosEnlargedHistoryUnion B h = (Q.image (projectPeriodicTile n Θ₁ Θ₂) : Set _)) := hi
      simp only [if_neg hi', if_neg hi]
  · exact planarHistory_periodicMassTest_eq_window B φ hφ Q hQ L U hbox hV
      (fun h => sosEnlargedSummandIsThin β h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))
  · exact planarHistory_periodicMassTest_eq_window B φ hφ Q hQ L U hbox hV
      (fun h => ¬ sosEnlargedSummandIsThin β h (Q.image (projectPeriodicTile n Θ₁ Θ₂)))

end
end TiltedIsing.Impl.Sos
end

/-!
## PlanarHistoryPeriodicCoefficientWindow

All headers below are verbatim in the module namespace and section context.
These are proof ingredients; geometric assumptions on
helpers are discharged by the source nodes, rather than added to them.

### `planarHistory_periodicMassTest_eq_window`

```lean
theorem planarHistory_periodicMassTest_eq_window
 (test: twoStepHistory n Θ₁ Θ₂ φ hφ → Prop) [DecidablePred test]:
 (∑' h: twoStepHistory n Θ₁ Θ₂ φ hφ,
 if sosEnlargedSummandIncluded B h (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ test h then
 sosEnlargedCoefficientWeight β h else 0) =
 ∑' h: SosEmbeddedHistory φ hφ
 (planarHistory_cubeBox (fun j => L j - 1) (fun j => U j + 1): Set Cube),
 if sosEnlargedSummandIncluded B h.1 (Q.image (projectPeriodicTile n Θ₁ Θ₂)) ∧ test h.1 then
 sosEnlargedCoefficientWeight β h.1 else 0
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.

### `planarHistory_periodicParts_eq_window`

```lean
theorem planarHistory_periodicParts_eq_window:
 sosEnlargedCoefficients (φ
```

* Hypotheses and carrier: the typed binders above retain the actual finite
 histories, references, windows and geometric data used by this helper.
* Quantifiers and constant scope: explicit `∀`/`∃` binders and the surrounding
 module section variables have exactly the displayed order and scope.
* Conclusion: the displayed final proposition or defined object is the
 helper interface; the module docstring identifies its source role.
-/
