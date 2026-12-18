-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.PolymerEnergy
public import TiltedIsing.Impl.Tetris.PolymerTorusDeletion

@[expose] public section

namespace TiltedIsing.Impl.Tetris

/-- The plane clauses (i)–(ii) of independent defect components, with finite-region energy
(the proof of Lemma 2.11 [`lem:polymer-factorization`]). This declaration does not claim
the torus clauses of `lem:polymer-factorization`. Additional coordinate monotonicities
are retained by `polymerFactorization_plane_antitone_insertion` and
`polymerFactorization_plane_antitone_deletion`.

* `h` is the reference SOS height. A graph is defined for every integer square height.
* `D : Fin k → Finset Square` is the finite family of finite supports.
* `hconnected` is the source's star-connectivity of every support.
* `hsep` is disjointness and non-star-adjacency of distinct supports.
* The first universal quantifier ranges over the isolated admissible modifications `I`.
* Its first conclusion is admissibility over `h`, with exact union support.
* Its second conclusion is additive excess, on every finite region `S`.
* The second universal quantifier ranges over every admissible preimage on the union.
* `∃! I` is the unique isolated family in clause (ii). Its members are the completed
  restrictions, by `isolatePatch_combinePatches` and `combinePatches_isolatePatch`.
-/
theorem polymerFactorization_plane {k : ℕ} (h : Square → ℤ)
    (D : Fin k → Finset Square)
    (hconnected : ∀ i, SqStarConnected (D i : Set Square))
    (hsep : PairwiseSeparatedSupports D) :
    (∀ (I : Fin k → Cube → Bool) (hpatch : ∀ i, IsPlaneModification (I i) h (D i)),
      (IsAdmissiblePreimage (combinePatches h D I) h ∧
        PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i : Set Square)) ∧
      ∀ (S : Set Square) (hS : S.Finite),
        (interfaceEnergyOn (combinePatches h D I) S hS
          (polymerFactorization_plane_insertion h D I hconnected hsep hpatch).1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
        ∑ i, ((interfaceEnergyOn (I i) S hS (hpatch i).1.1.1 : ℤ) -
          interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h))) ∧
    (∀ (σ : Cube → Bool), IsAdmissiblePreimage σ h →
      PlaneDiffSupport σ h = ⋃ i, (D i : Set Square) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsPlaneModification (I i) h (D i)) ∧ combinePatches h D I = σ) := by
  refine ⟨?_, ?_⟩
  · intro I hpatch
    exact ⟨polymerFactorization_plane_insertion h D I hconnected hsep hpatch,
      polymerFactorization_plane_energy h D I hconnected hsep hpatch⟩
  · intro σ hσ hs
    exact polymerFactorization_plane_unique_decomposition h D σ hsep hσ hs

/-- The admissibility and unique-decomposition clauses on the torus, including wrapping
supports and a support equal to the whole torus (the proof of Lemma 2.11 [`lem:polymer-factorization`]).
This helper does not include the per-cell energy identity or the additional coordinate
monotonicity clauses, and therefore is not the complete `lem:polymer-factorization` node.

* `n Θ₁ Θ₂ M` fix the finite tilted-torus carrier and its slab ends.
* `h` and `hbase` are the reference height and its membership in that carrier.
* `D` is the family of supports on the periodic cover; `hperiod` makes them torus supports.
* `hconnected` is their connectivity in the quotient, not in the cover.
* `hsep` is pairwise disjointness and non-star-adjacency of the lifted supports.
* The first quantified `I` is the arbitrary family of isolated admissible modifications.
* Its conclusion is admissibility and exact union support of the combined preimage.
* The second quantified `σ` is any admissible preimage with that union support.
* `∃! I` gives its unique admissible isolated decomposition.
-/
theorem polymerFactorization_torus_admissibility {k : ℕ} (n Θ₁ Θ₂ : ℕ+) (M : ℕ)
    (h : Square → ℤ) (hbase : sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
    (D : Fin k → Set Square)
    (hperiod : ∀ i, TorusPeriodicSupport n (D i))
    (hconnected : ∀ i, TorusConnectedSupport n (D i))
    (hsep : TorusPairwiseSeparatedSupports D) :
    (∀ I : Fin k → Cube → Bool,
      (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
      IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i)) ∧
    (∀ σ : Cube → Bool, IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
          combineTorusPatches h D I = σ) := by
  exact ⟨fun I hI => polymerFactorization_torus_insertion n Θ₁ Θ₂ M h hbase
    D I hperiod hconnected hsep hI,
    fun σ hσ => polymerFactorization_torus_unique_decomposition n Θ₁ Θ₂ M h
      D σ hbase hperiod hsep hσ⟩

end TiltedIsing.Impl.Tetris

end

/-
 Statements (partial source clauses)

theorem polymerFactorization_plane {k: ℕ} (h: Square → ℤ)
 (D: Fin k → Finset Square)
 (hconnected: ∀ i, SqStarConnected (D i: Set Square))
 (hsep: PairwiseSeparatedSupports D):
 (∀ (I: Fin k → Cube → Bool) (hpatch: ∀ i, IsPlaneModification (I i) h (D i)),
 (IsAdmissiblePreimage (combinePatches h D I) h ∧
 PlaneDiffSupport (combinePatches h D I) h = ⋃ i, (D i: Set Square)) ∧
 ∀ (S: Set Square) (hS: S.Finite),
 (interfaceEnergyOn (combinePatches h D I) S hS
 (polymerFactorization_plane_insertion h D I hconnected hsep hpatch).1.1.1 : ℤ) -
 interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h) =
 ∑ i, ((interfaceEnergyOn (I i) S hS (hpatch i).1.1.1 : ℤ) -
 interfaceEnergyOn (sosSpin h) S hS (sosSpin_hasVerticalEnds h))) ∧
 (∀ (σ : Cube → Bool), IsAdmissiblePreimage σ h →
 PlaneDiffSupport σ h = ⋃ i, (D i: Set Square) →
 ∃! I: Fin k → Cube → Bool,
 (∀ i, IsPlaneModification (I i) h (D i)) ∧ combinePatches h D I = σ)

Reference height: `h: Square → ℤ`.
Plane topology: `IsPlaneModification`, `IsAdmissiblePreimage`, and finite-region energy.
Finite family of finite supports: `k`, `D: Fin k → Finset Square`.
Star-connected supports: `hconnected`.
Pairwise non-star-adjacent supports: `hsep`.
Each isolated admissible modification: first `∀ I` and `hpatch`.
Combined admissibility and exact union support: first pair of conclusions.
Additive excess: second conclusion, for every finite region `S`.
Every preimage on the union: second `∀ σ` with its two premises.
Unique isolated family: `∃! I`, whose completed-restriction formula is proved separately.
Scope: plane clauses only; this is not the full graph node.

theorem polymerFactorization_torus_admissibility {k: ℕ} (n Θ₁ Θ₂ : ℕ+) (M: ℕ)
 (h: Square → ℤ) (hbase: sosSpin h ∈ TiltedIsing.tiltedConfigs n Θ₁ Θ₂ M)
 (D: Fin k → Set Square)
 (hperiod: ∀ i, TorusPeriodicSupport n (D i))
 (hconnected: ∀ i, TorusConnectedSupport n (D i))
 (hsep: TorusPairwiseSeparatedSupports D):
 (∀ I: Fin k → Cube → Bool,
 (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) →
 IsTorusModification n Θ₁ Θ₂ M (combineTorusPatches h D I) h (⋃ i, D i)) ∧
 (∀ σ : Cube → Bool, IsTorusModification n Θ₁ Θ₂ M σ h (⋃ i, D i) →
 ∃! I: Fin k → Cube → Bool,
 (∀ i, IsTorusModification n Θ₁ Θ₂ M (I i) h (D i)) ∧
 combineTorusPatches h D I = σ)

Torus and slab carrier: `n Θ₁ Θ₂ M`.
Reference height on that carrier: `h`, `hbase`.
Supports on the periodic cover: `D`; quotient identification: `hperiod`.
Star-connectivity in the quotient: `hconnected`.
Pairwise non-star-adjacency on the cover: `hsep`.
Each isolated admissible modification: first `∀ I` and its premise.
Combined admissibility and exact union support: first conclusion.
Every admissible preimage on the union: second `∀ σ` and its premise.
Unique isolated family: `∃! I`, with the explicit completion formula proved separately.
Scope: torus admissibility and decomposition only; energy and monotonicities remain.

Remaining graph-node obstructions:
* lem:polymer-factorization: per-period-cell energy additivity against frozen isingEnergy,
 and torus insertion/deletion closure for the extra coordinate monotonicities. The plane
 statements, including finite-region energy and extra monotonicities, are available above.
* prop:sos-mixed-envelopes#thin-bound: the concrete one-component history carrier with
 exact carried footprint and eq. (3.21) [`eq:sos-single-coefficient-budget`] are not proved. The generic
 half-temperature inequality in a module not included in this release cannot substitute for either.
* prop:sos-mixed-envelopes#low-excess-minimum: identify a nonempty one-step defect in
 each concrete component history and sum the one-step excesses on that carrier, then apply
 the same missing coefficient budget for the inherited low coefficient bound.
* Prop:sos-thin-coefficients: combine those two missing results with the existing
 plane and torus rooted-pattern counts and the exact split on the concrete history carrier.

-/
