-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PositiveExpansionBudgets

@[expose] public section

namespace TiltedIsing.Impl.Sos

open TiltedIsing.Impl.Tetris
open scoped Classical

/-- Adjacency of quotient reference lozenges, witnessed by common-edge adjacency of their
physical lifted plaquettes (Proposition 3.19 [`prop:sos-positive-expansion`]). The symmetric form avoids choosing lifts. -/
noncomputable def sosExpansionPlaquetteGraph {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicTorusSurface n Θ₁ Θ₂) (hφ : IsMonotoneSurface φ.1) :
    SimpleGraph (SosExpansionPlaquette φ hφ) :=
  let e := sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
    (sosOuterSurfaceReference φ hφ)
  let R := fun a b => ∃ p q : Interface.OrientedReferenceFace,
    p ∈ Interface.orientedReferenceFaces φ.1 ∧
    q ∈ Interface.orientedReferenceFaces φ.1 ∧
    (e a).1 = Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) p ∧
    (e b).1 = Interface.quotientOrientedFace
      (tiltedTorusQuotientCarrier n Θ₁ Θ₂) q ∧ TiltedIsing.PlaquetteAdj p.1 q.1
  { Adj := fun a b => a ≠ b ∧ (R a b ∨ R b a)
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }

/-- Finite collections of nonempty reference patterns with disjoint triangle supports inside
`W` (Proposition 3.19 [`prop:sos-positive-expansion`]). On a fixed reference tiling distinct lozenges have disjoint triangles,
so disjoint plaquette subsets express precisely the triangle-disjointness condition. -/
abbrev SosExpansionCollection {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (W : Set (SosExpansionPlaquette φ hφ)) :=
  {F : Finset (Set (SosExpansionPlaquette φ hφ)) //
    (∀ P ∈ F, ((sosExpansionPlaquetteGraph φ hφ).induce P).Connected ∧ P ⊆ W) ∧
      (F : Set (Set (SosExpansionPlaquette φ hφ))).Pairwise Disjoint}

/-- The nonnegative component gas sum of Proposition 3.19 [`prop:sos-positive-expansion`], including the empty collection. -/
noncomputable def sosExpansionCollectionSum {n Θ₁ Θ₂ : ℕ+}
    {φ : PeriodicTorusSurface n Θ₁ Θ₂} {hφ : IsMonotoneSurface φ.1}
    (t : ℝ) (W : Set (SosExpansionPlaquette φ hφ)) : ENNReal :=
  ∑' F : SosExpansionCollection W, ∏ P ∈ F.1, sosExpansionCoefficient t P

/-- Exact restricted grouping needed from `st:sos-positive-grouping` (Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]).
This is a statement definition, not an assumed source result. Coefficients in the collection
sum are defined on actual single-component histories. -/
def SosPositiveRestrictedGrouping : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (t : ℝ) (W : Set (SosExpansionPlaquette φ hφ)),
    (∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
      if sosRestrictedHistoryAllowed φ hφ W h then
        ENNReal.ofReal (Real.exp (-t * h.excess)) else 0) =
      sosExpansionCollectionSum t W

/-- Assembly of the expansion identity and both budgets from the exact restricted grouping
statement (Proposition 3.19 [`prop:sos-positive-expansion`]; Step 3 of the proof of Proposition 3.19 [`st:sos-positive-grouping`]). This is a helper: grouping and coefficient locality
have not been discharged here and it is not the node `prop:sos-positive-expansion`. -/
theorem sosPositiveExpansion_of_grouping (hgroup : SosPositiveRestrictedGrouping) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) =
          sosExpansionCollectionSum t (Set.univ : Set (SosExpansionPlaquette φ hφ))) ∧
        (∀ W : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCollectionSum t W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ)))) ∧
        (∀ P : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCoefficient t P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1)) := by
  obtain ⟨C₁, t₁, ε, hC₁, hb⟩ := sosPositiveBudget_node
  obtain ⟨C₂, t₂, hC₂, hc⟩ := sosExpansion_singleCoefficientBudget
  refine ⟨max C₁ C₂, max t₁ t₂, lt_of_lt_of_le hC₁ (le_max_left _ _), ?_⟩
  intro t ht n Θ₁ Θ₂ φ hφ
  have ht₁ := le_trans (le_max_left _ _) ht
  have ht₂ := le_trans (le_max_right _ _) ht
  refine ⟨?_, ?_, ?_⟩
  · have hg := hgroup n Θ₁ Θ₂ φ hφ t Set.univ
    convert hg using 1
    apply tsum_congr
    intro h
    rw [if_pos ((sosExpansionHistoryFootprint_subset_iff h Set.univ).mp (Set.subset_univ _))]
  · intro W
    rw [← hgroup n Θ₁ Θ₂ φ hφ t W]
    apply ((hb t ht₁).2.2.2 n Θ₁ Θ₂ φ hφ W).trans
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact ((hb t ht₁).2.2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_nonneg _))
  · intro P
    apply (hc t ht₂ n Θ₁ Θ₂ φ hφ P).trans
    apply ENNReal.ofReal_le_ofReal
    apply sub_le_sub_right
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- Locality on aligned common-lift patterns, retaining all inherited period identifications
(Step 2 of the proof of Proposition 3.19 [`st:sos-positive-locality`]). Both reference plaquette carriers are pulled back from the same physical
oriented-face pattern by the proved face-orbit bijections. -/
def SosPositiveCoefficientLocality : Prop :=
  ∀ (n Θ₁ Θ₂ : ℕ+) (φ ψ : PeriodicTorusSurface n Θ₁ Θ₂)
    (hφ : IsMonotoneSurface φ.1) (hψ : IsMonotoneSurface ψ.1) (t : ℝ)
    (P : Set Interface.OrientedReferenceFace)
    (hPφ : P ⊆ Interface.orientedReferenceFaces φ.1)
    (hPψ : P ⊆ Interface.orientedReferenceFaces ψ.1),
    let Pφ := (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose φ.2)
      (sosOuterSurfaceReference φ hφ)).symm '' sosOuterPhysicalFootprintOrbits P hPφ
    let Pψ := (sosOuterPlaquetteRawFaceEquiv n Θ₁ Θ₂ (Classical.choose ψ.2)
      (sosOuterSurfaceReference ψ hψ)).symm '' sosOuterPhysicalFootprintOrbits P hPψ
    ((sosExpansionPlaquetteGraph φ hφ).induce Pφ).Connected →
    ((sosExpansionPlaquetteGraph ψ hψ).induce Pψ).Connected →
    sosExpansionCoefficient t Pφ = sosExpansionCoefficient t Pψ

/-- Conditional positive-expansion assembly awaiting the locality and grouping nodes
(Proposition 3.19 [`prop:sos-positive-expansion`]). The hypotheses spell out their aligned-pattern locality and exact restricted
sum identities. This helper is deliberately not a declaration of the unconditional node. -/
theorem sosPositiveExpansion_of_localityGrouping
    (hlocality : SosPositiveCoefficientLocality)
    (hgroup : SosPositiveRestrictedGrouping) :
    SosPositiveCoefficientLocality ∧
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) =
          sosExpansionCollectionSum t (Set.univ : Set (SosExpansionPlaquette φ hφ))) ∧
        (∀ W : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCollectionSum t W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ)))) ∧
        (∀ P : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCoefficient t P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1)) := by
  exact ⟨hlocality, sosPositiveExpansion_of_grouping hgroup⟩

end TiltedIsing.Impl.Sos

end

/-!
## Statements

### Conditional assembly helper for Proposition 3.19 [`prop:sos-positive-expansion`]

```lean
theorem sosPositiveExpansion_of_grouping (hgroup : SosPositiveRestrictedGrouping) :
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) =
          sosExpansionCollectionSum t (Set.univ : Set (SosExpansionPlaquette φ hφ))) ∧
        (∀ W : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCollectionSum t W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ)))) ∧
        (∀ P : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCoefficient t P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1))
```

* The hypothesis hgroup is the exact restricted grouping identity, defined in SosPositiveRestrictedGrouping.
* Absolute constants and the sufficiently-large-temperature threshold precede all data.
* The first conclusion is the full expansion, obtained at the full reference window.
* The second conclusion is the collection budget for every window W.
* The final conclusion is the single-coefficient budget for every P with the same absolute rate.
* This helper is not a source node.

-/

/-!
## Conditional `prop:sos-positive-expansion` assembly (Proposition 3.19 [`prop:sos-positive-expansion`])

```lean
theorem sosPositiveExpansion_of_localityGrouping
    (hlocality : SosPositiveCoefficientLocality)
    (hgroup : SosPositiveRestrictedGrouping) :
    SosPositiveCoefficientLocality ∧
    ∃ C t₀ : ℝ, 0 < C ∧ ∀ t : ℝ, t₀ ≤ t →
      ∀ (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicTorusSurface n Θ₁ Θ₂)
        (hφ : IsMonotoneSurface φ.1),
        ((∑' h : twoStepHistory n Θ₁ Θ₂ φ hφ,
            ENNReal.ofReal (Real.exp (-t * h.excess))) =
          sosExpansionCollectionSum t (Set.univ : Set (SosExpansionPlaquette φ hφ))) ∧
        (∀ W : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCollectionSum t W ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (W.ncard : ℝ)))) ∧
        (∀ P : Set (SosExpansionPlaquette φ hφ),
          sosExpansionCoefficient t P ≤
            ENNReal.ofReal (Real.exp (C * Real.exp (-t / 64) * (P.ncard : ℝ)) - 1))
```

* `hlocality` is the aligned common-pattern locality statement, including both period-orbit carriers.
* `hgroup` is the exact restricted history/collection identity for every window and temperature.
* Locality is retained in the first conjunct.
* `∃ C t₀` precedes every temperature, period, reference and window datum.
* The full-window identity is eq. (3.19) [`eq:sos-positive-expansion`] on the actual history sum.
* The universal window inequality is eq. (3.20) [`eq:sos-positive-collection-budget`].
* The last inequality is eq. (3.21) [`eq:sos-single-coefficient-budget`] with the same absolute rate.
* This conditional helper is not an unconditional source node. Finiteness follows from the finite exponential bounds; nonnegativity is intrinsic to ENNReal.
-/
