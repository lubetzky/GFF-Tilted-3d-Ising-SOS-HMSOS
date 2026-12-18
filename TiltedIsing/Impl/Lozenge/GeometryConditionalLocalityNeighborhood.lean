-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Lozenge.GeometryPeriodicMixedBudget

/-! # Neighborhood gradients of a two-copy defect chain

The footprint in the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`] is the actual radius-two dot-and-wall
patch. Its monotonicity and the 25-fold compatible-family incidence bound
control both colors, also on wrapping supports.
-/

@[expose] public section
namespace TiltedIsing.Impl.Lozenge
open Set TiltedIsing.Impl.Tetris TiltedIsing.Impl.Interface
noncomputable section
open scoped Classical
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) := Classical.decEq _

/-- Enlarging the transverse support enlarges its actual footprint
(Definition 3.1 [`def:footprint`]; the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem periodicFootprintPattern_mono {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    {D U : Finset (TransverseTorus n Θ₁ Θ₂)} (h : D ⊆ U) :
    periodicFootprintPattern φ D ⊆ periodicFootprintPattern φ U := by
  have hn : periodicFootprintNeighborhood n Θ₁ Θ₂ D ⊆
      periodicFootprintNeighborhood n Θ₁ Θ₂ U := by
    intro v hv
    obtain ⟨x,hx,hv⟩ := Finset.mem_biUnion.mp hv
    exact Finset.mem_biUnion.mpr ⟨x,h hx,hv⟩
  intro e he
  rw [← Finset.mem_coe,periodicFootprintPattern_coe] at he ⊢
  obtain ⟨q,hq,rfl⟩ := he
  refine ⟨q,?_,rfl⟩
  obtain ⟨hb,ht⟩ := hq
  refine ⟨hn hb,?_⟩
  rcases q with ⟨⟨c,j⟩,hc⟩
  fin_cases j
  · trivial
  · exact hn ht
  · exact hn ht

/-- One compatible copy has total neighborhood gradient at most 25 times
the containing footprint size. No thinness or connectivity of U is needed. -/
theorem periodicCompatible_neighborhoodGradient_le {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂)
    (U : Finset (TransverseTorus n Θ₁ Θ₂))
    (F : Finset (Finset (TransverseTorus n Θ₁ Θ₂)))
    (hc : ∀ D ∈ F, PeriodicSupportConnected D)
    (hcompat : @QuotientActualSupportsCompatible (periodicFootprintQuotient n Θ₁ Θ₂) F)
    (hsub : ∀ D ∈ F, D ⊆ U) :
    (∑ D ∈ F, quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight D) ≤ 25 * (periodicFootprintPattern φ U).card := by
  let Q := periodicFootprintQuotient n Θ₁ Θ₂
  let W := periodicPatternBudgetPatch φ (periodicFootprintPattern φ U)
  have hallowed : ∀ D ∈ F, D ∈ interfaceFirstBudgetSupports Q φ.quotientHeight W := by
    intro D hD
    exact interfaceFirstBudgetSupports_of_footprint Q φ.quotientHeight W D
      (hc D hD).1 (hc D hD).quotientGraph
      (periodicFootprint_subset_budgetPatch φ _ D (periodicFootprintPattern_mono φ (hsub D hD)))
  calc
    _ ≤ ∑ D ∈ F, interfaceFirstBudgetFootprintCount Q φ.quotientHeight W D :=
      Finset.sum_le_sum fun D hD => quotientReferenceArrowCount_le_physicalFootprint
        Q φ.quotientHeight W D (hallowed D hD)
    _ ≤ 25 * W.card := compatible_interfaceFirstBudgetFootprintCount_sum_le Q
      φ.quotientHeight W F hcompat
    _ ≤ _ := Nat.mul_le_mul_left 25 (periodicPatternBudgetPatch_card_le φ _)

/-- `prop:hmsos-conditional-locality#neighborhood-bound`, the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`].
The absolute constant 50 serves every two-copy color assignment. This stronger
form also covers the large-footprint case; applying its thin clause gives Cs < CBm. -/
theorem hmsosConditionalLocality_neighborhoodBound :
    ∃ C : ℕ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (U : Finset (TransverseTorus n Θ₁ Θ₂))
      (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
      (∀ a D, D ∈ F a → PeriodicSupportConnected D) →
      (∀ a, @QuotientActualSupportsCompatible (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) →
      (∀ a D, D ∈ F a → D ⊆ U) →
      (∑ a, ∑ D ∈ F a, quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight D) ≤ C * (periodicFootprintPattern φ U).card ∧
      ∀ B : ℝ, ((periodicFootprintPattern φ U).card : ℝ) < B * U.card →
        (∑ a, ∑ D ∈ F a, (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight D : ℝ)) < C * B * U.card := by
  refine ⟨50,by norm_num,?_⟩
  intro n Θ₁ Θ₂ φ U F hc hcompat hsub
  have hcopy (a : Fin 2) := periodicCompatible_neighborhoodGradient_le φ U (F a)
    (hc a) (hcompat a) (hsub a)
  have hsum : (∑ a, ∑ D ∈ F a, quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight D) ≤ 50 * (periodicFootprintPattern φ U).card := by
    calc
      _ ≤ ∑ _a : Fin 2, 25 * (periodicFootprintPattern φ U).card :=
        Finset.sum_le_sum fun a _ => hcopy a
      _ = _ := by simp; omega
  refine ⟨hsum,?_⟩
  intro B hB
  have hreal : (∑ a, ∑ D ∈ F a, (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
      φ.quotientHeight D : ℝ)) ≤ 50 * (periodicFootprintPattern φ U).card := by
    have hh := (Nat.cast_le (α := ℝ)).mpr hsum
    simp_rw [Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] at hh
    convert hh using 1
    congr 1
    funext a
    exact (Nat.cast_sum (F a) (fun D => quotientReferenceArrowCount
      (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight D)).symm
  have hmul := mul_lt_mul_of_pos_left hB (by norm_num : (0 : ℝ) < 50)
  norm_num only [Nat.cast_ofNat] at *
  nlinarith

end
end TiltedIsing.Impl.Lozenge

/-!
## `prop:hmsos-conditional-locality#neighborhood-bound`

```lean
theorem hmsosConditionalLocality_neighborhoodBound :
    ∃ C : ℕ, 0 < C ∧ ∀ (n Θ₁ Θ₂ : ℕ+)
      (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (U : Finset (TransverseTorus n Θ₁ Θ₂))
      (F : Fin 2 → Finset (Finset (TransverseTorus n Θ₁ Θ₂))),
      (∀ a D, D ∈ F a → PeriodicSupportConnected D) →
      (∀ a, @QuotientActualSupportsCompatible (periodicFootprintQuotient n Θ₁ Θ₂) (F a)) →
      (∀ a D, D ∈ F a → D ⊆ U) →
      (∑ a, ∑ D ∈ F a, quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
        φ.quotientHeight D) ≤ C * (periodicFootprintPattern φ U).card ∧
      ∀ B : ℝ, ((periodicFootprintPattern φ U).card : ℝ) < B * U.card →
        (∑ a, ∑ D ∈ F a, (quotientReferenceArrowCount (periodicFootprintQuotient n Θ₁ Θ₂)
          φ.quotientHeight D : ℝ)) < C * B * U.card
```

* Absolute constant: `∃ C : ℕ, 0 < C`, before all torus/reference/chain data.
* Every two-copy assignment: `F : Fin 2 → ...`; `hc` states that its members are defects,
  `hcompat` is compatibility within each copy, and `hsub` says every support lies in U.
* The source union support: `U`. The estimate holds for every containing support, so in
  particular for the connected union of the chain, without an extra proof ingredient.
* The source s is `(periodicFootprintPattern φ U).card`, the complete physical footprint
  with all walls, projected to the honeycomb carrier.
* The source Arr_h(D†) is `quotientReferenceArrowCount ... φ.quotientHeight D`,
  retaining all direction-labelled edge orbits and their arrow-level multiplicities.
* Conclusion Cs: first conjunct, with C = 50 from two compatible copies and overlap 25.
* Thin case s < Bm: second conjunct. Neither connectedness of U nor thinness is needed
  for the first bound; omitting these restrictions strengthens its quantifier range.
* Noncontractible supports: all quotient finsets are included, without an embedding premise.
-/
