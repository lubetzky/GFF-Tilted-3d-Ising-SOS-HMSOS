-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitQuenchedGoodTail
public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessAverage
public import TiltedIsing.Impl.Lozenge.GeometryMixedFatSize

/-! # Quenched displacement reduced to the actual reference witness

This is the periodic complete-fiber
probability bridge. The witness event is geometric, and does not require
positive activity of its generating support.
-/

@[expose] public section
namespace TiltedIsing.Impl.Transfer
open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Lozenge
open TiltedIsing.Impl.Sos TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (TransverseTorus n Θ₁ Θ₂) :=
  Classical.decEq _
local instance (n Θ₁ Θ₂ : ℕ+) : DecidableEq (PeriodicTile n Θ₁ Θ₂) :=
  Classical.decEq _

/-- The horizontal reference face above the original physical base
square. Its two cubes have opposite reference spins. -/
def hmsosPhysicalColumnReferencePlaquette {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) : SurfacePlaquette φ.spin := by
  let v := TiltedIsing.columnHeight φ.spin z
  have hg := footprintStack_graph φ.spin φ.monotone (φ.ends 2)
  refine ⟨((z.1,z.2,v-1),2), ?_, ?_⟩
  · rw [hg]
    simp [v]
  · have he : (z.1,z.2,v-1) + TiltedIsing.unitVec 2 = (z.1,z.2,v) := by
      ext <;> simp [TiltedIsing.unitVec, Prod.add_def]
    change φ.spin ((z.1,z.2,v-1) + TiltedIsing.unitVec 2) = false
    rw [he,hg]
    simp [v]

/-- The black reference triangle at the physical column face. -/
def hmsosPhysicalColumnReferenceTriangle {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) :
    QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) :=
  (projectPeriodicTile n Θ₁ Θ₂
    (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ z))).1

/-- Either of the two column-adjacent transverse squares forces the
whole horizontal reference face into the support footprint. -/
theorem hmsosDisplacementCandidate_referenceFace_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) (r : ℕ)
    (D : hmsosDisplacementCandidateSupports φ z r) :
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ z)) ∈
        periodicFootprintPattern φ D.1 := by
  rw [← Finset.mem_coe, periodicFootprintPattern_coe]
  refine ⟨hmsosPhysicalColumnReferencePlaquette φ z, ?_, rfl⟩
  let v := TiltedIsing.columnHeight φ.spin z
  have hnear (k : ℤ) (hk : k = v-1 ∨ k = v) :
      (QuotientAddGroup.mk (z.2,k) : TransverseTorus n Θ₁ Θ₂) ∈
        periodicFootprintNeighborhood n Θ₁ Θ₂ D.1 := by
    rcases D.2.2.2 with ha | ha
    · apply mem_periodicFootprintNeighborhood_of_near D.1 (z.2,v) (z.2,k) ha
      · simp
      · rcases hk with rfl | rfl <;> simp
    · apply mem_periodicFootprintNeighborhood_of_near D.1 (z.2,v-1) (z.2,k) ha
      · simp
      · rcases hk with rfl | rfl <;> simp
  constructor
  · exact hnear (v-1) (Or.inl rfl)
  · change (QuotientAddGroup.mk (sortingNeighbor (z.2,v-1) 1) :
      TransverseTorus n Θ₁ Θ₂) ∈ periodicFootprintNeighborhood n Θ₁ Θ₂ D.1
    simpa [sortingNeighbor, Prod.add_def] using hnear v (Or.inr rfl)

/-- A bad carrying support implies the exact reconstruction-witness
event at the column face, with the prescribed `Bβ r` size threshold. -/
theorem hmsosDisplacementCandidate_bad_witness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) (r : ℕ)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : hmsosDisplacementCandidateSupports φ z r)
    (hb : periodicFootprintBad φ (historyBudget β) D.1) :
    φ ∈ hmsosReconstructionWitnessEvent β hR
      (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r) := by
  have hsub := periodicFootprintPattern_subset_enlarged φ D.1
    (historyBudget β) (historyLength β) (historyRadius β) hR
  rw [periodicEnlargedFootprint, if_pos hb] at hsub
  have hface := hsub (hmsosDisplacementCandidate_referenceFace_mem φ z r D)
  refine ⟨D.1,D.2.1.1,D.2.1,hb,?_,?_⟩
  · apply Finset.mem_biUnion.mpr
    exact ⟨_,hface,by simp [hmsosPhysicalColumnReferenceTriangle]⟩
  · have hsize : ((periodicFootprintPattern φ D.1).card : ℝ) ≤
        (periodicFootprintWitness φ D.1 (historyLength β) (historyRadius β) hR).card :=
      by exact_mod_cast Finset.card_le_card hsub
    have hrd : (r : ℝ) ≤ D.1.card := by exact_mod_cast D.2.2.1
    have hB : 0 ≤ historyBudget β := by unfold historyBudget; positivity
    exact (mul_le_mul_of_nonneg_left hrd hB).trans (hb.trans hsize)

/-- The periodic quenched displacement-witness inequality on the full
normalized physical fiber, for the exact range `1 ≤ r ≤ Θ₁`.
There is no history-representation or component-probability premise.
The summability argument only types the actual normalized fiber law. -/
theorem hmsosCompleteFiber_quenched_displacement_witness :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR
              (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
            then 1 else 0 := by
  obtain ⟨β₀,htail⟩ := hmsosCompleteFiber_goodRooted_tail
  refine ⟨β₀, ?_⟩
  intro β hβ hR n Θ₁ Θ₂ φ hs z r hr hrΘ
  let P := hmsosPeriodicCompleteFiberPMF_of_summable β φ hs
  let W : Finset (TransverseTorus n Θ₁ Θ₂) :=
    {QuotientAddGroup.mk (z.2,TiltedIsing.columnHeight φ.spin z),
      QuotientAddGroup.mk (z.2,TiltedIsing.columnHeight φ.spin z-1)}
  by_cases hb : φ ∈ hmsosReconstructionWitnessEvent β hR
      (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
  · rw [if_pos hb]
    have hu : P.toOuterMeasure Set.univ = 1 :=
      (P.toOuterMeasure_apply_eq_one_iff Set.univ).2 (Set.subset_univ _)
    exact (P.toOuterMeasure.mono (Set.subset_univ _)).trans
      (hu.le.trans (le_add_self))
  · rw [if_neg hb, add_zero]
    have hcover : {σ : HmsosPeriodicCompleteFiberState φ |
        r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ⊆
        hmsosGoodRootedComponentEvent φ β W r := by
      intro σ hσ
      obtain ⟨d,hd,hcard,hroot,-⟩ :=
        hmsosCompleteFiber_displacement_carried σ z r hr hrΘ hσ
      have hc := hmsosPeriodicMarkedDefect_support_connected d
      let D : hmsosDisplacementCandidateSupports φ z r := ⟨d.support,hc,hcard,hroot⟩
      have hgood : ¬ periodicFootprintBad φ (historyBudget β) d.support :=
        fun hbad => hb (hmsosDisplacementCandidate_bad_witness φ z r β hR D hbad)
      refine ⟨d.support,hc,hcard,?_,hgood,⟨d,rfl⟩,hd⟩
      rcases hroot with hp | hp
      · exact ⟨_,by simp [W],hp⟩
      · exact ⟨_,by simp [W],hp⟩
    have hW : W.card ≤ 25 := (Finset.card_insert_le _ _).trans (by simp)
    exact (P.toOuterMeasure.mono hcover).trans (htail β hβ n Θ₁ Θ₂ φ hs W r hW)

end
end TiltedIsing.Impl.Transfer
end

/-!
## Construction and helper statements

These declarations are the construction steps cited in the module docstring.
They do not register an additional source node. The actual complete-fiber
carrier retains every mark and wrapping atom.

### `hmsosDisplacementCandidate_referenceFace_mem`

```lean
theorem hmsosDisplacementCandidate_referenceFace_mem {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) (r : ℕ)
    (D : hmsosDisplacementCandidateSupports φ z r) :
    projectPeriodicTile n Θ₁ Θ₂
      (surfacePlaquetteEdge φ.spin (hmsosPhysicalColumnReferencePlaquette φ z)) ∈
        periodicFootprintPattern φ D.1
```

### `hmsosDisplacementCandidate_bad_witness`

```lean
theorem hmsosDisplacementCandidate_bad_witness {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (z : Square) (r : ℕ)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (D : hmsosDisplacementCandidateSupports φ z r)
    (hb : periodicFootprintBad φ (historyBudget β) D.1) :
    φ ∈ hmsosReconstructionWitnessEvent β hR
      (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
```

### `hmsosCompleteFiber_quenched_displacement_witness`

```lean
theorem hmsosCompleteFiber_quenched_displacement_witness :
    ∃ β₀ : ℝ, ∀ β : ℝ, β₀ ≤ β → ∀ (hR : 2 ≤ historyRadius β)
      (n Θ₁ Θ₂ : ℕ+) (φ : PeriodicFootprintReference n Θ₁ Θ₂)
      (hs : Summable (quotientFiberBoltzmannWeight β
        (periodicFootprintQuotient n Θ₁ Θ₂) φ.quotientHeight))
      (z : Square) (r : ℕ), 1 ≤ r → r ≤ (Θ₁ : ℕ) →
      (hmsosPeriodicCompleteFiberPMF_of_summable β φ hs).toOuterMeasure
        {σ | r ≤ (hmsosCompleteFiberDisplacement σ z).natAbs} ≤
          ENNReal.ofReal (50 * Real.exp (-β * r / 4)) +
            if φ ∈ hmsosReconstructionWitnessEvent β hR
              (hmsosPhysicalColumnReferenceTriangle φ z) (historyBudget β * r)
            then 1 else 0
```

* Source objects: the displayed reference, complete fiber, support, mark,
  height pair, or probability law has its full carrier meaning.
* Quantifiers and parameter scope: the displayed binders are universal;
  each existential and its scope is written in the conclusion.
* Normalization: a displayed summability certificate or temperature
  certificate types the actual normalized law. The periodic assembly
  derives the uniform summability and radius certificates internally.
* Conditional ingredients: only the hypotheses explicitly displayed in
  the helper signature are used. The unconditional periodic and annealed
  assemblies supply their quenched and normalization ingredients.
* Conclusions: the entire displayed result, including the periodic radius
  range and the source common-root stationarity clause where present.
-/
