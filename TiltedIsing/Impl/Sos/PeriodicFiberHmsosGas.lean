-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sos.PeriodicFiberOuterEnergy

/-! # Retained HMSOS constraints under quotient polymer insertion

See the proof of Proposition 3.8 [`prop:periodic-fiber`]; Lemma 2.15 [`lem:quotient-one-step`]: both transverse coordinate monotonicities
and the fixed slab constraints survive insertion and deletion. All
supports are the existing quotient support carrier, including wrapping
supports and the whole torus.
-/

@[expose] public section
namespace TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris TiltedIsing.Impl.Lozenge
noncomputable section

/-- The two retained coordinate inclusions together with a pointwise
carrier restriction, the proof of Proposition 3.8 [`prop:periodic-fiber`]. Taking the restriction to be the
bottom/top slab conditions recovers the finite tilted HMSOS carrier. -/
def PeriodicFiberRetained (B : Cube → Bool → Prop) (σ : Cube → Bool) : Prop :=
  AntitoneIn 0 σ ∧ AntitoneIn 1 σ ∧ ∀ c, B c (σ c)

/-- Isolating a member of an inserted separated family recovers that
member, the proof of Proposition 3.8 [`prop:periodic-fiber`]. -/
theorem periodicFiber_isolate_combine {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (I : Fin k → Cube → Bool) (hs : QuotientPairwiseSeparatedSupports Q D)
    (hm : ∀ i, IsQuotientModification Q (I i) h (D i)) (i : Fin k) :
    isolateQuotientPatch Q h (D i) (combineQuotientPatches Q h D I) = I i := by
  classical
  funext c
  by_cases hc : QuotientAddGroup.mk (squareOfCube c) ∈ D i
  · have hx : ∃ j, QuotientAddGroup.mk (squareOfCube c) ∈ D j := ⟨i,hc⟩
    have hi : Classical.choose hx = i := by
      by_contra hne
      exact hs _ _ hne _ (Classical.choose_spec hx) _ hc (Or.inl rfl)
    simp [isolateQuotientPatch, hc, combineQuotientPatches, hx, hi]
  · have hnot : squareOfCube c ∉ PlaneDiffSupport (I i) h.1 := by
      rw [(hm i).2.2.2]
      exact hc
    have he := eq_sosSpin_of_not_mem_diffSupport (c := c) hnot
    simpa [isolateQuotientPatch, hc] using he.symm

/-- The local constraints factor over separated connected supports.
The empty family is included, with the reference as its reconstruction,
Proposition 3.8 [`prop:periodic-fiber`]. -/
theorem periodicFiber_retained_insertion_iff {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (I : Fin k → Cube → Bool) (hs : QuotientPairwiseSeparatedSupports Q D)
    (hm : ∀ i, IsQuotientModification Q (I i) h (D i))
    (B : Cube → Bool → Prop) (hb : PeriodicFiberRetained B (sosSpin h.1)) :
    PeriodicFiberRetained B (combineQuotientPatches Q h D I) ↔
      ∀ i, PeriodicFiberRetained B (I i) := by
  classical
  have hins := quotient_polymer_insertion Q h D I hs hm
  constructor
  · intro hc i
    rw [← periodicFiber_isolate_combine Q h D I hs hm i]
    refine ⟨quotient_isolate_preserves_antitone Q h D _ hs hins.1.2.2.2 0 hb.1 hc.1 i,
      quotient_isolate_preserves_antitone Q h D _ hs hins.1.2.2.2 1 hb.2.1 hc.2.1 i, ?_⟩
    intro c
    by_cases hmem : QuotientAddGroup.mk (squareOfCube c) ∈ D i
    · simpa [isolateQuotientPatch, hmem] using hc.2.2 c
    · simpa [isolateQuotientPatch, hmem] using hb.2.2 c
  · intro hc
    refine ⟨quotient_polymer_preserves_antitone Q h D I 0 hb.1
        (fun i => (hc i).1) hs (fun i => (hm i).2.2.2),
      quotient_polymer_preserves_antitone Q h D I 1 hb.2.1
        (fun i => (hc i).2.1) hs (fun i => (hm i).2.2.2), ?_⟩
    intro c
    by_cases hx : ∃ j, QuotientAddGroup.mk (squareOfCube c) ∈ D j
    · simpa [combineQuotientPatches, hx] using (hc (Classical.choose hx)).2.2 c
    · simpa [combineQuotientPatches, hx] using hb.2.2 c

/-- The support of a raw configuration in quotient coordinates. This
extends the existing state support by the same formula, the proof of Proposition 3.8 [`prop:periodic-fiber`]. -/
def periodicFiberRawSupport (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) : Set (TransverseQuotientSites Q) :=
  {v | quotientSiteRepresentative Q v ∈ PlaneDiffSupport σ h.1}

/-- The retained Boltzmann weight of a configuration, Proposition 3.8 [`prop:periodic-fiber`]. -/
def periodicFiberRetainedWeight (B : Cube → Bool → Prop) (β : ℝ)
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (σ : Cube → Bool) : ENNReal := by
  classical
  exact if PeriodicFiberRetained B σ then
    ENNReal.ofReal (Real.exp (-β * (quotientPreimageExcessOn Q σ
      (periodicFiberRawSupport Q h σ) : ℝ))) else 0

/-- A modification's raw support is exactly its specified support,
the proof of Proposition 3.8 [`prop:periodic-fiber`]. -/
theorem periodicFiberRawSupport_eq (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ : Cube → Bool)
    (D : Set (TransverseQuotientSites Q)) (hm : IsQuotientModification Q σ h D) :
    periodicFiberRawSupport Q h σ = D := by
  ext v
  simp [periodicFiberRawSupport, hm.2.2.2, quotientSupportLift,
    quotientSiteRepresentative_spec]

/-- Retaining both monotonicities and a pointwise carrier condition
preserves the insertion product identity, the proof of Proposition 3.8 [`prop:periodic-fiber`]. -/
theorem periodicFiber_retainedWeight_product {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (I : Fin k → Cube → Bool) (hs : QuotientPairwiseSeparatedSupports Q D)
    (hm : ∀ i, IsQuotientModification Q (I i) h (D i))
    (B : Cube → Bool → Prop) (hb : PeriodicFiberRetained B (sosSpin h.1)) (β : ℝ) :
    periodicFiberRetainedWeight B β Q h (combineQuotientPatches Q h D I) =
      ∏ i, periodicFiberRetainedWeight B β Q h (I i) := by
  classical
  have hiff := periodicFiber_retained_insertion_iff Q h D I hs hm B hb
  by_cases ht : ∀ i, PeriodicFiberRetained B (I i)
  · have hins := (quotient_polymer_insertion Q h D I hs hm).1
    have hadd := quotientPreimageExcessOn_add Q h D I hs (fun i => (hm i).2.2.2)
    simp only [periodicFiberRetainedWeight, if_pos (hiff.mpr ht), if_pos (ht _)]
    rw [periodicFiberRawSupport_eq Q h _ _ hins, hadd]
    have he : -β * ((∑ i, quotientPreimageExcessOn Q (I i) (D i) : ℕ) : ℝ) =
        ∑ i, -β * (quotientPreimageExcessOn Q (I i) (D i) : ℝ) := by
      simp [Nat.cast_sum, Finset.mul_sum]
    rw [he, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
    apply Finset.prod_congr rfl
    intro i hi
    rw [periodicFiberRawSupport_eq Q h _ _ (hm i)]
  · have hn : ¬ PeriodicFiberRetained B (combineQuotientPatches Q h D I) :=
      fun h => ht (hiff.mp h)
    obtain ⟨i, hi⟩ := not_forall.mp ht
    rw [periodicFiberRetainedWeight, if_neg hn]
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [periodicFiberRetainedWeight, hi]

/-- The hard-core gas with the retained local constraints is obtained by
summing only the corresponding actual preimages at each connected
support, Proposition 3.8 [`prop:periodic-fiber`]. This auxiliary theorem permits any pointwise
carrier restriction satisfied by the reference. -/
theorem periodicFiber_retainedGas (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (B : Cube → Bool → Prop)
    (hb : PeriodicFiberRetained B (sosSpin h.1)) (β : ℝ) :
    (∑' σ : QuotientOneStepFiber Q h, periodicFiberRetainedWeight B β Q h σ.1) =
      ∑' F : {F : Finset (Finset (TransverseQuotientSites Q)) //
        F ∈ quotientFiberHardCoreFamilies Q},
        ∏ i : Fin (Fintype.card {D // D ∈ F.1}),
          ∑' σ : PeriodicFiberQuotientDefect Q h (quotientSupportFamilyEnum Q F.1 i),
            periodicFiberRetainedWeight B β Q h σ.1.1 := by
  apply quotientFiber_weightedGas_of_insertionProduct
  intro k D I hc hs hm
  exact periodicFiber_retainedWeight_product Q h (fun i => (D i : Set _)) I hs hm B hb β

end
end TiltedIsing.Impl.Sos
