-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Tetris.QuotientOneStep
public import TiltedIsing.Impl.Tetris.CorrectCount

@[expose] public section

namespace TiltedIsing.Impl.Tetris

private theorem quotientBool_other_eq_not {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

/-- Plane no-bubble alone connects every pair of disagreement plaquettes. This is the
edge-connectedness clause needed to turn quotient insertion and deletion into full
`AdmissibleOneStep` statements (the proof of Lemma 2.9 [`lem:phase-tree`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).
The cochain is integrated on the covering lattice, so the proof applies to periodic lifts as
well as finite perturbations. -/
theorem quotientPlaneNoBubble_surfaceConnected (σ : Cube → Bool)
    (hNB : PlaneNoBubble σ) : DisagreementSurfaceConnected σ := by
  intro b b' hb hb'
  change σ b.1 ≠ σ (b.1 + TiltedIsing.unitVec b.2) at hb
  change σ b'.1 ≠ σ (b'.1 + TiltedIsing.unitVec b'.2) at hb'
  let τ : Cube → Bool := planeCoverConfiguration σ b b.1
  have hτcross : τ b.1 ≠ τ (b.1 + TiltedIsing.unitVec b.2) := by
    change planeCoverConfiguration σ b b.1 b.1 ≠
      planeCoverConfiguration σ b b.1 (b.1 + TiltedIsing.unitVec b.2)
    exact (planeCoverConfiguration_disagreement σ b hb b.1 b).mpr .refl
  have hspin : ∀ c d, PlaneSameSpinComponent σ c d → τ c = τ d := by
    intro c d hcd
    change planeCoverConfiguration σ b b.1 c = planeCoverConfiguration σ b b.1 d
    exact planeCoverConfiguration_component_eq σ b hb b.1 hcd
  let e := b.1 + TiltedIsing.unitVec b.2
  let e' := b'.1 + TiltedIsing.unitVec b'.2
  have hplaquette : PlaneSamePlaquetteComponent σ b b' := by
    by_cases hs : σ b.1 = σ b'.1
    · have hs' : σ e = σ e' := by
        calc
          σ e = !σ b.1 := quotientBool_other_eq_not hb
          _ = !σ b'.1 := by rw [hs]
          _ = σ e' := (quotientBool_other_eq_not hb').symm
      have hstart := hspin b.1 b'.1
        (planeNoBubble_sameSpinComponent σ hNB hs)
      have hend := hspin e e'
        (planeNoBubble_sameSpinComponent σ hNB hs')
      have hdiff : τ b'.1 ≠ τ e' := by
        intro heq
        apply hτcross
        calc
          τ b.1 = τ b'.1 := hstart
          _ = τ e' := heq
          _ = τ e := hend.symm
      exact (planeCoverConfiguration_disagreement σ b hb b.1 b').mp hdiff
    · have hs₁ : σ b.1 = σ e' := by
        calc
          σ b.1 = !σ b'.1 := quotientBool_other_eq_not (Ne.symm hs)
          _ = σ e' := (quotientBool_other_eq_not hb').symm
      have hs₂ : σ e = σ b'.1 := by
        calc
          σ e = !σ b.1 := quotientBool_other_eq_not hb
          _ = σ b'.1 := (quotientBool_other_eq_not hs).symm
      have hstart := hspin b'.1 e
        (planeNoBubble_sameSpinComponent σ hNB hs₂.symm)
      have hend := hspin e' b.1
        (planeNoBubble_sameSpinComponent σ hNB hs₁.symm)
      have hdiff : τ b'.1 ≠ τ e' := by
        intro heq
        apply hτcross
        calc
          τ b.1 = τ e' := hend.symm
          _ = τ b'.1 := heq.symm
          _ = τ e := hstart
      exact (planeCoverConfiguration_disagreement σ b hb b.1 b').mp hdiff
  change PlaneSamePlaquetteComponent σ b b'
  exact hplaquette

/-- A quotient modification with plane no-bubble has the full one-step admissibility required
by the source, including edge-connectedness of its lifted disagreement surface. -/
theorem quotientModification_admissible {Q : FiniteTransverseQuotient}
    {h : QuotientPeriodicHeight Q} {D : Set (TransverseQuotientSites Q)}
    {σ : Cube → Bool} (hσ : IsQuotientModification Q σ h D) : AdmissibleOneStep σ := by
  apply (admissibleOneStep_iff_planeNoBubble σ).2
  exact ⟨hσ.2.1, quotientPlaneNoBubble_surfaceConnected σ hσ.2.1⟩

/-- The quotient first-exit theorem supplies full admissibility for the combined patches,
including the lifted edge-connectedness clause. -/
theorem quotient_noBubbleFirstExit_admissible {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hpatch : ∀ i, PlaneNoBubble (I i) ∧
      PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i)) :
    AdmissibleOneStep (combineQuotientPatches Q h D I) := by
  apply (admissibleOneStep_iff_planeNoBubble _).2
  exact ⟨(quotient_noBubbleFirstExit Q h D I hsep hpatch).2,
    quotientPlaneNoBubble_surfaceConnected _
      (quotient_noBubbleFirstExit Q h D I hsep hpatch).2⟩

/-- Insertion on the quotient preserves full one-step admissibility, including connectedness of
the lifted disagreement surface (the proof of Lemma 2.11 [`lem:polymer-factorization`]; the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_insertion_full_admissibility {k: ℕ}
 (Q: FiniteTransverseQuotient) (h: QuotientPeriodicHeight Q)
 (D: Fin k → Set (TransverseQuotientSites Q)) (I: Fin k → Cube → Bool)
 (hsep: QuotientPairwiseSeparatedSupports Q D)
 (hpatch: ∀ i, IsQuotientModification Q (I i) h (D i)):
 IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
 AdmissibleOneStep (combineQuotientPatches Q h D I)
```
* `Q`, `h`, and `D` are the quotient carrier, reference height, and support family.
* `hsep` excludes adjacent supports; `hpatch` gives each isolated modification.
* The combined modification retains its exact support and is fully admissible.
-/
theorem quotient_insertion_full_admissibility {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (I : Fin k → Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hpatch : ∀ i, IsQuotientModification Q (I i) h (D i)) :
    IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
      AdmissibleOneStep (combineQuotientPatches Q h D I) := by
  have hins := quotient_polymer_insertion Q h D I hsep hpatch
  exact ⟨hins.1, quotientModification_admissible hins.1⟩

/-- Deletion of the other quotient supports leaves a fully one-step admissible patch.

```lean
theorem quotient_deletion_full_admissibility {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) (i : Fin k) :
    IsQuotientModification Q (isolateQuotientPatch Q h (D i) σ) h (D i) ∧
      AdmissibleOneStep (isolateQuotientPatch Q h (D i) σ)
```
* `Q`, `h`, and `D` define the quotient, reference, and support family; `σ` is the combined
  modification.
* `hsep` separates distinct supports, `hσ` gives the combined modification, and `i` selects a
  patch.
* The isolated patch retains its support and has full one-step admissibility.
-/
theorem quotient_deletion_full_admissibility {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) (i : Fin k) :
    IsQuotientModification Q (isolateQuotientPatch Q h (D i) σ) h (D i) ∧
      AdmissibleOneStep (isolateQuotientPatch Q h (D i) σ) := by
  have hdel := quotient_polymer_deletion Q h D σ hsep hσ i
  exact ⟨hdel, quotientModification_admissible hdel⟩

/-- Unique quotient decomposition with full one-step admissibility on each isolated patch
(the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotient_unique_decomposition_full_admissibility {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AdmissibleOneStep (I i)) ∧
        combineQuotientPatches Q h D I = σ
```
* `Q`, `h`, and `D` give the quotient carrier, reference height, and supports.
* `hsep` separates distinct supports and `hσ` is admissible on their union.
* The conclusion is the unique family of fully admissible isolated modifications that
  reconstructs `σ`.
-/
theorem quotient_unique_decomposition_full_admissibility {k : ℕ}
    (Q : FiniteTransverseQuotient) (h : QuotientPeriodicHeight Q)
    (D : Fin k → Set (TransverseQuotientSites Q)) (σ : Cube → Bool)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (hσ : IsQuotientModification Q σ h (⋃ i, D i)) :
    ∃! I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AdmissibleOneStep (I i)) ∧
        combineQuotientPatches Q h D I = σ := by
  classical
  obtain ⟨I, hI, hIuniq⟩ := quotient_polymer_unique_decomposition Q h D σ hsep hσ
  refine ⟨I, ?_, ?_⟩
  · exact ⟨fun i => ⟨hI.1 i, quotientModification_admissible (hI.1 i)⟩, hI.2⟩
  · intro J hJ
    apply hIuniq J
    exact ⟨fun i => (hJ.1 i).1, hJ.2⟩

private theorem quotientFamily_eq_isolate {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (σ : Cube → Bool) (hsep : QuotientPairwiseSeparatedSupports Q D)
    (I : Fin k → Cube → Bool)
    (hI : ∀ i, IsQuotientModification Q (I i) h (D i))
    (hcombine : combineQuotientPatches Q h D I = σ) (i : Fin k) :
    I i = isolateQuotientPatch Q h (D i) σ := by
  funext c
  by_cases hc : QuotientAddGroup.mk (squareOfCube c) ∈ D i
  · have hcombined : combineQuotientPatches Q h D I c = I i c := by
      classical
      unfold combineQuotientPatches
      by_cases hex : ∃ j, QuotientAddGroup.mk (squareOfCube c) ∈ D j
      · simp only [dif_pos hex]
        have hj : QuotientAddGroup.mk (squareOfCube c) ∈ D (Classical.choose hex) :=
          Classical.choose_spec hex
        have hchoose : Classical.choose hex = i := by
          by_contra hne
          have hne' : i ≠ Classical.choose hex := fun heq => hne heq.symm
          exact hsep i (Classical.choose hex) hne' _ hc _ hj (Or.inl rfl)
        rw [hchoose]
      · exact False.elim (hex ⟨i, hc⟩)
    rw [hcombine] at hcombined
    simp [isolateQuotientPatch, hc, hcombined]
  · have hnot : squareOfCube c ∉ PlaneDiffSupport (I i) h.1 := by
      rw [(hI i).2.2.2]
      simpa [quotientSupportLift] using hc
    have hIref : I i c = sosSpin h.1 c := by
      apply eq_sosSpin_of_not_mem_diffSupport hnot
    simp [isolateQuotientPatch, hc, hIref]

/-- Insertion, exact excess additivity, and unique deletion on the generic finite quotient with
no coordinate monotonicity imposed (the proof of Lemma 2.15 [`lem:quotient-one-step`]). The
monotonicity-restricted version is proved separately, so callers may either retain a chosen
coordinate constraint or use this unrestricted factorization. -/
theorem quotient_insertion_deletion_plain {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (_hconnected : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q D) :
    (∀ I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i)) →
      IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
        quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
          ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
    (∀ σ : Cube → Bool,
      IsQuotientModification Q σ h (⋃ i, D i) →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) h (D i)) ∧
          combineQuotientPatches Q h D I = σ) := by
  constructor
  · intro I hI
    have hins := quotient_polymer_insertion Q h D I hsep hI
    have hsupport : ∀ i, PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i) :=
      fun i => (hI i).2.2.2
    exact ⟨hins.1, quotientPreimageExcessOn_add Q h D I hsep hsupport⟩
  · intro σ hσ
    exact quotient_polymer_unique_decomposition Q h D σ hsep hσ

/-- Independent insertion, deletion, and exact per-orbit excess additivity on the generic
finite transverse carrier (the proof of Lemma 2.15 [`lem:quotient-one-step`]). Coordinate
monotonicity is retained for each input direction. The quotient modification carrier here
records plane no-bubble admissibility; edge-connectedness of the lifted disagreement surface
is a separate quotient phase-tree step. -/
theorem quotient_insertion_deletion_nb {k : ℕ} (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (D : Fin k → Set (TransverseQuotientSites Q))
    (hconnected : ∀ i,
      ((quotientSupportGraph Q).induce (D i : Set (TransverseQuotientSites Q))).Connected)
    (hsep : QuotientPairwiseSeparatedSupports Q D)
    (j : Fin 3) (hbase : AntitoneIn j (sosSpin h.1)) :
    (∀ I : Fin k → Cube → Bool,
      (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) →
      IsQuotientModification Q (combineQuotientPatches Q h D I) h (⋃ i, D i) ∧
        AntitoneIn j (combineQuotientPatches Q h D I) ∧
        quotientPreimageExcessOn Q (combineQuotientPatches Q h D I) (⋃ i, D i) =
          ∑ i, quotientPreimageExcessOn Q (I i) (D i)) ∧
    (∀ σ : Cube → Bool,
      IsQuotientModification Q σ h (⋃ i, D i) → AntitoneIn j σ →
      ∃! I : Fin k → Cube → Bool,
        (∀ i, IsQuotientModification Q (I i) h (D i) ∧ AntitoneIn j (I i)) ∧
          combineQuotientPatches Q h D I = σ) := by
  constructor
  · intro I hI
    let hpatch : ∀ i, IsQuotientModification Q (I i) h (D i) := fun i => (hI i).1
    have hins := quotient_polymer_insertion Q h D I hsep hpatch
    have hsupport : ∀ i, PlaneDiffSupport (I i) h.1 = quotientSupportLift Q (D i) :=
      fun i => (hpatch i).2.2.2
    exact ⟨hins.1,
      quotient_polymer_preserves_antitone Q h D I j hbase (fun i => (hI i).2)
        hsep hsupport,
      quotientPreimageExcessOn_add Q h D I hsep hsupport⟩
  · intro σ hσ hmono
    let dec := quotient_polymer_unique_decomposition Q h D σ hsep hσ
    refine ⟨dec.choose, ?_, ?_⟩
    · have hchoose := dec.choose_spec.1
      constructor
      · intro i
        refine ⟨hchoose.1 i, ?_⟩
        have heq := quotientFamily_eq_isolate Q h D σ hsep dec.choose
          hchoose.1 hchoose.2 i
        rw [heq]
        exact quotient_isolate_preserves_antitone Q h D σ hsep hσ.2.2.2
          j hbase hmono i
      · exact hchoose.2
    · intro I hI
      apply dec.choose_spec.2
      exact ⟨fun i => (hI.1 i).1, hI.2⟩

/-- Equality of the lifted decorated diagrams determines a quotient-periodic one-step
configuration up to the common vertical shift, and the prescribed column charges remove that
shift (the proof of Lemma 2.15 [`lem:quotient-one-step`]).

```lean
theorem quotientDecoration_injective (Q: FiniteTransverseQuotient)
 (h: QuotientPeriodicHeight Q) (σ τ : Cube → Bool)
 (_hσperiod: IsQuotientPeriodicConfig Q σ)
 (_hτperiod: IsQuotientPeriodicConfig Q τ)
 (hσ : IsAdmissiblePreimage σ h.1) (hτ : IsAdmissiblePreimage τ h.1)
 (hdec: toDecoratedDotArrow σ hσ.1 = toDecoratedDotArrow τ hτ.1): σ = τ
```
* `Q` and `h` specify the finite transverse quotient and its offset-periodic reference height.
* `σ` and `τ` are invariant quotient configurations, with plane one-step admissibility and
 the same prescribed column charges (`hσ` and `hτ`).
* `hdec` equates the pulled-back decorated diagrams at every covering-lattice corner.
* The conclusion is equality; the reconstruction shift exists first and is zero by the charge.
-/
theorem quotientDecoration_injective (Q : FiniteTransverseQuotient)
    (h : QuotientPeriodicHeight Q) (σ τ : Cube → Bool)
    (_hσperiod : IsQuotientPeriodicConfig Q σ)
    (_hτperiod : IsQuotientPeriodicConfig Q τ)
    (hσ : IsAdmissiblePreimage σ h.1) (hτ : IsAdmissiblePreimage τ h.1)
    (hdec : toDecoratedDotArrow σ hσ.1 = toDecoratedDotArrow τ hτ.1) : σ = τ :=
  preimage_eq_of_equal_decoration h.1 σ τ hσ hτ hdec

end TiltedIsing.Impl.Tetris

end
