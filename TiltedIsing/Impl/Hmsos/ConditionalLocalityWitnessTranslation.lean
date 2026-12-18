-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitWitnessAverage
public import TiltedIsing.Impl.RG.CanonicalCovariance
public import TiltedIsing.Impl.RG.CanonicalPeriodicEnlargement
public import TiltedIsing.Impl.RG.CanonicalSupportTranslation
public import TiltedIsing.Impl.Lozenge.TorusLattice
public import TiltedIsing.Impl.Tetris.DotArrow

/-! # Translation covariance of the HMSOS reference witness event

See the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]: the pointwise bad-witness events transform with the reference triangle.
This is the event-level input for replacing their spatial average by the `hmsosWitnessAlpha`.
-/

@[expose] public section
namespace TiltedIsing.Impl.Hmsos

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Tetris TiltedIsing.Impl.Transfer
open TiltedIsing.Impl.Sos
open MeasureTheory
open scoped Classical

/-- Translating the periodic reference and the rooted triangle together preserves the source
large-witness event (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosReconstructionWitnessEvent_sortedShift_iff
    {n Θ₁ Θ₂ : ℕ+} (β : ℝ) (hR : 2 ≤ historyRadius β)
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v : Cube)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    periodicReferenceSortedShift φ v ∈ hmsosReconstructionWitnessEvent β hR
        (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s ↔
      φ ∈ hmsosReconstructionWitnessEvent β hR x s := by
  let t := -diagProj v
  constructor
  · intro h
    obtain ⟨D', hD', hconn', hbad', hx', hsize'⟩ := h
    let D := canonicalSupportTranslation (-v) D'
    have hshift : canonicalSupportTranslation v D = D' := by
      dsimp [D]
      simpa only [neg_neg] using canonicalSupportTranslation_inverse (-v) D'
    have hDcard : D.card = D'.card := by
      rw [← hshift]
      exact (canonicalSupportTranslation_card v D).symm
    have hD : D.Nonempty := Finset.card_pos.mp (by
      rw [hDcard]
      exact Finset.card_pos.mpr hD')
    have hconn : PeriodicSupportConnected D := by
      rw [← hshift] at hconn'
      exact (periodicSupportConnected_latticeShift_iff v D).mp hconn'
    have hbad : periodicFootprintBad φ (historyBudget β) D :=
      (periodicFootprintBad_latticeShift_iff φ v (historyBudget β) D).mp
        (hshift ▸ hbad')
    have hw := periodicFootprintWitness_latticeShift φ v D
      (historyLength β) (historyRadius β) hR
    have hsupport := canonicalPatternTranslation_support t
      (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR)
    have hx0 : x ∈ periodicPatternSupport n Θ₁ Θ₂
        (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR) := by
      have hximg : canonicalVertexTranslation n Θ₁ Θ₂ t x ∈
          (periodicPatternSupport n Θ₁ Θ₂
            (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR)).image
              (canonicalVertexTranslation n Θ₁ Θ₂ t) := by
        have hxshift : canonicalVertexTranslation n Θ₁ Θ₂ t x ∈
            periodicPatternSupport n Θ₁ Θ₂
              (periodicFootprintWitness (periodicReferenceSortedShift φ v)
                (canonicalSupportTranslation v D) (historyLength β) (historyRadius β) hR) := by
          have hxshift' := hx'
          rw [← hshift] at hxshift'
          change canonicalVertexTranslation n Θ₁ Θ₂ t x ∈
            periodicPatternSupport n Θ₁ Θ₂
              (periodicFootprintWitness (periodicReferenceSortedShift φ v)
                (canonicalSupportTranslation v D) (historyLength β) (historyRadius β) hR)
            at hxshift'
          exact hxshift'
        rw [hw, hsupport] at hxshift
        exact hxshift
      obtain ⟨y, hy, hxy⟩ := Finset.mem_image.mp hximg
      have hinj : Function.Injective (canonicalVertexTranslation n Θ₁ Θ₂ t) := by
        intro a b hab
        have hfirst := congrArg Prod.fst hab
        have hcolor := congrArg Prod.snd hab
        change a.1 + QuotientAddGroup.mk (sortingTranslation t) =
          b.1 + QuotientAddGroup.mk (sortingTranslation t) at hfirst
        exact Prod.ext (add_right_cancel hfirst) hcolor
      exact hinj hxy ▸ hy
    have hsize : s ≤
        (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR).card := by
      have hsizeShift := hsize'
      rw [← hshift] at hsizeShift
      have hsizeShift : s ≤ (canonicalPatternTranslation t
          (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR)).card := by
        rw [hw] at hsizeShift
        exact hsizeShift
      simpa [canonicalPatternTranslation] using hsizeShift
    exact ⟨D, hD, hconn, hbad, hx0, hsize⟩
  · intro h
    obtain ⟨D, hD, hconn, hbad, hx, hsize⟩ := h
    let D' := canonicalSupportTranslation v D
    have hD' : D'.Nonempty := Finset.card_pos.mp (by
      dsimp [D']
      rw [canonicalSupportTranslation_card]
      exact Finset.card_pos.mpr hD)
    have hconn' : PeriodicSupportConnected D' :=
      (periodicSupportConnected_latticeShift_iff v D).mpr hconn
    have hbad' : periodicFootprintBad (periodicReferenceSortedShift φ v)
        (historyBudget β) D' := by
      simpa only [D'] using
        (periodicFootprintBad_latticeShift_iff φ v (historyBudget β) D).mpr hbad
    have hw := periodicFootprintWitness_latticeShift φ v D
      (historyLength β) (historyRadius β) hR
    have hsupport := canonicalPatternTranslation_support t
      (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR)
    have hx' : canonicalVertexTranslation n Θ₁ Θ₂ t x ∈
        periodicPatternSupport n Θ₁ Θ₂
          (periodicFootprintWitness (periodicReferenceSortedShift φ v)
            D' (historyLength β) (historyRadius β) hR) := by
      rw [hw, hsupport]
      exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hsize' : s ≤
        (periodicFootprintWitness (periodicReferenceSortedShift φ v)
          D' (historyLength β) (historyRadius β) hR).card := by
      have hsizeShift : s ≤ (canonicalPatternTranslation t
          (periodicFootprintWitness φ D (historyLength β) (historyRadius β) hR)).card := by
        simpa [canonicalPatternTranslation] using hsize
      rw [← hw] at hsizeShift
      change s ≤ (periodicFootprintWitness (periodicReferenceSortedShift φ v)
        (canonicalSupportTranslation v D) (historyLength β) (historyRadius β) hR).card
        at hsizeShift
      change s ≤ (periodicFootprintWitness (periodicReferenceSortedShift φ v)
        D' (historyLength β) (historyRadius β) hR).card
      exact hsizeShift
    exact ⟨D', hD', hconn', hbad', hx', hsize'⟩

/-- Event form of translation invariance for a periodic reference law. It states that translating
the reference preserves the law of every measurable event (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]).
-/
def HmsosPeriodicReferenceShiftInvariant {n Θ₁ Θ₂ : ℕ+}
    [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) : Prop :=
  ∀ (v : Cube) (E : Set (PeriodicFootprintReference n Θ₁ Θ₂)),
    ν ((fun φ => periodicReferenceSortedShift φ v) ⁻¹' E) = ν E

/-- Under a translation-invariant reference law, the probabilities of the source witness events
at translated triangles agree. Together with the `hmsosWitnessAlpha_node`, this identifies
the spatially averaged witness contribution with `hmsosWitnessAlpha`. -/
theorem hmsosReconstructionWitnessEvent_probability_sortedShift_eq
    {n Θ₁ Θ₂ : ℕ+} [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hInv : HmsosPeriodicReferenceShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (v : Cube) (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    (ν (hmsosReconstructionWitnessEvent β hR
      (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s)).toReal =
        (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal := by
  let E := hmsosReconstructionWitnessEvent β hR
    (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s
  have hpre : (fun ψ => periodicReferenceSortedShift ψ v) ⁻¹' E =
      hmsosReconstructionWitnessEvent β hR x s := by
    ext ψ
    exact hmsosReconstructionWitnessEvent_sortedShift_iff β hR ψ v x s
  change ∀ (v : Cube) (E : Set (PeriodicFootprintReference n Θ₁ Θ₂)),
    ν ((fun φ => periodicReferenceSortedShift φ v) ⁻¹' E) = ν E at hInv
  have hmeasure := hInv v E
  rw [hpre] at hmeasure
  exact congrArg ENNReal.toReal hmeasure.symm

/-- The diagonal-vertex translation action is transitive on each triangle color. -/
theorem hmsosCanonicalVertexTranslation_transitive_sameColor
    {n Θ₁ Θ₂ : ℕ+} (x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂))
    (hcolor : x.2 = y.2) :
    ∃ v : Cube,
      canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x = y := by
  obtain ⟨δ, hδ⟩ := QuotientAddGroup.mk_surjective (y.1 - x.1)
  let t : HexCoord := (δ.2 - δ.1, -δ.1)
  let v : Cube := (-t.1, -t.2, 0)
  have hsort : sortingTranslation t = δ := by
    ext <;> simp [sortingTranslation, t] <;> ring
  have hv : -diagProj v = t := by
    ext <;> simp [diagProj, v] <;> ring
  have hxy : canonicalVertexTranslation n Θ₁ Θ₂ t x = y := by
    apply Prod.ext
    · change x.1 + QuotientAddGroup.mk (sortingTranslation t) = y.1
      rw [hsort, hδ]
      abel
    · exact hcolor
  exact ⟨v, by rw [hv]; exact hxy⟩

/-- For a translation-invariant reference law, witness probabilities are constant on each
triangle color class. -/
theorem hmsosReconstructionWitnessEvent_probability_eq_of_sameColor
    {n Θ₁ Θ₂ : ℕ+} [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂))
    (hInv : HmsosPeriodicReferenceShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ)
    (hcolor : x.2 = y.2) :
    (ν (hmsosReconstructionWitnessEvent β hR y s)).toReal =
      (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal := by
  obtain ⟨v, hv⟩ := hmsosCanonicalVertexTranslation_transitive_sameColor x y hcolor
  have h := hmsosReconstructionWitnessEvent_probability_sortedShift_eq
    ν hInv β hR v x s
  rw [hv] at h
  exact h

/-- Under a translation-invariant reference law, every rooted witness-event probability is at
most twice its spatial average `hmsosWitnessAlpha` (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). Translation invariance makes the probability constant on each of the two triangle
colors; averaging over the two colors gives the factor two used in the parent estimate. -/
theorem hmsosReconstructionWitnessEvent_probability_le_twoAlpha
    {n Θ₁ Θ₂ : ℕ+} [MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂)]
    (ν : Measure (PeriodicFootprintReference n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicReferenceShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (s : ℝ) (hs : 1 ≤ s) :
    ∀ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal ≤
        2 * hmsosWitnessAlpha β hR ν s := by
  classical
  let fD : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let fB : Fintype Bool := inferInstance
  let fQ : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  let fP : Fintype (DiagonalTorus n Θ₁ Θ₂ × Bool) := @instFintypeProd _ _ fD fB
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := fD
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := fQ
  let p : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → ℝ := fun x =>
    (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal
  have hconst (b : Bool) (x : DiagonalTorus n Θ₁ Θ₂) :
      p (x, b) = p (0, b) := by
    simpa [p] using (hmsosReconstructionWitnessEvent_probability_eq_of_sameColor
      ν hInv β hR (x, b) (0, b) s rfl).symm
  have hsum :
      (∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂), p x) =
        (torusArea n Θ₁ Θ₂ : ℝ) * (p (0, false) + p (0, true)) := by
    have hsumProd :
        @Finset.sum (DiagonalTorus n Θ₁ Θ₂ × Bool) ℝ inferInstance
          (@Finset.univ (DiagonalTorus n Θ₁ Θ₂ × Bool) fP) p =
          (torusArea n Θ₁ Θ₂ : ℝ) * (p (0, false) + p (0, true)) := by
      letI : Fintype (DiagonalTorus n Θ₁ Θ₂ × Bool) := fP
      rw [Fintype.sum_prod_type]
      calc
        (∑ x : DiagonalTorus n Θ₁ Θ₂, ∑ b : Bool, p (x, b)) =
            ∑ x : DiagonalTorus n Θ₁ Θ₂, (p (0, false) + p (0, true)) := by
          apply Finset.sum_congr rfl
          intro x hx
          rw [Fintype.sum_bool]
          rw [hconst false x, hconst true x]
          ring
        _ = (Fintype.card (DiagonalTorus n Θ₁ Θ₂) : ℝ) *
            (p (0, false) + p (0, true)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
          ring
        _ = (torusArea n Θ₁ Θ₂ : ℝ) * (p (0, false) + p (0, true)) := by
          rw [← Nat.card_eq_fintype_card, diagonalTorus_card]
    calc
      (∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂), p x) =
          @Finset.sum (DiagonalTorus n Θ₁ Θ₂ × Bool) ℝ inferInstance
            (@Finset.univ (DiagonalTorus n Θ₁ Θ₂ × Bool) fP) p := by
        exact @Fintype.sum_equiv _ _ ℝ fQ fP inferInstance
          (Equiv.refl _) p p (by intro x; rfl)
      _ = _ := hsumProd
  have hsumEvent :
      (∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
        (ν (hmsosReconstructionWitnessEvent β hR x s)).toReal) =
        (torusArea n Θ₁ Θ₂ : ℝ) * (p (0, false) + p (0, true)) := by
    simpa [p] using hsum
  have hα := hmsosWitnessAlpha_node β hR ν s hs
  have harea : 0 < (torusArea n Θ₁ Θ₂ : ℝ) := by
    unfold torusArea
    have hn := n.pos
    have h₁ := Θ₁.pos
    have h₂ := Θ₂.pos
    positivity
  have hsumAlpha :
      2 * hmsosWitnessAlpha β hR ν s = p (0, false) + p (0, true) := by
    have hareaCast : (torusArea n Θ₁ Θ₂ : ℝ) =
        (n : ℝ) * ((n : ℝ) + (Θ₁ : ℝ) + (Θ₂ : ℝ)) := by
      simp [torusArea]
    rw [hα, ← hareaCast, hsumEvent]
    field_simp [ne_of_gt harea]
  have hp0 : 0 ≤ p (0, false) := by
    exact ENNReal.toReal_nonneg
  have hp1 : 0 ≤ p (0, true) := by
    exact ENNReal.toReal_nonneg
  intro x
  change p x ≤ 2 * hmsosWitnessAlpha β hR ν s
  rw [hsumAlpha]
  rcases x with ⟨x, b⟩
  cases b with
  | false =>
      change p (x, false) ≤ _
      rw [hconst false x]
      linarith
  | true =>
      change p (x, true) ≤ _
      rw [hconst true x]
      linarith

end TiltedIsing.Impl.Hmsos
end
