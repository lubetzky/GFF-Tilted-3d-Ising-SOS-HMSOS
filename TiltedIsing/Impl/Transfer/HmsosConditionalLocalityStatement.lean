-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Hmsos.ConditionalLocalityParent
public import TiltedIsing.Impl.Hmsos.ConditionalLocalityWitnessTranslation
public import TiltedIsing.Impl.RG.CanonicalPeriodicActivity
public import TiltedIsing.Impl.Lozenge.GeometryPeriodicFootprint
public import TiltedIsing.Impl.Tetris.DotArrow

/-! # Conditional locality including wrapping HMSOS defects -/

@[expose] public section
namespace TiltedIsing.Impl.Transfer

open MeasureTheory
open TiltedIsing.Impl.Hmsos TiltedIsing.Impl.Ising.ContourGas
open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.RG TiltedIsing.Impl.Sos
open TiltedIsing.Impl.Tetris
open scoped Classical
noncomputable section

local instance (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (PeriodicFootprintReference n Θ₁ Θ₂) :=
  ⊤

local instance hmsosConditionalTilingTriangles (n Θ₁ Θ₂ : ℕ+) :
    Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _

/-! The annealed source law is a law on periodic reference tilings, with the common
height lift forgotten.  The diagonal cube shift changes only that common lift; spatial
translations still act on the resulting tiling class. -/

private theorem hmsosPeriodicReference_eq_of_spin_eq {n Θ₁ Θ₂ : ℕ+}
    {φ ψ : PeriodicFootprintReference n Θ₁ Θ₂} (h : φ.spin = ψ.spin) : φ = ψ := by
  cases φ with
  | mk φspin φmono φends φperiodic =>
    cases ψ with
    | mk ψspin ψmono ψends ψperiodic =>
      change φspin = ψspin at h
      cases h
      have hmono : φmono = ψmono := Subsingleton.elim _ _
      have hends : φends = ψends := Subsingleton.elim _ _
      have hperiodic : φperiodic = ψperiodic := Subsingleton.elim _ _
      cases hmono
      cases hends
      cases hperiodic
      rfl

private theorem hmsosPeriodicReferenceSortedShift_add {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) (v w : Cube) :
    periodicReferenceSortedShift (periodicReferenceSortedShift φ v) w =
      periodicReferenceSortedShift φ (v + w) := by
  apply hmsosPeriodicReference_eq_of_spin_eq
  funext c
  change φ.spin (c + footprintSortCube w + footprintSortCube v) =
    φ.spin (c + footprintSortCube (v + w))
  congr 1
  ext <;> simp [footprintSortCube] <;> ring

private theorem hmsosPeriodicReferenceSortedShift_zero {n Θ₁ Θ₂ : ℕ+}
    (φ : PeriodicFootprintReference n Θ₁ Θ₂) :
    periodicReferenceSortedShift φ (0, 0, 0) = φ := by
  apply hmsosPeriodicReference_eq_of_spin_eq
  funext c
  change φ.spin (c + (0, 0, 0)) = φ.spin c
  simp [Prod.add_def]

/-- Periodic reference tilings, represented by their reference modulo a common vertical
height lift (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
def HmsosPeriodicTilingSetoid (n Θ₁ Θ₂ : ℕ+) :
    Setoid (PeriodicFootprintReference n Θ₁ Θ₂) where
  r φ ψ := ∃ k : ℤ, periodicReferenceSortedShift φ (k, k, k) = ψ
  iseqv := {
    refl := by intro φ; exact ⟨0, hmsosPeriodicReferenceSortedShift_zero φ⟩
    symm := by
      intro φ ψ h
      obtain ⟨k, hk⟩ := h
      refine ⟨-k, ?_⟩
      calc
        periodicReferenceSortedShift ψ (-k, -k, -k) =
            periodicReferenceSortedShift
              (periodicReferenceSortedShift φ (k, k, k)) (-k, -k, -k) := by rw [hk]
        _ = periodicReferenceSortedShift φ ((k, k, k) + (-k, -k, -k)) := by
          rw [hmsosPeriodicReferenceSortedShift_add]
        _ = periodicReferenceSortedShift φ (0, 0, 0) := by simp
        _ = φ := hmsosPeriodicReferenceSortedShift_zero φ
    trans := by
      intro φ ψ χ hφψ hψχ
      obtain ⟨k, hk⟩ := hφψ
      obtain ⟨l, hl⟩ := hψχ
      refine ⟨k + l, ?_⟩
      calc
        periodicReferenceSortedShift φ (k + l, k + l, k + l) =
            periodicReferenceSortedShift φ ((k, k, k) + (l, l, l)) := by
          rfl
        _ = periodicReferenceSortedShift
            (periodicReferenceSortedShift φ (k, k, k)) (l, l, l) :=
          (hmsosPeriodicReferenceSortedShift_add φ _ _).symm
        _ = periodicReferenceSortedShift ψ (l, l, l) := by rw [hk]
        _ = χ := hl
  }

/-- A reference tiling as an absolute-height equivalence class. -/
abbrev HmsosPeriodicTilingClass (n Θ₁ Θ₂ : ℕ+) :=
  Quotient (HmsosPeriodicTilingSetoid n Θ₁ Θ₂)

instance (n Θ₁ Θ₂ : ℕ+) : MeasurableSpace (HmsosPeriodicTilingClass n Θ₁ Θ₂) := ⊤

/-- Spatial translation of the reference tiling class. -/
def hmsosPeriodicTilingTranslate {n Θ₁ Θ₂ : ℕ+} (v : Cube) :
    HmsosPeriodicTilingClass n Θ₁ Θ₂ → HmsosPeriodicTilingClass n Θ₁ Θ₂ :=
  Quotient.map (fun φ => periodicReferenceSortedShift φ v) (by
    intro φ ψ h
    obtain ⟨k, hk⟩ := h
    refine ⟨k, ?_⟩
    calc
      periodicReferenceSortedShift (periodicReferenceSortedShift φ v) (k, k, k) =
          periodicReferenceSortedShift φ (v + (k, k, k)) :=
        hmsosPeriodicReferenceSortedShift_add φ _ _
      _ = periodicReferenceSortedShift φ ((k, k, k) + v) := by
        congr 1
        ext <;> simp [add_comm]
      _ = periodicReferenceSortedShift
          (periodicReferenceSortedShift φ (k, k, k)) v :=
        (hmsosPeriodicReferenceSortedShift_add φ _ _).symm
      _ = periodicReferenceSortedShift ψ v := by rw [hk]
  )

/-- Translation invariance for probability laws on reference tilings, not on absolute-height
representatives. -/
def HmsosPeriodicTilingShiftInvariant {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)) : Prop :=
  ∀ (v : Cube) (E : Set (HmsosPeriodicTilingClass n Θ₁ Θ₂)),
    ν ((hmsosPeriodicTilingTranslate v) ⁻¹' E) = ν E

/-- The source reconstruction-witness event on a tiling class. -/
def hmsosTilingReconstructionWitnessEvent {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    Set (HmsosPeriodicTilingClass n Θ₁ Θ₂) :=
  {q | Quotient.lift (fun φ : PeriodicFootprintReference n Θ₁ Θ₂ =>
      φ ∈ hmsosReconstructionWitnessEvent β hR x s) (by
        intro φ ψ h
        obtain ⟨k, hk⟩ := h
        have hshift := hmsosReconstructionWitnessEvent_sortedShift_iff
          β hR φ (k, k, k) x s
        have hzero : -diagProj (k, k, k) = (0, 0) := by
          simp [diagProj]
        rw [hzero] at hshift
        have hvertex : canonicalVertexTranslation n Θ₁ Θ₂ (0, 0) x = x := by
          apply Prod.ext
          · change x.1 + QuotientAddGroup.mk (sortingTranslation (0, 0)) = x.1
            have ht : sortingTranslation (0, 0) = 0 := by
              ext <;> simp [sortingTranslation]
            rw [ht, QuotientAddGroup.mk_zero, add_zero]
          · rfl
        rw [hvertex] at hshift
        apply propext
        rw [← hk]
        exact hshift.symm) q}

/-- The annealed witness tail on reference tilings, normalized by the number of physical
triangles. -/
def hmsosTilingWitnessAlpha {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)) (s : ℝ) : ℝ :=
  (2 * (torusArea n Θ₁ Θ₂ : ℝ))⁻¹ *
    ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal

/-- The class witness event translates with its root triangle. This is the quotient form of
the witness shift lemma (the proof of Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosTilingWitnessEvent_translate_iff {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hR : 2 ≤ historyRadius β) (v : Cube)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    (hmsosPeriodicTilingTranslate v) ⁻¹'
        hmsosTilingReconstructionWitnessEvent β hR
          (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s =
      hmsosTilingReconstructionWitnessEvent β hR x s := by
  ext q
  induction q using Quotient.inductionOn with
  | h φ =>
      change periodicReferenceSortedShift φ v ∈
          hmsosReconstructionWitnessEvent β hR
            (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s ↔
        φ ∈ hmsosReconstructionWitnessEvent β hR x s
      exact hmsosReconstructionWitnessEvent_sortedShift_iff β hR φ v x s

/-- Translation invariant probability laws on tiling classes give equal probabilities to roots
related by the diagonal translation action. -/
theorem hmsosTilingWitnessEvent_probability_translate_eq {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂))
    (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (v : Cube)
    (x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ) :
    (ν (hmsosTilingReconstructionWitnessEvent β hR
      (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s)).toReal =
        (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal := by
  let E := hmsosTilingReconstructionWitnessEvent β hR
    (canonicalVertexTranslation n Θ₁ Θ₂ (-diagProj v) x) s
  have hpre : (hmsosPeriodicTilingTranslate v) ⁻¹' E =
      hmsosTilingReconstructionWitnessEvent β hR x s :=
    hmsosTilingWitnessEvent_translate_iff β hR v x s
  have hmeasure := hInv v E
  rw [hpre] at hmeasure
  exact congrArg ENNReal.toReal hmeasure.symm

/-- The diagonal-vertex action is transitive on each triangle color. -/
theorem hmsosTilingWitnessEvent_probability_eq_of_sameColor {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂))
    (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (x y : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) (s : ℝ)
    (hcolor : x.2 = y.2) :
    (ν (hmsosTilingReconstructionWitnessEvent β hR y s)).toReal =
      (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal := by
  obtain ⟨v, hv⟩ := hmsosCanonicalVertexTranslation_transitive_sameColor x y hcolor
  have h := hmsosTilingWitnessEvent_probability_translate_eq ν hInv β hR v x s
  rw [hv] at h
  exact h

/-- Under a translation-invariant probability law on tiling classes, each rooted witness tail is
at most twice the class-averaged `hmsosTilingWitnessAlpha`. -/
theorem hmsosTilingWitnessEvent_probability_le_twoAlpha {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β) (s : ℝ) (hs : 1 ≤ s) :
    ∀ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂),
      (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal ≤
        2 * hmsosTilingWitnessAlpha β hR ν s := by
  classical
  let fD : Fintype (DiagonalTorus n Θ₁ Θ₂) := Fintype.ofFinite _
  let fB : Fintype Bool := inferInstance
  let fQ : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := Fintype.ofFinite _
  let fP : Fintype (DiagonalTorus n Θ₁ Θ₂ × Bool) := @instFintypeProd _ _ fD fB
  letI : Fintype (DiagonalTorus n Θ₁ Θ₂) := fD
  letI : Fintype (QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)) := fQ
  let p : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂) → ℝ := fun x =>
    (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal
  have hconst (b : Bool) (x : DiagonalTorus n Θ₁ Θ₂) :
      p (x, b) = p (0, b) := by
    simpa [p] using (hmsosTilingWitnessEvent_probability_eq_of_sameColor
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
          rw [Fintype.sum_bool, hconst false x, hconst true x]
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
  have harea : 0 < (torusArea n Θ₁ Θ₂ : ℝ) := by
    unfold torusArea
    have hn := n.pos
    have h₁ := Θ₁.pos
    have h₂ := Θ₂.pos
    positivity
  have hsumAlpha :
      2 * hmsosTilingWitnessAlpha β hR ν s = p (0, false) + p (0, true) := by
    change 2 * ((2 * (torusArea n Θ₁ Θ₂ : ℝ))⁻¹ *
      ∑ x : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂), p x) = _
    rw [hsum]
    field_simp [ne_of_gt harea]
  have hp0 : 0 ≤ p (0, false) := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ p (0, true) := ENNReal.toReal_nonneg
  intro x
  change p x ≤ 2 * hmsosTilingWitnessAlpha β hR ν s
  rw [hsumAlpha]
  rcases x with ⟨x, b⟩
  cases b with
  | false => change p (x, false) ≤ _; rw [hconst false x]; linarith
  | true => change p (x, true) ≤ _; rw [hconst true x]; linarith

/-- The spatial sum of class witness indicators over a finite window is bounded by twice the
window size times the annealed class tail. -/
theorem hmsosTilingWitnessIndicatorAverage_le {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β : ℝ) (hR : 2 ≤ historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (s : ℝ) (hs : 1 ≤ s) :
    (∑ x ∈ A,
      (ν (hmsosTilingReconstructionWitnessEvent β hR x s)).toReal) ≤
      2 * (A.card : ℝ) * hmsosTilingWitnessAlpha β hR ν s := by
  calc
    _ ≤ ∑ x ∈ A, 2 * hmsosTilingWitnessAlpha β hR ν s := by
      apply Finset.sum_le_sum
      intro x hx
      exact hmsosTilingWitnessEvent_probability_le_twoAlpha
        ν hInv β hR s hs x
    _ = 2 * (A.card : ℝ) * hmsosTilingWitnessAlpha β hR ν s := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      ring

/-- The common locality error evaluated on a reference tiling class. Its witness indicator is
well defined because the event above is defined on the class. -/
def hmsosConditionalLocalityTilingError {n Θ₁ Θ₂ : ℕ+}
    (β c : ℝ) (hR : 2 ≤ historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) : ℝ :=
  (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) +
    ((A.filter fun x => q ∈
      hmsosTilingReconstructionWitnessEvent β hR x (c * historyRadius β * r)).card : ℝ)

/-- Averaging the tiling-class locality error gives the source's annealed bound. The finite
indicator sum is integrated on the class-valued reference law, and each event integral is its
probability (Proposition 6.16 [`prop:hmsos-conditional-locality`]). -/
theorem hmsosConditionalLocalityTilingError_integral_le {n Θ₁ Θ₂ : ℕ+}
    (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)) [IsProbabilityMeasure ν]
    (hInv : HmsosPeriodicTilingShiftInvariant ν)
    (β c : ℝ) (hR : 2 ≤ historyRadius β)
    (A : HmsosReferenceWindow n Θ₁ Θ₂) (r : ℕ)
    (hs : 1 ≤ c * historyRadius β * r) :
    (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂ν) ≤
      2 * (A.card : ℝ) *
        (Real.exp (-c * β * r / historyBudget β) +
          hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r)) := by
  classical
  let W : HmsosPeriodicTilingClass n Θ₁ Θ₂ → ℝ := fun q =>
    ((A.filter fun x => q ∈ hmsosTilingReconstructionWitnessEvent β hR x
      (c * historyRadius β * r)).card : ℝ)
  have hW_meas : Measurable W := by
    intro E hE
    exact MeasurableSpace.measurableSet_top
  have hcard (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) :
      W q = ∑ x ∈ A,
        (if q ∈ hmsosTilingReconstructionWitnessEvent β hR x
          (c * historyRadius β * r) then (1 : ℝ) else 0) := by
    unfold W
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    norm_cast
  have hW_integrable : Integrable W ν := by
    apply Integrable.mono' (integrable_const (A.card : ℝ))
    · exact hW_meas.aestronglyMeasurable
    · filter_upwards with q
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), hcard q]
      calc
        (∑ x ∈ A,
            (if q ∈ hmsosTilingReconstructionWitnessEvent β hR x
              (c * historyRadius β * r) then (1 : ℝ) else 0))
          ≤ ∑ x ∈ A, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro x hx
              split_ifs <;> norm_num
        _ = (A.card : ℝ) := by simp
  have hWI : (∫ q, W q ∂ν) =
      ∑ x ∈ A, (ν (hmsosTilingReconstructionWitnessEvent β hR x
        (c * historyRadius β * r))).toReal := by
    simp_rw [hcard]
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x hx
      change ∫ q,
          (hmsosTilingReconstructionWitnessEvent β hR x
            (c * historyRadius β * r)).indicator (fun _ => (1 : ℝ)) q ∂ν = _
      rw [MeasureTheory.integral_indicator_const (1 : ℝ)
        MeasurableSpace.measurableSet_top]
      simp [MeasureTheory.measureReal_def, smul_eq_mul]
    · intro x hx
      change Integrable
        ((hmsosTilingReconstructionWitnessEvent β hR x
          (c * historyRadius β * r)).indicator (fun _ => (1 : ℝ))) ν
      exact (integrable_const (1 : ℝ)).indicator MeasurableSpace.measurableSet_top
  have hsumIntegral :
      (∫ q, W q ∂ν) ≤
        2 * (A.card : ℝ) *
          hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r) := by
    rw [show (∫ q, W q ∂ν) =
      ∑ x ∈ A, (ν (hmsosTilingReconstructionWitnessEvent β hR x
        (c * historyRadius β * r))).toReal from hWI]
    exact hmsosTilingWitnessIndicatorAverage_le ν hInv β hR A
      (c * historyRadius β * r) hs
  have hprob : ν.real Set.univ = 1 := by
    rw [MeasureTheory.measureReal_def]
    simp
  have herror_eq :
      (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂ν) =
        (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) +
          ∫ q, W q ∂ν := by
    calc
      _ = ∫ q, ((A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) + W q) ∂ν := by
        apply integral_congr_ae
        filter_upwards with q
        rfl
      _ = ∫ q, (fun _ : HmsosPeriodicTilingClass n Θ₁ Θ₂ =>
          (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β)) q ∂ν +
            ∫ q, W q ∂ν := by
              exact integral_add (integrable_const _) hW_integrable
      _ = _ := by
        rw [integral_const, smul_eq_mul, hprob, one_mul]
  have hthin : 0 ≤ (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.exp_nonneg _)
  rw [herror_eq]
  nlinarith [hsumIntegral, hthin]

/-- A chosen absolute-height representative, used only to evaluate the marked gas over a tiling
class. The annealed measure itself is always on classes. -/
noncomputable def hmsosPeriodicTilingRepresentative {n Θ₁ Θ₂ : ℕ+}
    (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) : PeriodicFootprintReference n Θ₁ Θ₂ :=
  Quotient.out q

/-- Covariance magnitude of a family of bounded observables evaluated on each class's marked
gas. Observable families are indexed by the class so their domains use the chosen representative. -/
noncomputable def hmsosTilingCovarianceMagnitude {n Θ₁ Θ₂ : ℕ+}
    (β : ℝ) (hβ : hmsosConditionalLocalityBetaThreshold ≤ β)
    (q : HmsosPeriodicTilingClass n Θ₁ Θ₂)
    (F G : (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) →
      Finset (HmsosPeriodicMarkedDefect (hmsosPeriodicTilingRepresentative q)) → ℝ) : ℝ := by
  let φ := hmsosPeriodicTilingRepresentative q
  let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
    (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ hβ)
  exact |expectation π (fun X => F q X * G q X) -
    expectation π (F q) * expectation π (G q)|

/-- The two-copy bound before averaging, with the full reconstruction witness count
of Proposition 6.16 [`prop:hmsos-conditional-locality`]. -/
def hmsosConditionalLocalityError {n Θ₁ Θ₂ : ℕ+}
    (β c : ℝ) (hR : 2 ≤ historyRadius β) (A : HmsosReferenceWindow n Θ₁ Θ₂)
    (r : ℕ) (φ : PeriodicFootprintReference n Θ₁ Θ₂) : ℝ :=
  (A.card : ℝ) * Real.exp (-c * β * r / historyBudget β) +
    ((A.filter fun x => φ ∈ hmsosReconstructionWitnessEvent β hR x
      (c * historyRadius β * r)).card : ℝ)

/-- Proposition 6.16 [`prop:hmsos-conditional-locality`], in the 
compact positive-slope regime. Both laws retain complete marks and period data. -/
def HmsosConditionalLocalityStatement : Prop :=
  ∃ C c β₀ : ℝ, 0 < C ∧ 0 < c ∧ 0 < β₀ ∧
    ∃ hscales : ∀ β : ℝ, β₀ ≤ β →
      hmsosConditionalLocalityBetaThreshold ≤ β ∧ 2 ≤ historyRadius β,
    ∀ (K : Set (ℝ × ℝ)), CompactPositiveSlopes K →
      ∃ cstar : ℝ, 0 < cstar ∧ ∀ β : ℝ, ∀ hβ : β₀ ≤ β,
        ∃ n₀ : ℕ, ∀ n Θ₁ Θ₂ : ℕ+, n₀ ≤ (n : ℕ) →
          (((Θ₁ : ℕ) : ℝ) / (n : ℕ), ((Θ₂ : ℕ) : ℝ) / (n : ℕ)) ∈ K →
          ∀ (r : ℕ), (r : ℝ) ≤ cstar * (n : ℕ) →
          ∀ (A : HmsosReferenceWindow n Θ₁ Θ₂),
            let hR := (hscales β hβ).2
            (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
              (o : QuotientHexVertex (diagonalLattice n Θ₁ Θ₂)),
              (A : Set _) ⊆ hmsosReferenceBall o (r / 2) →
              let hs := hmsosConditionalLocalityWeightSummable_of_largeBeta
                β φ (hscales β hβ).1
              hmsosAllowedFamilyTV (hmsosPeriodicMarkedCompleteLaw_of_summable β φ hs)
                (hmsosPeriodicMarkedTruncatedLaw_of_summable β φ o r ⟨β, le_rfl, hs⟩)
                (hmsosPeriodicMarkedDefectView φ A) ≤
                  C * hmsosConditionalLocalityError β c hR A r φ) ∧
            (∀ (φ : PeriodicFootprintReference n Θ₁ Θ₂)
              (A' : HmsosReferenceWindow n Θ₁ Θ₂),
              (∀ x ∈ A, ∀ y ∈ A',
                (r : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y) →
              ∀ (F G : Finset (HmsosPeriodicMarkedDefect φ) → ℝ),
              ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
                (hmsosPeriodicMarkedDefectWindowTypes φ A) F →
              ObservableOn (G := hmsosPeriodicMarkedDefectCarrier φ)
                (hmsosPeriodicMarkedDefectWindowTypes φ A') G →
              ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
                (∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
                  |F X.1.1| ≤ M) →
                (∀ X : GasAllowedFamily (G := hmsosPeriodicMarkedDefectCarrier φ) Set.univ,
                  |G X.1.1| ≤ N) →
                let π := hmsosPeriodicMarkedCompleteLaw_of_summable β φ
                  (hmsosConditionalLocalityWeightSummable_of_largeBeta β φ (hscales β hβ).1)
                |expectation π (fun X => F X * G X) - expectation π F * expectation π G| ≤
                  C * M * N * hmsosConditionalLocalityError β c hR A r φ) ∧
            (∀ (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)),
              IsProbabilityMeasure ν → HmsosPeriodicTilingShiftInvariant ν →
              (∫ q, hmsosConditionalLocalityTilingError β c hR A r q ∂ν) ≤
                2 * (A.card : ℝ) * (Real.exp (-c * β * r / historyBudget β) +
                  hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r)))
            ∧ (∀ (ν : Measure (HmsosPeriodicTilingClass n Θ₁ Θ₂)),
              IsProbabilityMeasure ν → HmsosPeriodicTilingShiftInvariant ν →
              ∀ (A' : HmsosReferenceWindow n Θ₁ Θ₂),
              (∀ x ∈ A, ∀ y ∈ A',
                (r : ℕ∞) ≤ (honeycombTorus n Θ₁ Θ₂).edist x y) →
              ∀ (F G : (q : HmsosPeriodicTilingClass n Θ₁ Θ₂) →
                Finset (HmsosPeriodicMarkedDefect (hmsosPeriodicTilingRepresentative q)) → ℝ),
              (∀ q, ObservableOn
                (G := hmsosPeriodicMarkedDefectCarrier (hmsosPeriodicTilingRepresentative q))
                (hmsosPeriodicMarkedDefectWindowTypes
                  (hmsosPeriodicTilingRepresentative q) A) (F q)) →
              (∀ q, ObservableOn
                (G := hmsosPeriodicMarkedDefectCarrier (hmsosPeriodicTilingRepresentative q))
                (hmsosPeriodicMarkedDefectWindowTypes
                  (hmsosPeriodicTilingRepresentative q) A') (G q)) →
              ∀ M N : ℝ, 0 ≤ M → 0 ≤ N →
                (∀ q, ∀ X : GasAllowedFamily
                  (G := hmsosPeriodicMarkedDefectCarrier
                    (hmsosPeriodicTilingRepresentative q)) Set.univ,
                  |F q X.1.1| ≤ M) →
                (∀ q, ∀ X : GasAllowedFamily
                  (G := hmsosPeriodicMarkedDefectCarrier
                    (hmsosPeriodicTilingRepresentative q)) Set.univ,
                  |G q X.1.1| ≤ N) →
              (∫ q, hmsosTilingCovarianceMagnitude β (hscales β hβ).1 q F G ∂ν) ≤
                2 * C * M * N * (A.card : ℝ) *
                  (Real.exp (-c * β * r / historyBudget β) +
                    hmsosTilingWitnessAlpha β hR ν (c * historyRadius β * r)))

end
end TiltedIsing.Impl.Transfer
end

/-!
## Statement for HmsosConditionalLocalityStatement

The verbatim Lean statement is the definition above.

* Large β, the absolute constants, and the torus range are the leading quantifiers through
 r ≤ cstar * n. The scale proofs are chosen at the temperature threshold.
* eq. (6.20) [`eq:conditional-locality-witness`] is the first conjunct. Its observation window lies in the half-ball, and
 hmsosConditionalLocalityError is the thin term plus the full witness indicators.
* eq. (6.21) [`eq:conditional-covariance-witness`] is the second conjunct. ObservableOn imposes dependence only on each marked
 window, the pointwise inequalities supply the uniform bounds, and separation uses graph distance.
* Proposition 6.16 [`prop:hmsos-conditional-locality`] is the third conjunct. The scalar bound averages the common nonnegative error
 used in both preceding conjuncts. The factor two permits the two triangle colors, and the
 source constant absorbs it.
* Proposition 6.16 [`prop:hmsos-conditional-locality`] is the fourth conjunct, the same averaged error bound multiplied by the
 observable bounds for the covariance.
-/
