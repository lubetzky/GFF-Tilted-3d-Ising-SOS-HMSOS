-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgCanonicalWindowAffinity
public import TiltedIsing.Impl.RG.CoefficientRgCanonicalMixingSeparation
import TiltedIsing.Impl.Transfer.HmsosPhysicalLocalLimitRealizationTransport
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Tactic

/-! # Finite-window affinity determines the common canonical mixing law -/

public section

namespace TiltedIsing.Impl.RG

open Lozenge Transfer MeasureTheory
open scoped Classical ENNReal symmDiff

/-- Approximate one measurable matching event under a finite measure by
an exact event on a finite window of orientation labels
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgOrientationWindow_approximateEvent
    (μ : Measure PlaneHoneycombMatching) [IsFiniteMeasure μ]
    {E : Set PlaneHoneycombMatching} (hE : MeasurableSet E)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ (S : Finset HexVertex) (B : Set (S → Fin 3)),
      μ (((fun M : PlaneHoneycombMatching => S.restrict M.val) ⁻¹' B) ∆ E) < ε := by
  have hraw := hmsosRawMatchingObservation_isClosedEmbedding
  letI : CompactSpace PlaneHoneycombMatching := ⟨hraw.isEmbedding.isCompact_iff.mpr (by
    rw [Set.image_univ]
    exact hraw.isClosed_range.isCompact)⟩
  let o (M : PlaneHoneycombMatching) : HexVertex → Fin 3 := M.val
  have ho := (show Continuous o from continuous_subtype_val).isClosedEmbedding
    (show Function.Injective o from Subtype.val_injective)
  let ν := μ.map o
  have hE' : MeasurableSet (o '' E) := ho.measurableEmbedding.measurableSet_image.mpr hE
  have hcover : ∃ D : Set (Set (HexVertex → Fin 3)),
      D.Countable ∧ D ⊆ measurableCylinders (fun _ : HexVertex => Fin 3) ∧ ν (⋃₀ D)ᶜ = 0 := by
    refine ⟨{Set.univ}, Set.countable_singleton _, ?_, by simp⟩
    simpa using univ_mem_measurableCylinders (fun _ : HexVertex => Fin 3)
  obtain ⟨C, hC, hsmall⟩ :=
    exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν)
      isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hE' hε
  obtain ⟨S, B, hB, rfl⟩ := (mem_measurableCylinders C).mp hC
  change (μ.map o) ((S.restrict ⁻¹' B) ∆ (o '' E)) < ε at hsmall
  rw [Measure.map_apply ho.continuous.measurable
    (((Finset.measurable_restrict S) hB).symmDiff hE'),
    Set.preimage_symmDiff, ho.injective.preimage_image] at hsmall
  exact ⟨S, B, hsmall⟩

/-- Project the affinity of all orientation patterns in a window onto
the two outcomes of an event supported by that window
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgWindowAffinity_le_binary
    (μ ν : Measure PlaneHoneycombMatching) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S : Finset HexVertex) (B : Set (S → Fin 3)) :
    let r (M : PlaneHoneycombMatching) := S.restrict M.val
    let E := r ⁻¹' B
    (∑ a : S → Fin 3, Real.sqrt (μ.real (r ⁻¹' {a}) * ν.real (r ⁻¹' {a}))) ≤
      Real.sqrt (μ.real E * ν.real E) + Real.sqrt (μ.real Eᶜ * ν.real Eᶜ) := by
  classical
  intro r E
  let q (a : S → Fin 3) : Bool := decide (a ∈ B)
  have hr : Measurable r :=
    (Finset.measurable_restrict S).comp measurable_subtype_coe
  have hfiber (b : Bool) (d : DecidablePred fun a => q a = b) :
      (↑(@Finset.filter _ (fun a => q a = b) d Finset.univ) : Set (S → Fin 3)) =
        if b then B else Bᶜ := by
    ext a
    cases b <;> simp [q]
  have hsum (σ : Measure PlaneHoneycombMatching) [IsFiniteMeasure σ] (b : Bool)
      (d : DecidablePred fun a => q a = b) :
      (∑ a ∈ @Finset.filter _ (fun a => q a = b) d Finset.univ, σ.real (r ⁻¹' {a})) =
        if b then σ.real E else σ.real Eᶜ := by
    rw [sum_measureReal_preimage_singleton _ (fun a _ => hr (measurableSet_singleton a)), hfiber]
    cases b <;> rfl
  have h := coefficientRgAffinity_le_fiberSums q
    (fun a => μ.real (r ⁻¹' {a})) (fun a => ν.real (r ⁻¹' {a}))
    (fun _ => ENNReal.toReal_nonneg) (fun _ => ENNReal.toReal_nonneg)
  refine h.trans_eq ?_
  rw [Fintype.sum_bool, hsum μ true _, hsum ν true _, hsum μ false _, hsum ν false _]
  rfl

/-- A positive common affinity lower bound on every finite orientation
window forces equality of two stationary mixing matching laws
(the proof of Lemma 5.43 [`lem:pressure-equal-density`]). -/
theorem coefficientRgCanonicalMixingLaw_eq_of_windowAffinity
    (L R : StationaryErgodicLozengeLaw)
    (hL : HmsosMixingLozengeLaw L) (hR : HmsosMixingLozengeLaw R)
    {c : ℝ} (hc : 0 < c)
    (hwindow : ∀ S : Finset HexVertex, c ≤ ∑ a : S → Fin 3, Real.sqrt
      (L.measure.real {M | ∀ v : S, M.val v.1 = a v} *
       R.measure.real {M | ∀ v : S, M.val v.1 = a v})) :
    L = R := by
  letI : IsProbabilityMeasure L.measure := L.probability
  letI : IsProbabilityMeasure R.measure := R.probability
  suffices heq : L.measure = R.measure by
    cases L
    cases R
    cases heq
    rfl
  by_contra hne
  obtain ⟨E, hE, hLE, hRE⟩ := coefficientRgCanonicalMixing_separatingEvent_of_ne L R hL hR hne
  let ε : ℝ := (c / 4) ^ 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨S, B, happrox⟩ := coefficientRgOrientationWindow_approximateEvent
    (L.measure + R.measure) hE (ENNReal.ofReal_pos.mpr hε)
  let r (M : PlaneHoneycombMatching) := S.restrict M.val
  let A := r ⁻¹' B
  have hA : MeasurableSet A := by
    apply ((Finset.measurable_restrict S).comp measurable_subtype_coe)
    exact (Set.to_countable B).measurableSet
  change (L.measure + R.measure) (A ∆ E) < ENNReal.ofReal ε at happrox
  have hLa : L.measure Aᶜ < ENNReal.ofReal ε := by
    rw [measure_compl hA (measure_ne_top _ _), measure_univ, ← hLE]
    rw [symmDiff_comm] at happrox
    exact (le_measure_symmDiff (μ := L.measure)).trans_lt
      ((Measure.le_add_right le_rfl _).trans_lt happrox)
  have hRa : R.measure A < ENNReal.ofReal ε := by
    have h := le_measure_symmDiff (μ := R.measure) (s₁ := A) (s₂ := E)
    rw [hRE, tsub_zero] at h
    exact h.trans_lt ((Measure.le_add_left le_rfl _).trans_lt happrox)
  have hLreal : L.measure.real Aᶜ < ε :=
    ENNReal.toReal_lt_of_lt_ofReal hLa
  have hRreal : R.measure.real A < ε :=
    ENNReal.toReal_lt_of_lt_ofReal hRa
  have hprob (σ : Measure PlaneHoneycombMatching) [IsProbabilityMeasure σ] (x : Set PlaneHoneycombMatching) :
      σ.real x ≤ 1 := by simpa using (measureReal_mono (μ := σ) (Set.subset_univ x))
  have hsmall : Real.sqrt (L.measure.real A * R.measure.real A) +
      Real.sqrt (L.measure.real Aᶜ * R.measure.real Aᶜ) < c := by
    have h₁ := Real.sqrt_lt_sqrt (by positivity : 0 ≤ L.measure.real A * R.measure.real A)
      ((mul_le_of_le_one_left (measureReal_nonneg : 0 ≤ R.measure.real A)
        (hprob L.measure A)).trans_lt hRreal)
    have h₂ := Real.sqrt_lt_sqrt (by positivity : 0 ≤ L.measure.real Aᶜ * R.measure.real Aᶜ)
      ((mul_le_of_le_one_right (measureReal_nonneg : 0 ≤ L.measure.real Aᶜ)
        (hprob R.measure Aᶜ)).trans_lt hLreal)
    have hroot : Real.sqrt ε = c / 4 := Real.sqrt_sq (by positivity)
    rw [hroot] at h₁ h₂
    linarith
  have hwindow' := hwindow S
  have hset (a : S → Fin 3) : {M : PlaneHoneycombMatching | ∀ v : S, M.val v.1 = a v} =
      r ⁻¹' {a} := by ext M; simp [r, Finset.restrict, funext_iff]
  simp only [hset] at hwindow'
  exact (not_lt_of_ge (hwindow'.trans (coefficientRgWindowAffinity_le_binary L.measure R.measure S B))) hsmall

/-! ## Statement

Orientation observations are the exact finite-window restrictions of
the plane matching. Approximation uses the same finite cylinder set
under both measures. A distinguishing event for unequal mixing laws
has probability one under the first and zero under the second.
The binary affinity can then be made smaller than the common
finite-window lower bound. Thus those two laws must coincide.
-/

end TiltedIsing.Impl.RG
