-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PositionPlaneSizeStep
public import TiltedIsing.Impl.RG.ReferencePlanarTaylorJetMass
import Mathlib.Tactic

/-! # The plane Taylor trim of a contact atom vanishes

A prescribed local contact is stored as a Dirac mass at the coincident
position. Every non-trivial branch of the plane Taylor trim carries a
displacement factor that vanishes at the coincident position, so the
trim of a contact atom is zero. Consequently, in the carried plane rows,
a relevant incoming label that is a contact atom costs nothing; only
the irrelevant labels are carried, with the contraction `3/5`. -/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- A Taylor segment measure vanishes when its displacement factor
vanishes on the incoming variation. -/
theorem referencePlanar_p115_taylorJetMeasure_eq_zero_of_lintegral
    {X E : Type*} [MeasurableSpace X] [MeasurableSpace E] [SMul ℝ E] [MeasurableSMul₂ ℝ E]
    (k : ℕ) (μ : VectorMeasure X ℂ) [IsFiniteMeasure μ.variation]
    (u : X → E) (hu : Measurable u) (m : X → ℝ) (hm : Measurable m)
    (h0 : ∫⁻ x, ‖m x‖ₑ ∂μ.variation = 0) :
    referencePlanar_p115_taylorJetMeasure k μ u m = 0 := by
  have h := referencePlanar_p115_taylorJetMeasure_weightedVariation_le k μ u hu m hm
    (fun _ => (1 : ℝ≥0∞)) measurable_const (fun _ _ _ => le_rfl)
  simp only [mul_one, h0, lintegral_const, one_mul, nonpos_iff_eq_zero] at h
  rw [← VectorMeasure.variation_eq_zero]
  exact Measure.measure_univ_eq_zero.mp h

private theorem dirac_lintegral_enorm_eq_zero {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x₀ : X) (c : ℂ) (m : X → ℝ) (hm₀ : m x₀ = 0) :
    ∫⁻ x, ‖m x‖ₑ ∂(VectorMeasure.dirac x₀ c).variation = 0 := by
  rw [VectorMeasure.variation_dirac, lintegral_smul_measure, lintegral_dirac, hm₀]
  simp

private theorem map_dirac' {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (r : X → Y) (hr : Measurable r) (x : X) (c : ℂ) :
    (VectorMeasure.dirac x c).map r = VectorMeasure.dirac (r x) c := by
  ext s hs
  rw [VectorMeasure.map_apply _ hr hs]
  by_cases h : r x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem (hr hs) h, VectorMeasure.dirac_apply_of_mem hs h]
  · rw [VectorMeasure.dirac_apply_of_notMem h,
      VectorMeasure.dirac_apply_of_notMem (show x ∉ r ⁻¹' s from h)]

private theorem reanchor_zero {I : Type*} (j : I) :
    referenceUV_reanchor j (0 : I → ℝ × ℝ) = 0 := by
  funext i; simp [referenceUV_reanchor]

private instance dirac_variation_finite {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (x₀ : X) (c : ℂ) :
    IsFiniteMeasure (VectorMeasure.dirac x₀ c).variation := by
  rw [VectorMeasure.variation_dirac]
  exact ⟨by simp⟩

/-- The first-order plane Taylor row of a contact atom vanishes. -/
theorem nativePositionFirstTaylorRow_dirac_eq_zero {f m : ℕ} (pin : Fin f ⊕ Fin m)
    (c : ℂ) (i : Fin f × Fin 2) :
    nativePositionFirstTaylorRow (referenceUV_reanchor pin) (VectorMeasure.dirac 0 c) i = 0 := by
  unfold nativePositionFirstTaylorRow
  apply referencePlanar_p115_taylorJetMeasure_eq_zero_of_lintegral _ _ _
    (referenceUV_reanchor_measurable _)
  · obtain ⟨i, k⟩ := i
    fin_cases k <;> simp <;> fun_prop
  · apply dirac_lintegral_enorm_eq_zero
    obtain ⟨_, k⟩ := i
    fin_cases k <;> simp [reanchor_zero]

/-- The quadratic plane Taylor row of a contact atom vanishes when its
moment vanishes at zero displacement. -/
theorem nativePositionQuadraticTaylorRowP_dirac_eq_zero (power : ℕ) (moment : ℝ × ℝ → ℝ)
    (hmeas : Measurable moment) (h0 : moment 0 = 0) (c : ℂ) :
    nativePositionQuadraticTaylorRow
      (VectorMeasure.mapGm (referenceUV_reanchor (.inl 0)))
      (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1)) power moment
      (VectorMeasure.dirac 0 c) = 0 := by
  unfold nativePositionQuadraticTaylorRow
  rw [VectorMeasure.mapGm_apply, map_dirac' _ (referenceUV_reanchor_measurable _), reanchor_zero]
  have h := referencePlanar_p115_taylorJetMeasure_eq_zero_of_lintegral power
    (VectorMeasure.dirac (0 : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) c) (fun x => x (.inl 1))
    (measurable_pi_apply _) (fun x => moment (x (.inl 1))) (hmeas.comp (measurable_pi_apply _))
    (dirac_lintegral_enorm_eq_zero _ c _ (by simpa using h0))
  rw [h]
  exact VectorMeasure.map_zero _

/-- **The plane Taylor trim of a contact atom vanishes.** Every branch of
a non-trivial plane trim (quadratic, slope, quartic, marked bilinear) of
a Dirac mass at the coincident position is zero: its displacement factor
vanishes there. -/
theorem nativePositionTrim_measure_dirac_eq_zero {f m : ℕ} {dirs : Fin f → List (Fin 2)}
    (trim : NativePositionTrim f m dirs) (hRel : ¬ 3 ≤ f/2 + (ordinaryJetOrder dirs + m))
    (c : ℂ) (b : trim.Branch) :
    trim.measure nativePositionTrimGeometryP (VectorMeasure.dirac 0 c) b = 0 := by
  cases trim with
  | keep h => exact (hRel h).elim
  | quadratic hf hm _ =>
    subst f m
    obtain ⟨k₁, k₂⟩ := b
    exact nativePositionQuadraticTaylorRowP_dirac_eq_zero 1
      (fun v => nativePositionQuadraticComponent v k₁ * nativePositionQuadraticComponent v k₂)
      (by fin_cases k₁ <;> fin_cases k₂ <;> simp [nativePositionQuadraticComponent] <;> fun_prop)
      (by fin_cases k₁ <;> simp [nativePositionQuadraticComponent]) c
  | slope hf hm _ =>
    subst f m
    exact nativePositionQuadraticTaylorRowP_dirac_eq_zero 0
      (fun v => nativePositionQuadraticComponent v b)
      (by fin_cases b <;> simp [nativePositionQuadraticComponent] <;> fun_prop)
      (by fin_cases b <;> simp [nativePositionQuadraticComponent]) c
  | quartic hf hm _ =>
    exact nativePositionFirstTaylorRow_dirac_eq_zero _ c b
  | marked hf hm _ =>
    exact nativePositionFirstTaylorRow_dirac_eq_zero _ c b

theorem vectorMeasure_smul_dirac {X : Type*} [MeasurableSpace X] (x : X) (r c : ℂ) :
    r • VectorMeasure.dirac x c = VectorMeasure.dirac x (r * c) := by
  ext s hs
  rw [smul_apply]
  by_cases h : x ∈ s
  · rw [VectorMeasure.dirac_apply_of_mem hs h, VectorMeasure.dirac_apply_of_mem hs h, smul_eq_mul]
  · rw [VectorMeasure.dirac_apply_of_notMem h, VectorMeasure.dirac_apply_of_notMem h, smul_zero]

section Shell

variable {I C : Fin 2 → Type*} (labels : NativePositionWordLabels I)
variable (contacts : NativePositionWordLabels C)

/-- **Carried plane rows with contact atoms.** When every relevant incoming
label of the sector is a contact atom, the carried rows cost only the
irrelevant incoming mass, contracted by `3/5`. -/
theorem nativePositionShellRowsP_carry_mass_le_of_atoms
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ) (κ ρ : ℝ) (hκ : 0 < κ) (hρ : 0 ≤ ρ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2)
    (hAtom : ∀ l, ¬ NativePositionIrrelevantLabel labels m l →
      ∃ c, U m l = VectorMeasure.dirac 0 c) :
    let R := ((2 : ℝ)^j)⁻¹
    let new := nativePositionShellWordLabels labels contacts
    let rows := nativePositionShellRowsP labels contacts D g j U a
    let d := if m = 0 then (1 : ℂ) else (nativeDivisor D g j)⁻¹
    let ζ := if m = 0 then (packet7C3NativeOrdinaryHistory D g).normalization j else (1 : ℂ)
    ‖ζ⁻¹ * d‖ ≤ 17/16 → (∀ l, IsFiniteMeasure (U m l).variation) →
    (∑' i : I m, ∑' b, nativePositionPlaneLabelMass κ ρ (R/2)
        (new.directions m (.carry i b)) (rows m (.carry i b))) ≤
      (3/5 : ℝ≥0∞) * nativePositionPlaneIrrelevantMass labels κ ρ R m U := by
  intro R new rows d ζ hDiv hU
  have hR : 0 < R := by positivity
  unfold nativePositionPlaneIrrelevantMass
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro i
  by_cases hIrr : NativePositionIrrelevantLabel labels m i
  · have h := nativePositionPlaneTrim_mass_le (nativePositionCarryTrim labels i)
      (labels.positive m i) (labels.even m i) κ ρ R hκ hρ hR d ζ hDiv (U m i) (hU i)
    have hc : 3 ≤ labels.degree m i / 2 + (ordinaryJetOrder (labels.directions m i) + m.val) :=
      hIrr
    simp only [hc, ↓reduceIte] at h
    simp only [hIrr, ↓reduceIte]
    exact h
  · obtain ⟨c, hc⟩ := hAtom i hIrr
    have hZero (b : (nativePositionCarryTrim labels i).Branch) :
        nativePositionPlaneLabelMass κ ρ (R/2) (new.directions m (.carry i b))
          (rows m (.carry i b)) = 0 := by
      have hRow : rows m (.carry i b) = 0 := by
        change ζ⁻¹ ^ (labels.degree m i / 2) •
          (nativePositionCarryTrim labels i).measure nativePositionTrimGeometryP
            (d ^ (labels.degree m i / 2) • U m i) b = 0
        rw [hc, vectorMeasure_smul_dirac,
          nativePositionTrim_measure_dirac_eq_zero _ hIrr, smul_zero]
      rw [hRow]
      simp [nativePositionPlaneLabelMass]
    simp only [hZero, tsum_zero, hIrr, ↓reduceIte, mul_zero, le_refl]

/-- After one plane shell, every relevant row is a contact atom: carried
and Wick rows are irrelevant, and contacts are stored as atoms. -/
theorem nativePositionShellRowsP_relevant_atom
    (D : AdaptedInfraredCutoffData) (g : ℂ) (j : ℕ)
    (U : NativePositionWords labels) (a : ∀ m, C m → ℂ) (m : Fin 2)
    (l : NativePositionShellLabel labels (C := C) m)
    (hl : ¬ NativePositionIrrelevantLabel (nativePositionShellWordLabels labels contacts) m l) :
    ∃ c, nativePositionShellRowsP labels contacts D g j U a m l = VectorMeasure.dirac 0 c := by
  cases l with
  | carry i b => exact (hl ((nativePositionCarryTrim labels i).irrelevant b)).elim
  | wick r p K hK b =>
    exact (hl ((K.trim (fun i => labels.directions _ (p i))
      (nativePositionSourceDegree_le m)).irrelevant b)).elim
  | contact c => exact ⟨a m c, rfl⟩

end Shell

end TiltedIsing.Impl.Reference.Packet7R1
