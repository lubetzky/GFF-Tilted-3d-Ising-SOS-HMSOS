-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusIntegratedReadout
public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Pinning and polarization of the ordered scalar coefficient -/

public section

open Classical MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

private theorem selected_emptyProbes_eq {r m : ℕ} (L : ℝ)
    (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin m → Bool)
    (s : {s // s ∈ referenceUV_bareSelections r m 0}) (j : Fin m) :
    referenceUV_bareSelectedCoefficient_withProbes L v χ
      (∅ : Finset (Fin (2*0))) (fun _ _ => 0) s (Sum.inr j) =
      referenceUV_bareSelectedCoefficient L v χ s (Sum.inr j) := by
  dsimp only [referenceUV_bareSelectedCoefficient_withProbes,
    referenceUV_bareSelectedCoefficient]
  congr 1
  funext x i
  exact (Fin.cast (Finset.mem_filter.mp s.property).2.2 i).elim0

private theorem pair_weighted_sum_unscaled {X Y S : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype S] (μ : VectorMeasure X ℂ) (f : S → X → ℂ)
    (hlog : ∀ i, μ.Integrable (f i)) (π : X → Y) (hπ : Measurable π)
    (ψ : Y → ℝ) (hψ : Measurable ψ) (hb : ∀ z, ‖ψ z‖ ≤ 1) :
    (∫ᵛ z, ψ z ∂•(∑ i : S,
      (μ.withDensity (f i) (ContinuousLinearMap.mul ℝ ℂ)).map π)) =
      ∑ i : S, ∫ᵛ x, ψ (π x) • f i x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  let ν (i : S) := (μ.withDensity (f i) (ContinuousLinearMap.mul ℝ ℂ)).map π
  have hI (i : S) : (ν i).Integrable ψ := by
    have : IsFiniteMeasure (μ.withDensity (f i) (ContinuousLinearMap.mul ℝ ℂ)).variation :=
      referenceUV_withComplexDensity_finiteVariation μ (f i) (hlog i)
    exact (integrable_const (1 : ℝ)).mono' hψ.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  change (∫ᵛ z, ψ z ∂•(∑ i : S, ν i)) = _
  exact (VectorMeasure.integral_finsetSum_vectorMeasure (fun i _ => hI i)).trans
    (Finset.sum_congr rfl fun i _ =>
      referenceUV_integral_weightedPushforward μ (f i) (hlog i) π hπ ψ hψ 1 hb)

private theorem pair_sum_integral {X S : Type*} [MeasurableSpace X] [Fintype S]
    (μ : VectorMeasure X ℂ) (f : S → X → ℂ) (g : X → ℝ)
    (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) (hf : ∀ i, μ.Integrable (f i)) :
    (∑ i : S, ∫ᵛ x, g x • f i x ∂[ContinuousLinearMap.mul ℝ ℂ; μ]) =
      ∫ᵛ x, g x • ∑ i : S, f i x ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  have hg' : AEStronglyMeasurable g μ.variation := hg.aestronglyMeasurable
  have hb' : ∀ᵐ x ∂μ.variation, ‖g x‖ ≤ (1 : ℝ) := Filter.Eventually.of_forall hb
  have hmeas (i : S) : μ.Integrable (fun x => g x • f i x) :=
    Integrable.bdd_smul (φ := g) (hf i) 1 hg' hb'
  simp only [Finset.smul_sum]
  exact (VectorMeasure.integral_finsetSum Finset.univ (fun i _ => hmeas i)).symm

private theorem pair_weighted_sum {X Y S : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [Fintype S] (μ : VectorMeasure X ℂ) (f : S → X → ℂ)
    (hlog : ∀ i, μ.Integrable (f i)) (π : X → Y) (hπ : Measurable π)
    (ψ : Y → ℝ) (hψ : Measurable ψ) (hb : ∀ z, ‖ψ z‖ ≤ 1) (c : ℝ) :
    (∫ᵛ z, ψ z ∂•(c • ∑ i : S,
      (μ.withDensity (f i) (ContinuousLinearMap.mul ℝ ℂ)).map π)) =
      (c : ℂ) * ∫ᵛ x, ψ (π x) • ∑ i : S, f i x
        ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  rw [VectorMeasure.integral_smul_vectorMeasure,
    pair_weighted_sum_unscaled μ f hlog π hπ ψ hψ hb]
  refine (congrArg (c • ·) (pair_sum_integral μ f (ψ ∘ π) (hψ.comp hπ)
    (fun x => hb (π x)) hlog)).trans ?_
  exact Complex.real_smul

/-- The actual ordered source-only measure pairs the complete scalar
position cumulant against the pinned potential product. Its interaction
and source factorials are those of the ordinary coefficient. -/
theorem referenceDensityOrderedMeasure_pair_eq_pinnedSum
    {r m : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin m)
    (ψ : ((Fin 0 ⊕ Fin m) → ℝ × ℝ) → ℝ) (hψ : Measurable ψ)
    (hb : ∀ z, ‖ψ z‖ ≤ 1) :
    let s : ReferenceUVBarePositions r m → (Fin 0 ⊕ Fin m) → ℝ × ℝ :=
      fun x => Sum.elim Fin.elim0 (fun i => x (referenceUV_bareSource i))
    let μ := referenceUV_barePinnedMeasure L v (referenceUV_bareSource j)
    (∫ᵛ z, ψ z ∂•(referenceUV_torusOrderedCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (Sum.inr j))) =
      (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) *
        ∫ᵛ x, ψ (referenceUV_reanchor (Sum.inr j) (s x)) •
          ∑ a : {s // s ∈ referenceUV_bareSelections r m 0},
            (referenceUV_bareSelectedCoefficient L v χ a (Sum.inr j)).logDensity L hL M h n x
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro site μ
  let S := {s // s ∈ referenceUV_bareSelections r m 0}
  let a (s : S) := referenceUV_bareSelectedCoefficient L v χ s
    (Sum.inr j : Fin 0 ⊕ Fin m)
  let f (s : S) := (a s).logDensity L hL M h n
  let ρ (s : S) := (a s).anchoredLog L hL M h n (Sum.inr j)
  let π := referenceUV_reanchor (Sum.inr j) ∘ site
  have hπ : Measurable π := by
    apply (referenceUV_reanchor_measurable _).comp
    apply Measurable.of_eval
    intro i
    cases i with
    | inl j => exact j.elim0
    | inr j => exact measurable_pi_apply _
  have ha (s : S) : (a s).measure = μ := rfl
  have hp (s : S) : referenceUV_reanchor (Sum.inr j) ∘ (a s).positions = π := by
    congr 1
    funext x i
    cases i with
    | inl i => exact i.elim0
    | inr i => rfl
  have hlog (s : S) : μ.Integrable (f s) := by
    rw [← ha s]
    exact referenceUV_bareSelectedCoefficient_log_integrable L hL v hv χ s
      (Sum.inr j : Fin 0 ⊕ Fin m) M h n
  have hρ (s : S) : ρ s = (μ.withDensity (f s) (ContinuousLinearMap.mul ℝ ℂ)).map π := by
    unfold ρ ReferenceUVSelectedCoefficient.anchoredLog
    rw [ha s, hp s]
  let c : ℝ := ((r.factorial : ℝ) * (m.factorial : ℝ))⁻¹
  have hc : (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) = (c : ℂ) := by
    simp [c]
  have hfilter : (Finset.univ.filter (fun s : S =>
      referenceUV_bareRetainedWord χ s = (Fin.elim0 : Fin 0 → Bool × Bool))) = Finset.univ := by
    ext s
    simp [Subsingleton.elim (referenceUV_bareRetainedWord χ s) Fin.elim0]
  rw [referenceUV_torusOrderedCoefficient, referenceUV_anchoredCoefficient, hfilter, hc]
  change (∫ᵛ z, ψ z ∂•(c • ∑ s : S, ρ s)) = _
  simp only [hρ]
  exact pair_weighted_sum μ f hlog π hπ ψ hψ hb c

/-- With all legs contracted, the complete readout is the sum of the
same selected logarithms as the ordered measure. -/
theorem referenceDensityBareFourierCumulant_eq_selectedLogs
    {r m : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin m)
    (x : ReferenceUVBarePositions r m) :
    referenceUV_bareFourierCumulantCoord L hL χ M h n
        (∅ : Finset (Fin (2*0))) (fun _ _ => 0) x =
      ∑ s : {s // s ∈ referenceUV_bareSelections r m 0},
        (referenceUV_bareSelectedCoefficient L v χ s (Sum.inr j)).logDensity L hL M h n x := by
  unfold referenceUV_bareFourierCumulantCoord
  rw [referenceUV_bareFourierCumulant_coord_eq_selectedLogs L hL v χ M h n
    (∅ : Finset (Fin (2*0))) (fun _ _ => 0) (Sum.inr j)]
  exact Finset.sum_congr rfl fun s _ => congrArg
    (fun a => a.logDensity L hL M h n x) (selected_emptyProbes_eq L v χ s j)

/-- The all-contracted scalar readout is unchanged by translating the
entire bare configuration. Every covariance uses a position difference. -/
theorem referenceDensityBareFourierCumulant_translate
    {r m : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin m)
    (x : ReferenceUVBarePositions r m) (t : ℝ × ℝ) :
    referenceUV_bareFourierCumulantCoord L hL χ M h n
        (∅ : Finset (Fin (2*0))) (fun _ _ => 0) (fun i => x i + t) =
      referenceUV_bareFourierCumulantCoord L hL χ M h n
        (∅ : Finset (Fin (2*0))) (fun _ _ => 0) x := by
  rw [referenceDensityBareFourierCumulant_eq_selectedLogs L hL 0 χ M h n j,
    referenceDensityBareFourierCumulant_eq_selectedLogs L hL 0 χ M h n j]
  apply Finset.sum_congr rfl
  intro s _
  let a := referenceUV_bareSelectedCoefficient L (0 : ReferenceUVSquareTorus L → ℂ)
    χ s (Sum.inr j)
  have hC : referenceUV_torusOccurrenceCovariance L hL M h n
      a.blackChirality a.whiteChirality (a.blackPosition (fun i => x i + t))
        (a.whitePosition (fun i => x i + t)) =
      referenceUV_torusOccurrenceCovariance L hL M h n
      a.blackChirality a.whiteChirality (a.blackPosition x) (a.whitePosition x) := by
    ext b w
    have hb : a.blackPosition (fun i => x i + t) b = a.blackPosition x b + t := rfl
    have hw : a.whitePosition (fun i => x i + t) w = a.whitePosition x w + t := rfl
    simp only [referenceUV_torusOccurrenceCovariance, Matrix.of_apply, hb, hw,
      add_sub_add_right_eq_sub]
  change a.logDensity L hL M h n (fun i => x i + t) = a.logDensity L hL M h n x
  unfold ReferenceUVSelectedCoefficient.logDensity
  dsimp only
  rw [hC]
  rfl

/-- The ordered measure pairs the actual all-contracted Fourier cumulant
at the same pinned coordinates. -/
theorem referenceDensityOrderedMeasure_pair_eq_pinnedCumulant
    {r m : ℕ} [Nonempty (Fin (r+m))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin m → Bool) (M : ℕ) (h : ℤ) (n : ℕ) (j : Fin m)
    (ψ : ((Fin 0 ⊕ Fin m) → ℝ × ℝ) → ℝ) (hψ : Measurable ψ)
    (hb : ∀ z, ‖ψ z‖ ≤ 1) :
    let s : ReferenceUVBarePositions r m → (Fin 0 ⊕ Fin m) → ℝ × ℝ :=
      fun x => Sum.elim Fin.elim0 (fun i => x (referenceUV_bareSource i))
    let D := referenceUV_bareFourierCumulantCoord L hL χ M h n
      (∅ : Finset (Fin (2*0))) (fun _ _ => 0)
    let μ := referenceUV_barePinnedMeasure L v (referenceUV_bareSource j)
    (∫ᵛ z, ψ z ∂•(referenceUV_torusOrderedCoefficient (r := r) L hL v χ
      (Fin.elim0 : Fin 0 → Bool × Bool) M h n (Sum.inr j))) =
      (((r.factorial : ℂ) * (m.factorial : ℂ))⁻¹) *
        ∫ᵛ x, ψ (referenceUV_reanchor (Sum.inr j) (s x)) • D x
          ∂[ContinuousLinearMap.mul ℝ ℂ; μ] := by
  intro site D μ
  have hD (x : ReferenceUVBarePositions r m) :=
    referenceDensityBareFourierCumulant_eq_selectedLogs L hL v χ M h n j x
  dsimp only [D]
  simp_rw [hD]
  exact referenceDensityOrderedMeasure_pair_eq_pinnedSum L hL v hv χ M h n j ψ hψ hb

end TiltedIsing.Impl.RG
