-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientMeasures
import TiltedIsing.Impl.RG.ReferenceUVKernelTestPairing
import Mathlib.Tactic

/-! # Independent product probes for a retained selection

The formal logarithmic coefficient for a given selected word
is multilinear in each retained probe. Source test values are scalar
and multiply the coefficient, including when their sites coincide.
-/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators

namespace TiltedIsing.Impl.RG

open Grassmann

/-- Rescale the retained probe at each occurrence by a position test. -/
@[expose] def ReferenceUVSelectedCoefficient.scaleRetainedProbes
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V)
    (φ : X → Fin a.retainedSlots → ℂ) : ReferenceUVSelectedCoefficient X G I V :=
  { a with retainedProbes := fun x i => φ x i • a.retainedProbes x i }

private theorem markedDensity_scaleProbes
    {V : Type*} [Fintype V] [LinearOrder V] {m q d t : ℕ}
    (a : GaussianOccurrenceFamily V (q + q + t))
    (b w : Fin q → Fin m) (e : Fin t → GeneratorSpace d) (φ : Fin t → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (u : Finset (Fin (2 * d)))
    (S : Finset (ForestPair V)) (H : ContractionHistory q S.toList.length) :
    referenceUV_markedDensity a b w (fun i => φ i • e i) C u S H =
      (∏ i, φ i) * referenceUV_markedDensity a b w e C u S H := by
  have he :
      ExteriorAlgebra.ιMulti ℂ t (fun i => φ i • e i) =
        (∏ i, φ i) • ExteriorAlgebra.ιMulti ℂ t e :=
    (ExteriorAlgebra.ιMulti ℂ t (M := GeneratorSpace d)).toMultilinearMap.map_smul_univ φ e
  unfold referenceUV_markedDensity
  rw [he]
  simp only [map_smul, smul_eq_mul]
  ring

/-- Each marked tree retains one test factor for every external
fermion occurrence, including when different slots share a point. -/
theorem ReferenceUVSelectedCoefficient.markedDensity_scaleRetainedProbes
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V]
    (a : ReferenceUVSelectedCoefficient X G I V) (φ : X → Fin a.retainedSlots → ℂ)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ)
    (S : Finset (ForestPair V)) (H : ContractionHistory a.contractedPairs S.toList.length)
    (x : X) :
    (a.scaleRetainedProbes φ).markedDensity L hL M h n S H x =
      (∏ i, φ x i) * a.markedDensity L hL M h n S H x :=
  markedDensity_scaleProbes a.occurrences id id (a.retainedProbes x) (φ x)
    (referenceUV_torusOccurrenceCovariance L hL M h n a.blackChirality
      a.whiteChirality (a.blackPosition x) (a.whitePosition x)) a.monomial S H

/-- Expand the selected log density as the finite sum of the marked densities. -/
theorem ReferenceUVSelectedCoefficient.logDensity_eq_markedSum
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] [Nonempty V]
    (a : ReferenceUVSelectedCoefficient X G I V)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (x : X) :
    a.logDensity L hL M h n x =
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex, a.markedDensity L hL M h n S H x := by
  unfold ReferenceUVSelectedCoefficient.logDensity
  rw [referenceUV_gaussianPartitionSeries_log_eq_markedTree _ _ _ _ _ a.evenWords]
  unfold gaussianMarkedTreeCoefficient ReferenceUVSelectedCoefficient.markedDensity
  rfl

/-- The coefficient of the selected formal log with independent
position tests is the untested density times their product. -/
theorem ReferenceUVSelectedCoefficient.logDensity_scaleRetainedProbes
    {X G I V : Type*} [MeasurableSpace X] [Fintype V] [LinearOrder V] [Nonempty V]
    (a : ReferenceUVSelectedCoefficient X G I V) (φ : X → Fin a.retainedSlots → ℂ)
    (L : ℝ) (hL : 0 < L) (M : ℕ) (h : ℤ) (n : ℕ) (x : X) :
    (a.scaleRetainedProbes φ).logDensity L hL M h n x =
      (∏ i, φ x i) * a.logDensity L hL M h n x := by
  rw [(a.scaleRetainedProbes φ).logDensity_eq_markedSum, a.logDensity_eq_markedSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun H _ => a.markedDensity_scaleRetainedProbes φ L hL M h n S H x

/-- The bare selected log, with the torus covariance at the actual
occurrence positions, is integrable against the pinned bare measure. -/
theorem referenceUV_bareSelectedCoefficient_log_integrable
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ) :
    let a := referenceUV_bareSelectedCoefficient L v χ s j
    a.measure.Integrable (a.logDensity L hL M h n) := by
  let a := referenceUV_bareSelectedCoefficient L v χ s j
  change a.measure.Integrable (a.logDensity L hL M h n)
  have he : a.logDensity L hL M h n = fun x =>
      ∑ S ∈ wickSpanningTrees, ∑ H ∈ compatibleContractionHistories S.toList
        a.occurrences.blackVertex a.occurrences.whiteVertex, a.markedDensity L hL M h n S H x :=
    funext (a.logDensity_eq_markedSum L hL M h n)
  rw [he]
  exact VectorMeasure.Integrable.fun_finsetSum _ (fun S hS =>
    VectorMeasure.Integrable.fun_finsetSum _ (fun H _ =>
      referenceUV_bareSelectedCoefficient_marked_integrable L hL v hv χ s j M h n S hS H))

/-- The pairing of the actual selected torus measure with a product of
slot tests is the pinned integral of the corresponding selected formal
log coefficient. The tests are evaluated in the output anchor frame. -/
theorem referenceUV_bareSelectedCoefficient_pair_productTests
    {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (s : {s // s ∈ referenceUV_bareSelections r q f})
    (j : Fin f ⊕ Fin q) (M : ℕ) (h : ℤ) (n : ℕ)
    (φ : (Fin f ⊕ Fin q) → ℝ × ℝ → ℝ)
    (hm : ∀ i, Measurable (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1) :
    let a := referenceUV_bareSelectedCoefficient L v χ s j
    let y := referenceUV_reanchor j ∘ a.positions
    let e : Fin a.retainedSlots ≃ Fin f := finCongr ((Finset.mem_filter.mp s.property).2.2)
    let b := a.scaleRetainedProbes (fun x i => (φ (.inl (e i)) (y x (.inl (e i))) : ℂ))
    (∫ᵛ z, (∏ i, φ i (z i)) ∂•(a.anchoredLog L hL M h n j)) =
      ∫ᵛ x, ((∏ k : Fin q, φ (.inr k) (y x (.inr k))) • b.logDensity L hL M h n x)
        ∂[ContinuousLinearMap.mul ℝ ℂ; a.measure] := by
  dsimp only
  let a := referenceUV_bareSelectedCoefficient L v χ s j
  let y := referenceUV_reanchor j ∘ a.positions
  let e : Fin a.retainedSlots ≃ Fin f := finCongr ((Finset.mem_filter.mp s.property).2.2)
  let φf := fun x i => (φ (.inl (e i)) (y x (.inl (e i))) : ℂ)
  have hp : Measurable a.positions := by
    apply Measurable.of_eval
    intro i
    exact measurable_pi_apply _
  have hy : Measurable y := (referenceUV_reanchor_measurable j).comp hp
  have hD := referenceUV_bareSelectedCoefficient_log_integrable L hL v hv χ s j M h n
  have htest : Measurable (fun z : (Fin f ⊕ Fin q) → ℝ × ℝ => ∏ i, φ i (z i)) :=
    Finset.measurable_prod _ (fun i _ => (hm i).comp (measurable_pi_apply i))
  have hn (z : (Fin f ⊕ Fin q) → ℝ × ℝ) : ‖∏ i, φ i (z i)‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hb i (z i)
  change (∫ᵛ z, (∏ i, φ i (z i)) ∂•(a.anchoredLog L hL M h n j)) =
    ∫ᵛ x, ((∏ k : Fin q, φ (.inr k) (y x (.inr k))) •
      (a.scaleRetainedProbes φf).logDensity L hL M h n x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; a.measure]
  rw [ReferenceUVSelectedCoefficient.anchoredLog,
    referenceUV_integral_weightedPushforward _ _ hD y hy _ htest 1 hn]
  congr 1
  funext x
  rw [a.logDensity_scaleRetainedProbes, Fintype.prod_sum_type,
    show (∏ i, φf x i) = (∏ k : Fin f, (φ (.inl k) (y x (.inl k)) : ℂ)) from
      Fintype.prod_equiv e _ _ (fun _ => rfl)]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_prod]
  ring

end TiltedIsing.Impl.RG
