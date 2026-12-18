-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopProjectedBlocks
import TiltedIsing.Impl.RG.ReferenceUVTorusBoundedTests
import TiltedIsing.Impl.RG.ReferenceUVTorusProjectedFourier
import Mathlib.Tactic

/-! # Exterior degree and Fourier probes of the transported band -/

public section

open MeasureTheory MvPowerSeries
open scoped BigOperators TiltedIsing.Impl.RG.FirstSourceGaussianBanach

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

private theorem topFullCoefficient_eq_zero_of_degree_gt
    {r q f : ℕ} (hf : 4 * (r+q) < f)
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (top : NativeUVC3TopDilation) (h : ℤ) (M : ℕ) (j : Fin f ⊕ Fin q) :
    nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j = 0 := by
  classical
  have : IsEmpty {s // s ∈ referenceUV_bareSelections r q f} :=
    ⟨fun s => by
      obtain ⟨s, hs⟩ := s
      rw [referenceUV_bareSelections_eq_empty_of_degree_gt hf] at hs
      exact Finset.notMem_empty s hs⟩
  simp [nativeUVC3TopFullCoefficient, referenceUV_symmetrizeCoefficient,
    nativeUVC3TopFullOrderedCoefficient]

/-- The formal incoming coefficient vanishes above the number of
bare fermion slots. A larger Fourier basis creates no new orders. -/
theorem nativeUVC3TopFormalLog_bareBlock_degree_eq_zero_of_degree_gt_of_boundedTests
    {r q r' q' f : ℕ} [Nonempty (Fin (r'+q'))] (hf : 4 * (r'+q') < f)
    (e : Fin r' ↪ Fin r) (t : Fin q' ↪ Fin q)
    (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ) (hφ : ∀ i, Continuous (φ i)) :
    let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
    let S := (Finset.univ : Finset (Fin (r'+q'))).map (referenceUV_bareBlockEmbedding e t)
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    let Q := fun (a : Bool × Bool) x => referenceUV_positionFieldVector L hL ambient a.1 a.2 x
    let T := fun (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) =>
      referenceUV_exteriorCoefficientTest u β Q (φ ∘ t)
    (∀ u β, Measurable (T u β)) → (∀ u β, ∃ C : ℝ, ∀ y, ‖T u β y‖ ≤ C) →
    referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0 := by
  classical
  intro m S cell μ X HX W Q T hT hb
  apply Subtype.ext
  by_cases he : Even f
  · let j : Fin f ⊕ Fin q' := .inl ⟨0, by omega⟩
    have hp := nativeUVC3TopFormalLog_bareBlock_degree_eq_wordPairings_of_boundedTests
      he e t L hL top h M ambient hh hambient v hv χ φ hφ j hT hb
    dsimp only at hp
    rw [hp]
    simp only [topFullCoefficient_eq_zero_of_degree_gt hf,
      VectorMeasure.integral_zero_vectorMeasure, zero_smul, Finset.sum_const_zero, smul_zero] <;> rfl
  · have h : (Finset.univ : Finset (Finset (Fin (2*m)))).filter
        (fun u => Even u.card ∧ u.card = f) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu
      obtain ⟨hEven, hcard⟩ := (Finset.mem_filter.mp hu).2
      exact he (hcard ▸ hEven)
    dsimp only [m] at h
    simp only [referenceUV_evenExteriorDegree, h, Finset.sum_empty, Subalgebra.coe_zero]

/-- At joint bare order `(r,q)`, all occupied incoming coefficients
have exterior degree at most `4 * (r+q)` on every Fourier carrier. -/
theorem nativeUVC3TopFormalLog_incomingDegree_le_bareOrder
    {r q : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h : ℤ) (M ambient : ℕ)
    (hh : h ≤ (M+1 : ℕ)) (hambient : M+1 ≤ ambient)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (φ : Fin q → ℝ × ℝ → ℂ)
    (hφ : ∀ i, Continuous (φ i)) (hb : ∀ i x, ‖φ i x‖ ≤ 1) :
    let cell := volume.restrict (Metric.closedBall (0 : ℝ × ℝ) (L/2))
    let μ := fun i : Fin (r+q) => Measure.pi fun _ : ReferenceUVBareFinVertexSites r q i => cell
    let X := fun i => ∫ z, referenceUV_bareSpatialVertex L hL ambient v χ φ i z ∂μ i
    let HX := referenceUV_bareSpatialVertex_integrable_even (r := r) L hL ambient v hv χ φ hφ
    let W := referenceUV_formalSourceLog
      (referenceUV_exponentialPartition (nativeUVIntegration (-nativeUVC3TopBandCovarianceOn L hL top h M ambient) LinearMap.id)
        (fun i => ⟨X i,(HX i).2⟩))
    ∀ S : Finset (Fin (r+q)), S.Nonempty → ∀ f, 4 * (r+q) < f →
      referenceUV_evenExteriorDegree (coeff (referenceUV_labelIndex S) W) f = 0 := by
  intro cell μ X HX W S hS f hf
  obtain ⟨r', q', e, t, hE, hcard⟩ := referenceUV_bareBlockEmbedding_exists S
  have hs : 0 < r'+q' := by rw [hcard]; exact hS.card_pos
  have : Nonempty (Fin (r'+q')) := ⟨⟨0, hs⟩⟩
  have hc : S.card ≤ r+q := by simpa using Finset.card_le_univ S
  let Q (a : Bool × Bool) := referenceUV_positionFieldVector L hL ambient a.1 a.2
  let m := Fintype.card (ReferenceDensityTorusFieldMode L hL ambient)
  have htests (u : Finset (Fin (2*m))) (β : Fin f → Bool × Bool) :=
    referenceUV_exteriorCoefficientTest_measurable_bounded u β Q
      (fun a => referenceUV_positionFieldVector_continuous L hL ambient a.1 a.2)
      (fun a => referenceUV_positionFieldVector_norm_le L hL ambient a.1 a.2)
      (φ ∘ t) (fun i => (hφ (t i)).measurable) (fun i => hb (t i))
  have hp := nativeUVC3TopFormalLog_bareBlock_degree_eq_zero_of_degree_gt_of_boundedTests
    (f := f) (show 4 * (r'+q') < f by omega) e t L hL top h M ambient hh hambient v hv χ φ hφ
    (fun u β => (htests u β).1) (fun u β => (htests u β).2)
  dsimp only at hp
  simpa only [hE] using hp

end TiltedIsing.Impl.Reference
