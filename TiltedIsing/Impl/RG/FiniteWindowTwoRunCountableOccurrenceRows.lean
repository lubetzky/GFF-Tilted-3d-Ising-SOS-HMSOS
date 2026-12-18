-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowTwoRunNativeOccurrenceRows
import Mathlib.Tactic

/-! # Countable occurrence indices for row measures

These siblings generalize the grouping and partition core to any countable occurrence type. The
plane API remains available for `SelectedP180ShapeHistory`; the native lattice producer uses its
running-vacuum index directly (§5.5.1 [`sec:bulk-sources`]; §5.7.1 [`sec:sharp-source-flow`]; lattice-row-support ).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Height

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

noncomputable section

local notation "P" => ReferenceSamplingPlane
local notation "Colour" => (Fin 2 → Fin 3)
local notation "Bmul" => ContinuousLinearMap.mul ℝ ℂ

private theorem p180CountableDensityForPair {Y : Type} [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (v : ComplexMeasure Y) :
    ∃ R : Packet9PlaneMeasure Y, Integrable R.density R.base ∧
      R.base.withDensityᵥ R.density = v ∧ (Countable Y → R.base = Measure.count) := by
  classical
  have hb : ∃ b : Measure Y, SigmaFinite b ∧ v.re.totalVariation ≪ b ∧
      v.im.totalVariation ≪ b ∧ (Countable Y → b = Measure.count) := by
    by_cases h : Countable Y
    · have ac (μ : Measure Y) : μ ≪ Measure.count := by
        intro S hS
        rw [Measure.count_eq_zero_iff.mp hS, measure_empty]
      exact ⟨Measure.count, inferInstance, ac _, ac _, fun _ => rfl⟩
    · exact ⟨v.re.totalVariation + v.im.totalVariation, inferInstance,
        Measure.AbsolutelyContinuous.rfl.add_right _,
        Measure.AbsolutelyContinuous.rfl.add_right' _, fun hy => (h hy).elim⟩
  obtain ⟨b, hb, hr, hi, hc⟩ := hb
  have part (s : SignedMeasure Y) (h : s.totalVariation ≪ b) (S)
      (hs : MeasurableSet S) : (∫ y in S, s.rnDeriv b y ∂b) = s S := by
    have ac : s ≪ᵥ b.toENNRealVectorMeasure := by
      rwa [SignedMeasure.absolutelyContinuous_ennreal_iff,
        VectorMeasure.ennrealToMeasure_toENNRealVectorMeasure]
    rw [← withDensityᵥ_apply (s.integrable_rnDeriv b) hs, s.withDensityᵥ_rnDeriv_eq b ac]
  refine ⟨⟨b, hb, v.rnDeriv b, ?_⟩, v.integrable_rnDeriv b, ?_, hc⟩
  · have eqf : v.rnDeriv b = fun y =>
        ((v.re.rnDeriv b y : ℝ) : ℂ) + ((v.im.rnDeriv b y : ℝ) : ℂ) * Complex.I :=
        funext fun y => (Complex.re_add_im (v.rnDeriv b y)).symm
    rw [eqf]
    exact (Complex.measurable_ofReal.comp (v.re.measurable_rnDeriv b)).add
      ((Complex.measurable_ofReal.comp (v.im.measurable_rnDeriv b)).mul_const _)
  · have eqf : v.rnDeriv b = fun y =>
        ((v.re.rnDeriv b y : ℝ) : ℂ) + ((v.im.rnDeriv b y : ℝ) : ℂ) * Complex.I :=
        funext fun y => (Complex.re_add_im (v.rnDeriv b y)).symm
    change b.withDensityᵥ (v.rnDeriv b) = v
    apply VectorMeasure.ext
    intro S hs
    rw [withDensityᵥ_apply (v.integrable_rnDeriv b) hs]
    apply Complex.ext
    · change RCLike.re (∫ y in S, v.rnDeriv b y ∂b) = (v S).re
      rw [← integral_re (v.integrable_rnDeriv b).integrableOn]
      exact part v.re hr S hs
    · change RCLike.im (∫ y in S, v.rnDeriv b y ∂b) = (v S).im
      rw [← integral_im (v.integrable_rnDeriv b).integrableOn]
      exact part v.im hi S hs

private theorem p180CountablePhaseMeas {X : Type} [MeasurableSpace X]
    (pos : X → P) (hp : Measurable pos) (p : P) :
    Measurable (fun x => packet8ForwardPhase p (pos x)) := by
  have hc : Continuous (packet8ForwardPhase p) := by
    unfold packet8ForwardPhase
    fun_prop
  exact hc.measurable.comp hp

/-- Sum a countable family of finite complex measures, including its unit-bounded tests. -/
theorem p180CountableSumPairMeasures {I Y : Type} [Countable I] [MeasurableSpace Y]
    (μ : I → ComplexMeasure Y) (hμ : (∑' o, (μ o).variation univ) ≠ ⊤) :
    ∃ M : ComplexMeasure Y, (∀ S, HasSum (fun o => μ o S) (M S)) ∧
      ∀ F : Y → ℂ, Measurable F → (∀ y, ‖F y‖ = 1) →
        HasSum (fun o => ∫ᵛ y, F y ∂[Bmul; μ o]) (∫ᵛ y, F y ∂[Bmul; M]) := by
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat I
  let ν : ℕ → ComplexMeasure Y := Function.extend e μ (fun _ => 0)
  have hin (o) : ν (e o) = μ o := he.extend_apply _ _ _
  have hout (n) (hn : n ∉ Set.range e) : ν n = 0 := Function.extend_apply' _ _ _ hn
  have hv : (∑' n, (ν n).variation univ) ≠ ⊤ := by
    rw [← he.tsum_eq (f := fun n => (ν n).variation univ) (by
      intro n hn
      by_contra h
      exact hn (by simp [hout n h]))]
    simpa only [hin] using hμ
  refine ⟨referenceUV_sumCoefficients ν hv, ?_, ?_⟩
  · intro S
    have hs : Summable (fun n => ν n S) := Summable.of_enorm
      (ne_top_of_le_ne_top hv (ENNReal.tsum_le_tsum fun n =>
        (VectorMeasure.enorm_measure_le_variation (ν n) S).trans (measure_mono (subset_univ S))))
    have hh := (he.hasSum_iff (f := fun n => ν n S)
      (fun n hn => by simp [hout n hn])).mpr hs.hasSum
    change HasSum _ (∑' n, ν n S)
    simpa only [Function.comp_def, hin] using hh
  · intro F hF h1
    have hm : (∑' n, ∫⁻ y, ‖F y‖ₑ ∂(ν n).variation) ≠ ⊤ := by
      simpa only [← ofReal_norm, h1, ENNReal.ofReal_one, lintegral_one] using hv
    have hh := (he.hasSum_iff (f := fun n => ∫ᵛ y, F y ∂[Bmul; ν n])
      (fun n hn => by simp [hout n hn])).mpr (packet7C3Seed_test_hasSum ν hv F hF hm)
    simpa only [Function.comp_def, hin] using hh

/-- Construct one finite group family from absolute variation over countable occurrence indices. -/
theorem p180CountableGroups_of_variation {X I : Type} [MeasurableSpace X]
    [AddZeroClass X] [Countable I] {n : ℕ} [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos)
    (μ : Fin n → I → Colour → ComplexMeasure X)
    (hm : ∀ t c, (∑' o, (μ t o c).variation univ) ≠ ⊤) :
    ∃ R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X),
      let G := p180Groups pos hp R
      (∀ t c, Integrable (G.row t c).density (G.row t c).base) ∧
      (Countable X → ∀ t c, (G.row t c).base = Measure.count) ∧
      (∀ S : Set X, MeasurableSet S → ∀ t c, HasSum (fun o : I => μ t o c S)
        (∫ u in packet9ScalarFinOneEquiv X ⁻¹' S, (G.row t c).density u ∂(G.row t c).base)) ∧
      ∀ k t c, HasSum (fun o : I => p180Read pos (μ t o c) k) (pairRowFourier G c t k) := by
  let e := packet9ScalarFinOneEquiv X
  choose M hs hf using fun t c => p180CountableSumPairMeasures (fun o => μ t o c) (hm t c)
  choose R hi hr hc using fun t c => p180CountableDensityForPair ((M t c).map e.symm)
  refine ⟨R, hi, fun _ t c => hc t c inferInstance, ?_, ?_⟩
  · intro S hS t c
    change HasSum _ (∫ u in e ⁻¹' S, (R t c).density u ∂(R t c).base)
    rw [← withDensityᵥ_apply (hi t c) (e.measurable hS), hr t c,
      VectorMeasure.map_apply _ e.symm.measurable (e.measurable hS)]
    simpa only [MeasurableEquiv.symm_preimage_preimage] using hs t c S
  · intro k t c
    let F := fun x => packet8ForwardPhase k (pos x)
    have fm : Measurable F := p180CountablePhaseMeas pos hp k
    have fn (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
    change HasSum _ (2 * ∫ u, (F ∘ e) u * (R t c).density u ∂(R t c).base)
    rw [← referenceDensity_integral_withDensityVec _ _ (hi t c) _ (fm.comp e.measurable)
      1 (fun u => (fn (e u)).le), hr t c, VectorMeasure.integral_map_equiv]
    simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
    exact (hf t c F fm fn).mul_left 2

/-- Assign each countable occurrence to exactly one finite group. -/
def p180CountablePart {X I : Type} [MeasurableSpace X] [AddZeroClass X] {n : ℕ}
    (τ : I → Colour → Fin n) (μ : I → Colour → ComplexMeasure X)
    (t : Fin n) (o : I) (c : Colour) : ComplexMeasure X :=
  if τ o c = t then μ o c else 0

private theorem p180CountablePartitionMass {X I : Type} [MeasurableSpace X]
    [AddZeroClass X] {n : ℕ} (τ : I → Colour → Fin n)
    (μ : I → Colour → ComplexMeasure X)
    (hm : ∀ c, (∑' o, (μ o c).variation univ) ≠ ⊤) (t : Fin n) (c : Colour) :
    (∑' o, (p180CountablePart τ μ t o c).variation univ) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (hm c) (ENNReal.tsum_le_tsum fun o => ?_)
  by_cases h : τ o c = t <;> simp [p180CountablePart, h]

/-- Mark a countable family before its spatial readout. -/
def p180CountableMarked {X Y I : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [AddZeroClass X]
    (π : Y → X) (b : ℂ) (A C : I → Colour → ComplexMeasure Y)
    (o : I) (c : Colour) : ComplexMeasure X :=
  b • ((A o c - C o c).map π)

private theorem p180CountableMarkedMass {X Y I : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [AddZeroClass X] (π : Y → X) (hπ : Measurable π) (b : ℂ)
    (A C : I → Colour → ComplexMeasure Y) [Countable I] (c : Colour)
    (hm : (∑' o : I, ((A o c).variation univ + (C o c).variation univ)) ≠ ⊤) :
    (∑' o : I, (p180CountableMarked π b A C o c).variation univ) ≠ ⊤ := by
  have hm' : (∑' o : I, ((A o c).variation univ + (C o c).variation univ)) ≠ ⊤ := hm
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (show ‖b‖ₑ ≠ ⊤ from enorm_ne_top) hm') ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun o => (referencePlanar_variation_smul_univ_le b _).trans
    (mul_le_mul' le_rfl ((referencePlanar_variation_map_univ_le _ hπ).trans ?_))
  exact (Measure.le_iff'.mp VectorMeasure.variation_sub_le univ).trans_eq
    (Measure.add_apply _ _ _)

/-- Calibrate countable assigned rows against the difference of their full and pure sums. -/
theorem p180CountablePartitionCalibration_of_setwise
    {X I : Type} [MeasurableSpace X] [AddZeroClass X] [Countable I]
    (G : Packet9ScalarGroups 1 X) (τ : I → Colour → Fin G.count)
    (μ : I → Colour → ComplexMeasure X) (c : Colour)
    (hm : (∑' o : I, (μ o c).variation univ) ≠ ⊤)
    (A C : ComplexMeasure X) [IsFiniteMeasure A.variation] [IsFiniteMeasure C.variation]
    (hs : ∀ S, MeasurableSet S → HasSum (fun o : I => μ o c S) (A S - C S))
    (k : P)
    (hr : ∀ t, HasSum (fun o : I => p180Read G.position
      (p180CountablePart τ μ t o c) k) (pairRowFourier G c t k)) :
    pairGroupHasSum G c k (p180Read G.position A k) (p180Read G.position C k) := by
  obtain ⟨M, hM, hF⟩ := p180CountableSumPairMeasures (fun o => μ o c) hm
  have eq : M = A - C := VectorMeasure.ext fun S hS => (hM S).unique (hs S hS)
  let F := fun x => packet8ForwardPhase k (G.position x)
  have fm : Measurable F :=
    p180CountablePhaseMeas G.position G.position_measurable k
  have fn (x) : ‖F x‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have fi (v : ComplexMeasure X) [IsFiniteMeasure v.variation] : v.Integrable F :=
    Integrable.of_bound fm.aestronglyMeasurable 1 (ae_of_all _ fun x => (fn x).le)
  have huv := (hF F fm fn).mul_left (2 : ℂ)
  rw [eq, VectorMeasure.integral_sub_vectorMeasure (fi A) (fi C), mul_sub] at huv
  have hp : HasSum (fun o : I => p180Read G.position (μ o c) k)
      (∑ t, pairRowFourier G c t k) := by
    have h := hasSum_sum (s := Finset.univ) (fun t _ => hr t)
    refine h.congr_fun (fun o => ?_)
    rw [Finset.sum_eq_single (τ o c)]
    · simp [p180CountablePart]
    · intro t _ ht
      simp [p180CountablePart, Ne.symm ht, p180Read]
    · simp
  unfold pairGroupHasSum
  rw [← show (∑ t, pairRowFourier G c t k) =
      p180Read G.position A k - p180Read G.position C k from hp.unique huv]
  exact hasSum_fintype _

/-- The countable-history partition yields its group pair sums from full and pure rows. -/
theorem p180CountablePartition_of_historyMass {X Y I : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [AddZeroClass X] [Countable I] {n : ℕ}
    [MeasurableSingletonClass X] [MeasurableAdd₂ X]
    (pos : X → P) (hp : Measurable pos) (τ : I → Colour → Fin n)
    (π : Y → X) (hπ : Measurable π) (b : ℂ)
    (A C : I → Colour → ComplexMeasure Y) (c : Colour)
    (hm : ∀ c, (∑' o : I, ((A o c).variation univ + (C o c).variation univ)) ≠ ⊤)
    (M N : ComplexMeasure X) [IsFiniteMeasure M.variation] [IsFiniteMeasure N.variation]
    (ha : ∀ S, MeasurableSet S → HasSum (fun o : I => b * A o c (π ⁻¹' S)) (M S))
    (hc : ∀ S, MeasurableSet S → HasSum (fun o : I => b * C o c (π ⁻¹' S)) (N S)) :
    ∃ R : Fin n → Colour → Packet9PlaneMeasure (Fin 1 → X),
      let G := p180Groups pos hp R
      (∀ t, Integrable (G.row t c).density (G.row t c).base) ∧
      (∀ k, pairGroupHasSum G c k (p180Read pos M k) (p180Read pos N k)) := by
  let μ : I → Colour → ComplexMeasure X := p180CountableMarked π b A C
  have hμ : ∀ c', (∑' o : I, (μ o c').variation univ) ≠ ⊤ :=
    fun c' => p180CountableMarkedMass π hπ b A C c' (hm c')
  have hpMass : ∀ t : Fin n, ∀ c',
      (∑' o : I, (p180CountablePart τ μ t o c').variation univ) ≠ ⊤ :=
    fun t c' => p180CountablePartitionMass τ μ hμ t c'
  obtain ⟨R, hi, hcount, hs, hf⟩ := p180CountableGroups_of_variation pos hp
    (fun t o c' => p180CountablePart τ μ t o c') hpMass
  have hset : ∀ S, MeasurableSet S →
      HasSum (fun o : I => μ o c S) (M S - N S) := by
    intro S hS
    refine ((ha S hS).sub (hc S hS)).congr_fun fun o => ?_
    simp [μ, p180CountableMarked, smul_apply, smul_eq_mul,
      VectorMeasure.map_apply _ hπ hS, sub_apply, mul_sub]
  refine ⟨R, ?_, ?_⟩
  · exact fun t => hi t c
  · intro k
    exact p180CountablePartitionCalibration_of_setwise
      (p180Groups pos hp R) τ μ c (hμ c) M N hset k (fun t => hf k t c)

end
end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
