-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FiniteWindowPinnedMajorant
public import TiltedIsing.Impl.RG.FiniteWindowCoefficientMajorant
import TiltedIsing.Impl.RG.FiniteWindowLiftProofs
import Mathlib.Tactic

/-! # Ordered finite-window coefficient majorant

The selected logarithmic coefficient is a finite sum of mapped density measures. The selection
count, the density estimate, and the pinned Gaussian mass estimate give one exponential bound for
its total variation (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]).
-/

@[expose] public section

open Classical MeasureTheory
open TiltedIsing.Impl.Reference
open TiltedIsing.Impl.Reference.GMT20Parameters
open TiltedIsing.Impl.Reference.TwoBlock
open TiltedIsing.Impl.Grassmann
open TiltedIsing.Impl.RG.Weak51.FiniteWindow
open scoped BigOperators ENNReal NNReal MvPowerSeries

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow

private theorem packet9_sourceFreeBareSlot_card (r : ℕ) :
    Fintype.card (ReferenceUVBareSlot r 0) = 4*r := by
  change Fintype.card (Fin (Fintype.card
    (JetKernelOneStepInputSlots (referenceUV_bareDegree r 0)))) = 4*r
  rw [Fintype.card_fin, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  have hdeg (i : Fin r) : referenceUV_bareDegree r 0 i = 4 := by
    simp [referenceUV_bareDegree]
  rw [Finset.sum_congr rfl (fun i hi => hdeg i)]
  simp [Finset.sum_const]
  ring

private theorem packet9_sourceFreeSelection_count (r f : ℕ) :
    Fintype.card {s // s ∈ referenceUV_bareSelections r 0 f} ≤ 2^(4*r) := by
  have hslots := packet9_sourceFreeBareSlot_card r
  calc
    Fintype.card {s // s ∈ referenceUV_bareSelections r 0 f}
        = (referenceUV_bareSelections r 0 f).card := Fintype.card_coe _
    _ ≤ (Finset.univ : Finset (Finset (ReferenceUVBareSlot r 0))).card :=
      Finset.card_le_card (by intro s hs; simp)
    _ = 2^(4*r) := by simp [Fintype.card_finset, hslots]

private theorem packet9_sourceFreeSelectionDensity_continuous (w : Window) {r f : ℕ}
    (hr : 0 < r) (s : {s // s ∈ referenceUV_bareSelections r 0 f}) (o : Slots f 0) :
    Continuous (nativeWindowSourceFreeSelectionDensity w r f s o) := by
  classical
  letI : Nonempty (Fin (r+0)) := ⟨⟨0, by omega⟩⟩
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) (Fin.elim0) s o
  let C : ReferenceUVBarePositions r 0 → Matrix (Fin a.contractedPairs) (Fin a.contractedPairs) ℂ :=
    fun x => Matrix.of fun i k =>
      if a.blackChirality i = a.whiteChirality k then
        nativeLine w (a.blackChirality i) (a.blackPosition x i - a.whitePosition x k)
      else 0
  have hC : ∀ i k, Continuous (fun x : ReferenceUVBarePositions r 0 => C x i k) := by
    intro i k
    dsimp [C]
    split_ifs
    · have hb : Continuous (fun x : ReferenceUVBarePositions r 0 => a.blackPosition x i) := by
        dsimp [a, referenceUV_bareSelectedCoefficient]
        exact continuous_apply _
      have hw : Continuous (fun x : ReferenceUVBarePositions r 0 => a.whitePosition x k) := by
        dsimp [a, referenceUV_bareSelectedCoefficient]
        exact continuous_apply _
      exact (nativeLine_continuous w _).comp (hb.sub hw)
    · exact continuous_const
  have he : ∀ i, Continuous (fun x : ReferenceUVBarePositions r 0 => a.retainedProbes x i) := by
    intro i
    dsimp [a, referenceUV_bareSelectedCoefficient]
    exact continuous_const
  have hterm (S : Finset (ForestPair (Fin r))) (hS : S ∈ wickSpanningTrees)
      (H : ContractionHistory a.contractedPairs S.toList.length) :
      Continuous (fun x : ReferenceUVBarePositions r 0 =>
        referenceUV_markedDensity a.occurrences id id (a.retainedProbes x) (C x)
          a.monomial S H) :=
    referenceUV_markedDensity_continuous_of_probes a.occurrences a.retainedProbes he
      a.monomial C hC S hS H
  have hpoint (x : ReferenceUVBarePositions r 0) :
      nativeWindowSourceFreeSelectionDensity w r f s o x =
        gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
          (C x) a.monomial := by
    simpa [nativeWindowSourceFreeSelectionDensity, a, C] using
      referenceUV_gaussianPartitionSeries_log_eq_markedTree a.occurrences id id
        (a.retainedProbes x) (C x) a.evenWords a.monomial
  rw [show nativeWindowSourceFreeSelectionDensity w r f s o =
      fun x => gaussianMarkedTreeCoefficient a.occurrences id id (a.retainedProbes x)
        (C x) a.monomial from funext hpoint]
  unfold gaussianMarkedTreeCoefficient
  apply continuous_finsetSum
  intro S hS
  apply continuous_finsetSum
  intro H hH
  exact hterm S hS H

private theorem packet9_sourceFreeOrderedTerm_variation_le (w : Window) (r f : ℕ)
    (hr : 2 ≤ r)
    {D A : ℝ≥0}
    (hDensity : ∀ (s : {s // s ∈ referenceUV_bareSelections r 0 f})
      (o : Slots f 0) (x : ReferenceUVBarePositions r 0),
      ‖nativeWindowSourceFreeSelectionDensity w r f s o x‖ ≤
        (r.factorial : ℝ) * (D : ℝ)^r)
    (hPinned : ∀ (j : Fin (2*r+0)),
      (referenceUV_barePinnedMeasure w.L (referenceUV_gaussianTorusPotential w.L) j).variation
        Set.univ ≤ (A : ℝ≥0∞)^r)
    (s : {s // s ∈ referenceUV_bareSelections r 0 f}) (o : Slots f 0) :
    (((referenceUV_bareSelectedCoefficient w.L (referenceUV_gaussianTorusPotential w.L)
        (Fin.elim0 : Fin 0 → Bool) s o).measure.withDensity
        (nativeWindowSourceFreeSelectionDensity w r f s o)
        (ContinuousLinearMap.mul ℝ ℂ)).map
          (referenceUV_reanchor o ∘
            (referenceUV_bareSelectedCoefficient w.L
              (referenceUV_gaussianTorusPotential w.L) (Fin.elim0 : Fin 0 → Bool) s o).positions)).variation
        Set.univ ≤
      (r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r := by
  let a := referenceUV_bareSelectedCoefficient w.L
    (referenceUV_gaussianTorusPotential w.L) (Fin.elim0 : Fin 0 → Bool) s o
  let F := nativeWindowSourceFreeSelectionDensity w r f s o
  let B : ℝ≥0∞ := (r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r
  have hF : ∀ x, ‖F x‖ₑ ≤ B := by
    intro x
    have h := hDensity s o x
    have h' : ‖F x‖₊ ≤ (r.factorial : ℝ≥0) * D^r := by
      exact_mod_cast h
    rw [enorm_eq_nnnorm]
    change (‖F x‖₊ : ℝ≥0∞) ≤
      (r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r
    exact_mod_cast h'
  have htrans : (a.measure.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation =
      a.measure.variation :=
    VectorMeasure.variation_transpose_eq _ _ (by intro z c; simp [nnnorm_mul])
  have hbase : a.measure.variation Set.univ ≤ (A : ℝ≥0∞)^r := by
    change (referenceUV_barePinnedMeasure w.L
      (referenceUV_gaussianTorusPotential w.L)
      (referenceUV_bareOutputSites s o)).variation Set.univ ≤ _
    exact hPinned _
  have hFcont : Continuous F := by
    exact packet9_sourceFreeSelectionDensity_continuous w (by omega) s o
  have hfinite : IsFiniteMeasure a.measure.variation := by
    refine ⟨?_⟩
    exact (hbase.trans_lt ENNReal.coe_lt_top)
  letI : IsFiniteMeasure a.measure.variation := hfinite
  have hI : a.measure.Integrable F := by
    change Integrable F a.measure.variation
    exact Integrable.of_bound hFcont.aestronglyMeasurable
      ((r.factorial : ℝ) * D^r)
      (Filter.Eventually.of_forall (fun x => hDensity s o x))
  have hwith : (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).variation ≤
      (a.measure.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation.withDensity
        (fun x => ‖F x‖ₑ) := VectorMeasure.variation_WithDensity_le
  have hterm : (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).variation Set.univ ≤
      B * (A : ℝ≥0∞)^r := by
    calc
      _ ≤ ((a.measure.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation.withDensity
          (fun x => ‖F x‖ₑ)) Set.univ := hwith Set.univ
      _ = ∫⁻ x, ‖F x‖ₑ ∂
          (a.measure.transpose (ContinuousLinearMap.mul ℝ ℂ)).variation := by
            rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      _ ≤ ∫⁻ _ : ReferenceUVBarePositions r 0, B ∂ a.measure.variation := by
            rw [htrans]
            apply lintegral_mono
            exact hF
      _ = B * a.measure.variation Set.univ := by rw [lintegral_const]
      _ ≤ B * (A : ℝ≥0∞)^r := mul_le_mul_of_nonneg_left hbase (by positivity)
  have hmap := VectorMeasure.variation_map_le
    (μ := a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ))
    (φ := referenceUV_reanchor o ∘ a.positions)
  change ((a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor o ∘ a.positions)).variation Set.univ ≤ _
  calc
    _ ≤ ((a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).variation.map
      (referenceUV_reanchor o ∘ a.positions)) Set.univ := hmap Set.univ
    _ = (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).variation Set.univ := by
      have hpos : Measurable a.positions := by
        dsimp [a, referenceUV_bareSelectedCoefficient]
        exact Measurable.of_eval fun _ => measurable_pi_apply _
      have hanchor : Measurable (referenceUV_reanchor o) :=
        referenceUV_reanchor_measurable (G := ℝ × ℝ) o
      rw [Measure.map_apply (hanchor.comp hpos) MeasurableSet.univ]
      simp
    _ ≤ B * (A : ℝ≥0∞)^r := hterm

/-- The selected source-free ordered coefficient has an exponential total-variation bound,
uniform over its fermion degree and output anchor (the proof of Lemma 5.51 [`lem:reference-terminal-tail`]). -/
theorem nativeWindowOrderedVariation_norm_le_pow (w : Window) :
    ∃ K : ℝ≥0, 1 ≤ K ∧ ∀ r f, 2 ≤ r →
      ∀ (β : Fin f → Bool × Bool) (o : Slots f 0),
        (ordered w r (Fin.elim0 : Fin 0 → Bool) β o).variation Set.univ ≤
          (K : ℝ≥0∞)^r := by
  obtain ⟨D, hD, hDensity⟩ := nativeWindowSourceFreeSelectionDensity_norm_le_factorial_pow w
  obtain ⟨A, hA, hPinned⟩ := nativeWindowPinnedGaussianVariation_norm_le_pow w
  let K : ℝ≥0 := 16*A*D
  have hK : 1 ≤ K := by
    dsimp [K]
    calc
      (1 : ℝ≥0) = 1*1*1 := by norm_num
      _ ≤ 16 := by norm_num
      _ ≤ 16*A := by
        simpa using (mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ≥0) ≤ 16))
      _ ≤ 16*A*D := by
        simpa using (mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ≥0) ≤ 16*A))
  refine ⟨K, hK, ?_⟩
  intro r f hr β o
  let S := Finset.univ.filter
    (fun s : {s // s ∈ referenceUV_bareSelections r 0 f} =>
      referenceUV_bareRetainedWord (Fin.elim0 : Fin 0 → Bool) s = β)
  let term (s : {s // s ∈ referenceUV_bareSelections r 0 f}) :=
    let a := referenceUV_bareSelectedCoefficient w.L
      (referenceUV_gaussianTorusPotential w.L) (Fin.elim0 : Fin 0 → Bool) s o
    let F := nativeWindowSourceFreeSelectionDensity w r f s o
    (a.measure.withDensity F (ContinuousLinearMap.mul ℝ ℂ)).map
      (referenceUV_reanchor o ∘ a.positions)
  have hterm (s : {s // s ∈ referenceUV_bareSelections r 0 f}) :
      (term s).variation Set.univ ≤
        (r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r := by
    exact packet9_sourceFreeOrderedTerm_variation_le w r f
      hr (fun s o x => hDensity r f hr s o x) (fun j => hPinned r j) s o
  have hsum := VectorMeasure.variation_finsetSum_le S term
  have hsumU : (∑ s ∈ S, term s).variation Set.univ ≤
      (S.card : ℝ≥0∞) *
        ((r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r) := by
    calc
      _ ≤ ∑ s ∈ S, (term s).variation Set.univ := by
        simpa only [Measure.finsetSum_apply] using hsum Set.univ
      _ ≤ ∑ _s ∈ S,
          ((r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r) := by
            apply Finset.sum_le_sum
            intro s hs
            exact hterm s
      _ = (S.card : ℝ≥0∞) *
          ((r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r) := by
            simp [Finset.sum_const, nsmul_eq_mul]
  have hcount : S.card ≤ 2^(4*r) := by
    calc
      S.card ≤ Fintype.card {s // s ∈ referenceUV_bareSelections r 0 f} := by
        dsimp [S]
        exact Finset.card_filter_le _ _
      _ ≤ 2^(4*r) := packet9_sourceFreeSelection_count r f
  have hsumBound : (∑ s ∈ S, term s).variation Set.univ ≤
      (2 : ℝ≥0∞)^(4*r) *
        ((r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r) := by
    have hcount' : (S.card : ℝ≥0∞) ≤ (2 : ℝ≥0∞)^(4*r) := by
      exact_mod_cast hcount
    exact hsumU.trans (mul_le_mul_of_nonneg_right hcount' (by positivity))
  have hcoef :
      (((-((packet7C3Parameters w.D).Z : ℂ)⁻¹)^0) /
        ((r.factorial : ℂ) * (Nat.factorial 0 : ℂ))) = (r.factorial : ℂ)⁻¹ := by
    simp
  have hordered : ordered w r (Fin.elim0 : Fin 0 → Bool) β o =
      (r.factorial : ℂ)⁻¹ • ∑ s ∈ S, term s := by
    simp only [ordered, S, term, hcoef]
    rfl
  rw [hordered, VectorMeasure.variation_smul, Measure.smul_apply,
    Measure.nnreal_smul_coe_apply]
  let facNN : ℝ≥0 := r.factorial
  let facE : ℝ≥0∞ := r.factorial
  have hfacNN : facNN ≠ 0 := by simp [facNN, Nat.factorial_ne_zero]
  have hfacCast : (facNN : ℝ≥0∞) = facE := by simp [facNN, facE]
  have hfacNorm : ‖(r.factorial : ℂ)⁻¹‖₊ = facNN⁻¹ := by simp [facNN]
  have hcancelNN : ‖(r.factorial : ℂ)⁻¹‖₊ * facNN = 1 := by
    rw [hfacNorm]
    exact inv_mul_cancel₀ hfacNN
  have hcancelE : (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) * facE = 1 := by
    calc
      (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) * facE =
          (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) * (facNN : ℝ≥0∞) := by rw [hfacCast]
      _ = ((‖(r.factorial : ℂ)⁻¹‖₊ * facNN : ℝ≥0) : ℝ≥0∞) := by rw [ENNReal.coe_mul]
      _ = 1 := by rw [hcancelNN]; simp
  calc
    (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) *
        ((∑ s ∈ S, term s).variation Set.univ) ≤
        (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) *
          ((2 : ℝ≥0∞)^(4*r) *
            ((r.factorial : ℝ≥0∞) * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r)) :=
      mul_le_mul_of_nonneg_left hsumBound (by positivity)
    _ = (K : ℝ≥0∞)^r := by
      dsimp [K]
      push_cast
      have hpow : (2 : ℝ≥0∞)^(4*r) = 16^r := by
        rw [pow_mul]
        norm_num
      rw [hpow]
      calc
        (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) *
            (16^r * (facE * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r)) =
            16^r * ((D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r) := by
              rw [show (‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) *
                (16^r * (facE * (D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r)) =
                  ((‖(r.factorial : ℂ)⁻¹‖₊ : ℝ≥0∞) * facE) *
                    (16^r * ((D : ℝ≥0∞)^r * (A : ℝ≥0∞)^r)) by ac_rfl,
                hcancelE, one_mul]
        _ = (16 * (A : ℝ≥0∞) * (D : ℝ≥0∞))^r := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ac_rfl

end TiltedIsing.Impl.RG.Weak51.FiniteWindow
