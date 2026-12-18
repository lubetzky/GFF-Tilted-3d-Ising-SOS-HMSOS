-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarWidthBilinearLimit
import all TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientFamily
import Mathlib.MeasureTheory.VectorMeasure.Integral
import Mathlib.Tactic

/-! # Period limits with the moving two-leg Fourier probe

At fixed coupling order and UV cutoff, the bounded Fourier phase in
a two-leg readout can vary with the torus period. Its momenta approach
zero, and the limiting planar readout is the mass of the same signed
coefficient measure.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace TiltedIsing.Impl.RG

private theorem symmetrizeBilinear_finiteVariation {f q : ℕ}
    (W : ReferenceUVBilinearChiralities q → (Fin f → Bool × Bool) → (Fin f ⊕ Fin q) →
      VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hf : ∀ χ α j, IsFiniteMeasure (W χ α j).variation)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_symmetrizeBilinearCoefficient W χ α j).variation := by
  unfold referenceUV_symmetrizeBilinearCoefficient
  let A (p : Equiv.Perm (Fin f)) (t : Equiv.Perm (Fin q)) :=
    (p.sign : ℂ) • (W (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)).map
      (fun x => x ∘ p.sumCongr t)
  have hA (p t) : IsFiniteMeasure (A p t).variation := by
    have := hf (χ ∘ t.symm) (α ∘ p.symm) ((p.sumCongr t) j)
    unfold A
    infer_instance
  have := referenceUV_finsetSum_finiteVariation Finset.univ (fun p => ∑ t, A p t)
    (fun p => referenceUV_finsetSum_finiteVariation Finset.univ (A p) (hA p))
  infer_instance

private theorem widthBilinear_finiteVariation {r q f : ℕ}
    (w : ℝ) (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool)
    (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j).variation := by
  unfold referencePlanar_widthBilinearCoefficient
  apply symmetrizeBilinear_finiteVariation
  intro χ α j
  unfold referencePlanar_widthBilinearOrderedCoefficient
  let S : Finset {s // s ∈ referenceUV_bareSelections r q f} :=
    Finset.univ.filter fun s => referenceUV_bilinearRetainedWord χ s = α
  let A (s : {s // s ∈ referenceUV_bareSelections r q f}) :=
    referencePlanar_widthBilinearSelectedLog w χ s j h n
  have hA (s) : IsFiniteMeasure (A s).variation := by
    let m := referencePlanar_barePinnedMeasure (referenceUV_bareOutputSite s j)
    let f := referencePlanar_widthBilinearSelectedDensity w χ s j h n
    have hf : IsFiniteMeasure (m.withDensityᵥ f).variation := by
      by_cases hi : Integrable f m
      · rw [Measure.variation_withDensityᵥ hi]
        exact ⟨by simpa using! hi.2⟩
      · rw [Measure.withDensityᵥ, dite_eq_right hi, VectorMeasure.variation_zero]
        infer_instance
    unfold A referencePlanar_widthBilinearSelectedLog
    change IsFiniteMeasure (((m.withDensityᵥ f).map _).variation)
    infer_instance
  have := referenceUV_finsetSum_finiteVariation S A hA
  infer_instance

private theorem bilinearTorus_finiteVariation {r q f : ℕ}
    (L : ℝ) (hL : 0 < L) (v : ReferenceUVSquareTorus L → ℂ)
    (χ : ReferenceUVBilinearChiralities q) (α : Fin f → Bool × Bool) (M : ℕ)
    (h : ℤ) (n : ℕ) (j : Fin f ⊕ Fin q) :
    IsFiniteMeasure (referenceUV_torusBilinearCoefficient (r := r) L hL v χ α M h n j).variation := by
  unfold referenceUV_torusBilinearCoefficient
  apply symmetrizeBilinear_finiteVariation
  intro χ α j
  unfold referenceUV_torusOrderedBilinearCoefficient referenceUV_anchoredCoefficient
  let S : Finset {s // s ∈ referenceUV_bareSelections r q f} :=
    Finset.univ.filter fun s => referenceUV_bilinearRetainedWord χ s = α
  let A (s : {s // s ∈ referenceUV_bareSelections r q f}) :=
    (referenceUV_bilinearSelectedCoefficient L v χ s j).anchoredLog L hL M h n j
  have hA (s) : IsFiniteMeasure (A s).variation := by
    let a := referenceUV_bilinearSelectedCoefficient L v χ s j
    have := referenceUV_withDensity_finiteVariation a.measure (a.logDensity L hL M h n)
    change IsFiniteMeasure (((a.measure.withDensity (a.logDensity L hL M h n)
      (ContinuousLinearMap.mul ℝ ℂ)).map (referenceUV_reanchor j ∘ a.positions)).variation)
    infer_instance
  have := referenceUV_finsetSum_finiteVariation S A hA
  infer_instance

private theorem bilinearPair_tendsto_of_variation {X : Type*} [MeasurableSpace X]
    (T : ℝ → VectorMeasure X ℂ) (P : VectorMeasure X ℂ)
    [∀ L, IsFiniteMeasure (T L).variation] [IsFiniteMeasure P.variation]
    (hv : Tendsto (fun L => (P - T L).variation univ) atTop (𝓝 0))
    (F : ℝ → X → ℂ) (hF : ∀ L, Measurable (F L)) (hB : ∀ L x, ‖F L x‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 1)) :
    Tendsto (fun L => ∫ᵛ x, F L x ∂[ContinuousLinearMap.mul ℝ ℂ; T L])
      atTop (𝓝 (P univ)) := by
  let mul := ContinuousLinearMap.mul ℝ ℂ
  have hterm : Tendsto (fun L => ∫ᵛ x, F L x ∂[mul; P]) atTop (𝓝 (P univ)) := by
    have h : Tendsto (fun L => ∫ᵛ x, F L x ∂[mul; P]) atTop
        (𝓝 (∫ᵛ _ : X, (1 : ℂ) ∂[mul; P])) :=
      VectorMeasure.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => 1)
      (Eventually.of_forall fun L => (hF L).aestronglyMeasurable)
      (Eventually.of_forall fun L => Eventually.of_forall (hB L))
      (integrable_const _) (Eventually.of_forall hlim)
    simpa [VectorMeasure.integral_const, mul] using h
  have he : Tendsto (fun L => (∫ᵛ x, F L x ∂[mul; T L]) -
      ∫ᵛ x, F L x ∂[mul; P]) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hv
      (fun _ => zero_le) (fun L => ?_)
    have hf (ρ : VectorMeasure X ℂ) [IsFiniteMeasure ρ.variation] :
        ρ.Integrable (F L) :=
      Integrable.of_bound (hF L).aestronglyMeasurable 1 (Eventually.of_forall (hB L))
    rw [← VectorMeasure.integral_sub_vectorMeasure (hf (T L)) (hf P)]
    have hm : ‖mul‖ₑ ≤ 1 := by
      simpa only [← ofReal_norm, ENNReal.ofReal_one] using
        ENNReal.ofReal_le_ofReal (ContinuousLinearMap.opNorm_mul_le ℝ ℂ)
    have hv' : (T L - P).variation = (P - T L).variation := by
      rw [← neg_sub, VectorMeasure.variation_neg]
    calc
      _ ≤ ‖mul‖ₑ * ∫⁻ x, ‖F L x‖ₑ ∂(T L - P).variation :=
        VectorMeasure.enorm_integral_le_lintegral_enorm
      _ ≤ ∫⁻ x, ‖F L x‖ₑ ∂(T L - P).variation := mul_le_of_le_one_left' hm
      _ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂(T L - P).variation :=
        lintegral_mono fun x => by
          simpa only [← ofReal_norm, ENNReal.ofReal_one] using
            ENNReal.ofReal_le_ofReal (hB L x)
      _ = _ := by rw [lintegral_const, one_mul, hv']
  simpa only [zero_add, sub_add_cancel] using he.add hterm

/-- At fixed cutoff, bounded tests that approach one pointwise give
the zero-momentum planar readout of the signed two-chirality coefficient.
This includes each of the four S5 Fourier probes with period tending to
infinity. -/
theorem referencePlanar_widthBilinearCoefficient_pair_tendsto {r q f : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (F : ℝ → ((Fin f ⊕ Fin q) → ℝ × ℝ) → ℂ)
    (hF : ∀ L, Measurable (F L)) (hB : ∀ L x, ‖F L x‖ ≤ 1)
    (hlim : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 1)) :
    Tendsto (fun L : ℝ =>
        ∫ᵛ x, F L x ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide L / w))
            (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos L) hw))
            (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide L / w) w
              (div_pos (referencePlanar_bilinearSide_pos L) hw) hw) χ α M h n j])
      atTop (𝓝 (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j univ)) := by
  let P := referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j
  let T (L : ℝ) :=
    referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide L / w))
      (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos L) hw))
      (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide L / w) w
        (div_pos (referencePlanar_bilinearSide_pos L) hw) hw) χ α M h n j
  haveI : IsFiniteMeasure P.variation := widthBilinear_finiteVariation (r := r) w χ α h n j
  haveI (L : ℝ) : IsFiniteMeasure (T L).variation := bilinearTorus_finiteVariation _ _ _ χ α M h n j
  exact bilinearPair_tendsto_of_variation T P
    (referencePlanar_widthBilinearCoefficient_tendsto w hw M h n hM χ α j) F hF hB hlim

/-- The ordered plus-minus Fourier phase in the anchored output frame. -/
@[expose] noncomputable def referencePlanar_bilinearPhaseTest {q : ℕ} (L : ℝ)
    (k : ℤ × ℤ) (i j : Fin 2) (x : (Fin 2 ⊕ Fin q) → ℝ × ℝ) : ℂ :=
  Complex.exp (referenceDensityTorusRawFourierPhase (referencePlanar_bilinearSide L) k
    (x (.inl i) - x (.inl j)))

private theorem bilinearPhaseTest_continuous {q : ℕ} (L : ℝ) (k : ℤ × ℤ) (i j : Fin 2) :
    Continuous (referencePlanar_bilinearPhaseTest (q := q) L k i j) := by
  unfold referencePlanar_bilinearPhaseTest referenceDensityTorusRawFourierPhase
  fun_prop

private theorem bilinearPhaseTest_norm {q : ℕ} (L : ℝ) (k : ℤ × ℤ) (i j : Fin 2)
    (x : (Fin 2 ⊕ Fin q) → ℝ × ℝ) :
    ‖referencePlanar_bilinearPhaseTest L k i j x‖ = 1 := by
  simp [referencePlanar_bilinearPhaseTest, referenceDensityTorusRawFourierPhase,
    Complex.norm_exp, Complex.mul_re]

private theorem bilinearPhaseTest_tendsto {q : ℕ} (k : ℤ × ℤ) (i j : Fin 2)
    (x : (Fin 2 ⊕ Fin q) → ℝ × ℝ) :
    Tendsto (fun L => referencePlanar_bilinearPhaseTest L k i j x) atTop (𝓝 1) := by
  have hi : Tendsto (fun L : ℝ => 2 * Real.pi / L) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop _
  have hq : Tendsto (fun L => referenceDensityShellMomentum L k) atTop (𝓝 (0, 0)) := by
    simpa only [referenceDensityShellMomentum, referenceDensityPhysicalModeMomentum, Prod.smul_def, smul_eq_mul, zero_mul] using
      (hi.mul_const (referenceDensityModeCoordinate k |>.1)).prodMk_nhds
        (hi.mul_const (referenceDensityModeCoordinate k |>.2))
  let y := x (.inl i) - x (.inl j)
  let F (p : ℝ × ℝ) := Complex.exp (-Complex.I *
    ((p.1 * y.1 + p.2 * y.2 : ℝ) : ℂ))
  have hc : Continuous F := by unfold F; fun_prop
  simpa [F, y, Function.comp_def, referencePlanar_bilinearPhaseTest, referenceDensityTorusRawFourierPhase] using
    (hc.tendsto (0, 0)).comp (hq.comp referencePlanar_bilinearSide_tendsto)

/-- The finite-period readout tested at a fixed antiperiodic index tends to
the signed zero-momentum planar mass. In particular, each index of the
centered four-point S5 stencil has the same fixed-order limit. -/
theorem referencePlanar_widthBilinearCoefficient_phase_tendsto {r q : ℕ}
    [Nonempty (Fin (r+q))] (w : ℝ) (hw : 0 < w) (M : ℕ) (h : ℤ) (n : ℕ)
    (hM : h + (n : ℤ) ≤ M) (χ : ReferenceUVBilinearChiralities q)
    (α : Fin 2 → Bool × Bool) (j : Fin 2 ⊕ Fin q) (k : ℤ × ℤ) (i i' : Fin 2) :
    Tendsto (fun L : ℝ =>
        ∫ᵛ x, referencePlanar_bilinearPhaseTest L k i i' x ∂[ContinuousLinearMap.mul ℝ ℂ;
          referenceUV_torusBilinearCoefficient (r := r) (w * (referencePlanar_bilinearSide L / w))
            (mul_pos hw (div_pos (referencePlanar_bilinearSide_pos L) hw))
            (referencePlanar_widthTorusPotential (referencePlanar_bilinearSide L / w) w
              (div_pos (referencePlanar_bilinearSide_pos L) hw) hw) χ α M h n j])
      atTop (𝓝 (referencePlanar_widthBilinearCoefficient (r := r) w χ α h n j univ)) :=
  referencePlanar_widthBilinearCoefficient_pair_tendsto w hw M h n hM χ α j
    (fun L => referencePlanar_bilinearPhaseTest L k i i')
    (fun L => (bilinearPhaseTest_continuous L k i i').measurable)
    (fun L x => (bilinearPhaseTest_norm L k i i' x).le)
    (bilinearPhaseTest_tendsto k i i')

end TiltedIsing.Impl.RG
