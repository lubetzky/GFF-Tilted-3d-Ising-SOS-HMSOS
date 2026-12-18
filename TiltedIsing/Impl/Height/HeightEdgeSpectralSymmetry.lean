-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Height.HeightSpectralDensityTheorem
import Mathlib.Tactic

/-!
# Reflection and adjoint symmetry of the edge spectral density

The edge spectral density `F` of `EdgeSpectralDensity ν F` satisfies `F r s (-t) = conj (F r s t)`
and `F r s t = conj (F s r t)` almost everywhere (the covariances are real and symmetric), by
uniqueness of the density. Consequently an expansion of `p ↦ F r s (momentumTorusPoint p)` near
zero with a complex constant matrix, of the form of `EdgeSpectralExpansion`, forces the constant
to be real symmetric (`lem:low-momentum-density-comparison`, last sentence of its proof).
-/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal ComplexConjugate

namespace TiltedIsing.Impl.Height
open TiltedIsing.Impl.RG TiltedIsing.Impl.Transfer
noncomputable section

local notation "Plane" => HeightTestPlane

local instance haarMeasureSpaceSym : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance haarProbabilitySym : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

local instance haarAddHaarSym : (volume : Measure UnitAddCircle).IsAddHaarMeasure :=
  inferInstanceAs (AddCircle.haarAddCircle).IsAddHaarMeasure

theorem heightTestPhase_neg_left (p : Plane) (x : ℤ × ℤ) :
    heightTestPhase (-p) x = conj (heightTestPhase p x) := by
  rw [conj_heightTestPhase]
  simp only [heightTestPhase, heightTestAngle, PiLp.neg_apply, Prod.fst_neg, Prod.snd_neg,
    Int.cast_neg]
  congr 2
  push_cast
  ring

theorem momentumTorusPoint_neg (p : Plane) : momentumTorusPoint (-p) = -momentumTorusPoint p := by
  funext i
  simp only [momentumTorusPoint, PiLp.neg_apply, Pi.neg_apply]
  rw [← AddCircle.coe_neg]
  congr 1
  ring

theorem measurePreserving_neg_torus :
    MeasurePreserving (fun t : UnitAddTorus (Fin 2) => -t) volume volume := by
  have h : MeasurePreserving (fun a : Fin 2 → UnitAddCircle => fun i => -(a i))
      (Measure.pi fun _ => (volume : Measure UnitAddCircle))
      (Measure.pi fun _ => (volume : Measure UnitAddCircle)) :=
    measurePreserving_pi _ _ (fun _ => Measure.measurePreserving_neg _)
  exact h

theorem heightSpectralSquare_neg_preimage :
    (fun p : Plane => -p) ⁻¹' heightSpectralSquare = heightSpectralSquare := by
  ext p
  simp [heightSpectralSquare, PiLp.neg_apply, abs_neg]

/-- The momentum square is symmetric, and Lebesgue measure is reflection invariant. -/
theorem integral_square_neg (g : Plane → ℂ) :
    ∫ p in heightSpectralSquare, g (-p) = ∫ p in heightSpectralSquare, g p := by
  have hmp : MeasurePreserving (fun p : Plane => -p) volume volume :=
    Measure.measurePreserving_neg _
  have hemb : MeasurableEmbedding (fun p : Plane => -p) :=
    (Homeomorph.neg Plane).measurableEmbedding
  have h := hmp.setIntegral_preimage_emb hemb g heightSpectralSquare
  rw [heightSpectralSquare_neg_preimage] at h
  exact h

/-- Reflection of the edge spectral density: `t ↦ conj F r s (-t)` is again a spectral density. -/
theorem EdgeSpectralDensity.reflect {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    EdgeSpectralDensity ν (fun r s t => conj (F r s (-t))) := by
  refine ⟨fun r s => ?_, fun r s => ?_, fun e f => ?_⟩
  · exact Complex.continuous_conj.measurable.comp ((hF.measurable r s).comp
      continuous_neg.measurable)
  · have h := (hF.memLp r s).comp_measurePreserving measurePreserving_neg_torus
    exact h.star
  · have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have h0 := hF.fourier e f
    have h1 : (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) *
        conj (F e.2 f.2 (-momentumTorusPoint p))) =
        conj (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) *
          F e.2 f.2 (momentumTorusPoint p)) := by
      rw [← integral_conj,
        ← integral_square_neg (fun q => conj (heightTestPhase q (e.1 - f.1) *
          F e.2 f.2 (momentumTorusPoint q)))]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [map_mul, heightTestPhase_neg_left, momentumTorusPoint_neg, Complex.conj_conj]
    have h2 : (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) *
          F e.2 f.2 (momentumTorusPoint p)) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((coefficientRgEdgeCumulant ν 2 ![e, f] : ℝ) : ℂ) := by
      rw [h0]; field_simp
    show ((coefficientRgEdgeCumulant ν 2 ![e, f] : ℝ) : ℂ) = (∫ p in heightSpectralSquare,
        heightTestPhase p (e.1 - f.1) * conj (F e.2 f.2 (-momentumTorusPoint p))) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
    rw [h1, h2, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    field_simp

/-- The adjoint `t ↦ conj F s r t` of the edge spectral density is again a spectral density. -/
theorem EdgeSpectralDensity.adjoint {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) :
    EdgeSpectralDensity ν (fun r s t => conj (F s r t)) := by
  refine ⟨fun r s => ?_, fun r s => ?_, fun e f => ?_⟩
  · exact Complex.continuous_conj.measurable.comp (hF.measurable s r)
  · exact (hF.memLp s r).star
  · have hpi : (((2 * Real.pi) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
      exact_mod_cast this.ne'
    have hsym : coefficientRgEdgeCumulant ν 2 ![e, f] = coefficientRgEdgeCumulant ν 2 ![f, e] := by
      rw [coefficientRgEdgeCumulant_two_eq_cov, coefficientRgEdgeCumulant_two_eq_cov]
      have hc : (fun M => coefficientRgEdgeIndicator M f * coefficientRgEdgeIndicator M e) =
          fun M => coefficientRgEdgeIndicator M e * coefficientRgEdgeIndicator M f :=
        funext fun M => mul_comm _ _
      rw [hc]
      ring
    have h0 := hF.fourier f e
    have h1 : (∫ p in heightSpectralSquare, heightTestPhase p (e.1 - f.1) *
        conj (F f.2 e.2 (momentumTorusPoint p))) =
        conj (∫ p in heightSpectralSquare, heightTestPhase p (f.1 - e.1) *
          F f.2 e.2 (momentumTorusPoint p)) := by
      rw [← integral_conj]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [map_mul, conj_heightTestPhase, neg_sub]
    have h2 : (∫ p in heightSpectralSquare, heightTestPhase p (f.1 - e.1) *
          F f.2 e.2 (momentumTorusPoint p)) =
        (((2 * Real.pi) ^ 2 : ℝ) : ℂ) * ((coefficientRgEdgeCumulant ν 2 ![f, e] : ℝ) : ℂ) := by
      rw [h0]; field_simp
    show ((coefficientRgEdgeCumulant ν 2 ![e, f] : ℝ) : ℂ) = (∫ p in heightSpectralSquare,
        heightTestPhase p (e.1 - f.1) * conj (F f.2 e.2 (momentumTorusPoint p))) /
          (((2 * Real.pi) ^ 2 : ℝ) : ℂ)
    rw [h1, h2, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, ← hsym]
    field_simp

/-- Reflection symmetry of the density: `F r s (-t) = conj (F r s t)` almost everywhere. -/
theorem EdgeSpectralDensity.reflect_ae {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) (r s : Fin 3) :
    ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))), F r s t = conj (F r s (-t)) :=
  hF.ae_eq hF.reflect r s

/-- Hermitian symmetry of the density: `F r s t = conj (F s r t)` almost everywhere. -/
theorem EdgeSpectralDensity.adjoint_ae {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F) (r s : Fin 3) :
    ∀ᵐ t ∂(volume : Measure (UnitAddTorus (Fin 2))), F r s t = conj (F s r t) :=
  hF.ae_eq hF.adjoint r s

theorem heightComplexForm_neg (AD : Plane ≃ₗ[ℝ] Plane) (p : Plane) :
    heightComplexForm AD (-p) = -heightComplexForm AD p := by
  apply Complex.ext <;> simp [heightComplexForm]

theorem ball_subset_heightSpectralSquare {r : ℝ} (hr : r ≤ Real.pi) :
    ball (0 : Plane) r ⊆ heightSpectralSquare := by
  intro p hp i
  have h1 : |p i| ≤ ‖p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i
  have h2 : ‖p‖ < r := by simpa using hp
  linarith

theorem ae_restrict_ball_neg {P : Plane → Prop} {r : ℝ}
    (h : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), P p) :
    ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), P (-p) := by
  have hmp : MeasurePreserving (fun p : Plane => -p) volume volume :=
    Measure.measurePreserving_neg _
  have hemb : MeasurableEmbedding (fun p : Plane => -p) :=
    (Homeomorph.neg Plane).measurableEmbedding
  have hball : (fun p : Plane => -p) ⁻¹' ball (0 : Plane) r = ball 0 r := by
    ext p; simp
  have h2 := hmp.restrict_preimage_emb hemb (ball (0 : Plane) r)
  rw [hball] at h2
  exact h2.quasiMeasurePreserving.ae h

/-- A constant that is almost everywhere `O(|p|^ε)` on a ball around zero vanishes. -/
theorem const_eq_zero_of_ae_small {z : ℂ} {M ε r : ℝ} (hM : 0 ≤ M) (hε : 0 < ε) (hr : 0 < r)
    (h : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ‖z‖ ≤ M * ‖p‖ ^ ε) : z = 0 := by
  by_contra hz
  have hz0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set δ : ℝ := min r ((‖z‖ / (M + 1)) ^ (1 / ε)) with hδ
  have hq : 0 < (‖z‖ / (M + 1)) ^ (1 / ε) := by positivity
  have hδ0 : 0 < δ := lt_min hr hq
  have hsub : ball (0 : Plane) δ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have h2 : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) δ)), ‖z‖ ≤ M * ‖p‖ ^ ε :=
    ae_restrict_of_ae_restrict_of_subset hsub h
  have hpos : 0 < (volume.restrict (ball (0 : Plane) δ)) univ := by
    rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos _ _ hδ0
  have hne : (volume.restrict (ball (0 : Plane) δ)) ≠ 0 := fun h0 => by
    rw [h0] at hpos; simp at hpos
  have : (ae (volume.restrict (ball (0 : Plane) δ))).NeBot := ae_neBot.2 hne
  obtain ⟨p, hp1, hp2⟩ := (h2.and (ae_restrict_mem measurableSet_ball)).exists
  have hpn : ‖p‖ < δ := by simpa using hp2
  have hpq : ‖p‖ ^ ε < ‖z‖ / (M + 1) := by
    have h3 : ‖p‖ ^ ε < δ ^ ε := Real.rpow_lt_rpow (norm_nonneg _) hpn hε
    have h4 : δ ^ ε ≤ ((‖z‖ / (M + 1)) ^ (1 / ε)) ^ ε :=
      Real.rpow_le_rpow hδ0.le (min_le_right _ _) hε.le
    have h5 : ((‖z‖ / (M + 1)) ^ (1 / ε)) ^ ε = ‖z‖ / (M + 1) := by
      rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hε.ne', Real.rpow_one]
    linarith
  have h6 : M * ‖p‖ ^ ε < ‖z‖ := by
    have hM1 : 0 < M + 1 := by linarith
    rw [lt_div_iff₀ hM1] at hpq
    nlinarith [Real.rpow_nonneg (norm_nonneg p) ε]
  linarith

/-- Realness and symmetry of the constant term. Suppose `p ↦ F i j (momentumTorusPoint p)` has,
near zero, an expansion of the form of `EdgeSpectralExpansion` with a complex constant matrix.
Since the density is Hermitian and reflection symmetric (`EdgeSpectralDensity.adjoint_ae`,
`EdgeSpectralDensity.reflect_ae`) while the angular terms are real symmetric and even, the
constant matrix is real symmetric, and the expansion is `EdgeSpectralExpansion`. -/
theorem edgeSpectralExpansion_of_complexConstant {ν : StationaryErgodicLozengeLaw}
    {F : Fin 3 → Fin 3 → UnitAddTorus (Fin 2) → ℂ} (hF : EdgeSpectralDensity ν F)
    (AD : Plane ≃ₗ[ℝ] Plane) (Ct : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ) {ε r K : ℝ}
    (hv : ∀ i, v i ≠ 0) (hε : 0 < ε) (hr : 0 < r) (hrπ : r ≤ Real.pi) (hK : 0 ≤ K)
    (hexp : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖F i j (momentumTorusPoint p) - (Ct i j +
        v i * v j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
        conj (v i) * conj (v j) * (heightComplexForm AD p / conj (heightComplexForm AD p)))‖ ≤
          K * ‖p‖ ^ ε) :
    EdgeSpectralExpansion (fun p r s => F r s (momentumTorusPoint p)) AD := by
  set A : Plane → Fin 3 → Fin 3 → ℂ := fun p i j =>
    v i * v j * (conj (heightComplexForm AD p) / heightComplexForm AD p) +
      conj (v i) * conj (v j) * (heightComplexForm AD p / conj (heightComplexForm AD p)) with hA
  have hAneg : ∀ p i j, A (-p) i j = A p i j := by
    intro p i j
    simp only [hA, heightComplexForm_neg, map_neg, neg_div_neg_eq]
  have hAconj : ∀ p i j, conj (A p i j) = A p i j := by
    intro p i j
    simp only [hA, map_add, map_mul, map_div₀, Complex.conj_conj]
    ring
  have hAsymm : ∀ p i j, A p i j = A p j i := by
    intro p i j
    simp only [hA]
    ring
  have hexp' : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖F i j (momentumTorusPoint p) - (Ct i j + A p i j)‖ ≤ K * ‖p‖ ^ ε := by
    filter_upwards [hexp] with p hp i j
    have := hp i j
    rwa [add_assoc] at this
  have hrefl : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      F i j (momentumTorusPoint p) = conj (F i j (momentumTorusPoint (-p))) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    have h := ae_square_of_ae_torus (hF.reflect_ae i j)
    refine ae_restrict_of_ae_restrict_of_subset (ball_subset_heightSpectralSquare hrπ) ?_
    filter_upwards [h] with p hp
    rwa [momentumTorusPoint_neg]
  have hherm : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      F i j (momentumTorusPoint p) = conj (F j i (momentumTorusPoint p)) := by
    rw [ae_all_iff]
    intro i
    rw [ae_all_iff]
    intro j
    exact ae_restrict_of_ae_restrict_of_subset (ball_subset_heightSpectralSquare hrπ)
      (ae_square_of_ae_torus (hF.adjoint_ae i j))
  have hmain : ∀ᵐ p ∂(volume.restrict (ball (0 : Plane) r)), ∀ i j : Fin 3,
      ‖Ct i j - conj (Ct i j)‖ ≤ 2 * K * ‖p‖ ^ ε ∧
        ‖Ct i j - conj (Ct j i)‖ ≤ 2 * K * ‖p‖ ^ ε := by
    filter_upwards [hexp', ae_restrict_ball_neg hexp', hrefl, hherm] with p h1 h2 h3 h4 i j
    constructor
    · have e1 := h1 i j
      have e2 := h2 i j
      rw [hAneg, norm_neg] at e2
      have e1c : ‖conj (F i j (momentumTorusPoint p)) - (conj (Ct i j) + A p i j)‖ ≤
          K * ‖p‖ ^ ε := by
        rw [← Complex.norm_conj] at e1
        simpa [map_sub, map_add, hAconj] using e1
      have hX : F i j (momentumTorusPoint (-p)) = conj (F i j (momentumTorusPoint p)) := by
        rw [h3 i j, Complex.conj_conj]
      rw [hX] at e2
      calc ‖Ct i j - conj (Ct i j)‖
          = ‖(conj (F i j (momentumTorusPoint p)) - (conj (Ct i j) + A p i j)) -
              (conj (F i j (momentumTorusPoint p)) - (Ct i j + A p i j))‖ := by
            congr 1; ring
        _ ≤ ‖conj (F i j (momentumTorusPoint p)) - (conj (Ct i j) + A p i j)‖ +
              ‖conj (F i j (momentumTorusPoint p)) - (Ct i j + A p i j)‖ := norm_sub_le _ _
        _ ≤ 2 * K * ‖p‖ ^ ε := by linarith
    · have e1 := h1 i j
      have e1' := h1 j i
      have e1c : ‖conj (F j i (momentumTorusPoint p)) - (conj (Ct j i) + A p i j)‖ ≤
          K * ‖p‖ ^ ε := by
        rw [← Complex.norm_conj] at e1'
        rw [hAsymm p i j]
        simpa [map_sub, map_add, hAconj] using e1'
      rw [← h4 i j] at e1c
      calc ‖Ct i j - conj (Ct j i)‖
          = ‖(F i j (momentumTorusPoint p) - (conj (Ct j i) + A p i j)) -
              (F i j (momentumTorusPoint p) - (Ct i j + A p i j))‖ := by
            congr 1; ring
        _ ≤ ‖F i j (momentumTorusPoint p) - (conj (Ct j i) + A p i j)‖ +
              ‖F i j (momentumTorusPoint p) - (Ct i j + A p i j)‖ := norm_sub_le _ _
        _ ≤ 2 * K * ‖p‖ ^ ε := by linarith
  have hreal : ∀ i j, Ct i j = conj (Ct i j) := fun i j => by
    have := const_eq_zero_of_ae_small (M := 2 * K) (by positivity) hε hr
      (by filter_upwards [hmain] with p hp using (hp i j).1)
    exact sub_eq_zero.1 this
  have hsymm : ∀ i j, Ct i j = conj (Ct j i) := fun i j => by
    have := const_eq_zero_of_ae_small (M := 2 * K) (by positivity) hε hr
      (by filter_upwards [hmain] with p hp using (hp i j).2)
    exact sub_eq_zero.1 this
  have hCt : ∀ i j, ((Ct i j).re : ℂ) = Ct i j := fun i j => by
    have h := hreal i j
    apply Complex.ext
    · simp
    · have := congrArg Complex.im h
      simp only [Complex.conj_im] at this
      simp
      linarith
  refine ⟨Matrix.of fun i j => (Ct i j).re, v, ε, r, K, ?_, hv, hε, hr, hrπ, hK, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    have h1 := hsymm j i
    rw [← hCt i j, ← hCt j i] at h1
    have h2 := congrArg Complex.re h1
    simpa using h2
  · filter_upwards [hexp] with p hp i j
    simp only [Matrix.of_apply]
    rw [hCt i j]
    exact hp i j

end

end TiltedIsing.Impl.Height

end
