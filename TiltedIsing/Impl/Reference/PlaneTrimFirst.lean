-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimScalar
public import TiltedIsing.Impl.Reference.PositionShellTrim
import Mathlib.Tactic

/-! # The first-order plane trim: the leaf symbol of the Taylor branches

Step (b4-trim). For a block of degree `f` and zero sources with a signed measure `U` of
finite variation and finite first moment, the sum over the branches `(i, a) : Fin f × Fin 2` of the
leaf symbol terms of `nativePositionFirstTaylorRow (referenceUV_reanchor pin) U (i, a)`, with the
derivative `a` added at the slot `i` (`nativeSquareFirstTrimDirs`), is the leaf readout of `U`
minus its total mass. At neutral slot momenta the phase is invariant under reanchoring, and
`Φ ∫₀¹ exp (t Φ) dt = exp Φ - 1`. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

section segment

/-- The segment integral of the character with the interpolation weight `(1 - t)^k`. -/
@[expose] noncomputable def segmentIntegral (k : ℕ) (Φ : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ k • Complex.exp ((t : ℂ) * Φ)

theorem continuous_segmentIntegral (k : ℕ) : Continuous (segmentIntegral k) := by
  have h : Continuous (Function.uncurry
      (fun (Φ : ℂ) (t : ℝ) => (1 - t) ^ k • Complex.exp ((t : ℂ) * Φ))) := by
    simp only [Function.uncurry_def, Complex.real_smul]
    fun_prop
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := MeasureTheory.volume) h 0 1
  convert h2 using 2 with Φ
  unfold segmentIntegral
  rw [intervalIntegral.integral_of_le zero_le_one]

theorem measurable_segmentIntegral (k : ℕ) : Measurable (segmentIntegral k) :=
  (continuous_segmentIntegral k).measurable

/-- The segment integral of a character with imaginary exponent has norm at most one. -/
theorem norm_segmentIntegral_le_one (k : ℕ) {Φ : ℂ} (hΦ : Φ.re = 0) :
    ‖segmentIntegral k Φ‖ ≤ 1 := by
  unfold segmentIntegral
  have h := MeasureTheory.norm_integral_le_of_norm_le_const
    (μ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))
    (f := fun t : ℝ => (1 - t) ^ k • Complex.exp ((t : ℂ) * Φ)) (C := 1) ?_
  · simpa using h
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun t ht => ?_)
    rw [norm_smul, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hΦ,
      mul_zero, Real.exp_zero, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _)]
    exact pow_le_one₀ (sub_nonneg.mpr ht.2) (by linarith [ht.1])

end segment

section leaf

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The exponent of the phase of a block. -/
@[expose] noncomputable def planeLeafExponent {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) (y : (Fin f ⊕ Fin src) → ℝ × ℝ) : ℂ :=
  ∑ l, planeLinePairing P hs (μ l) (y l)

theorem planeLeafPhase_eq_exp {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) (y : (Fin f ⊕ Fin src) → ℝ × ℝ) :
    planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => src) (v := 0) P hs μ y =
      Complex.exp (planeLeafExponent P hs μ y) := by
  unfold planeLeafPhase planeLeafExponent
  rw [Complex.exp_sum]

theorem planeLeafExponent_smul {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) (t : ℝ) (y : (Fin f ⊕ Fin src) → ℝ × ℝ) :
    planeLeafExponent P hs μ (t • y) = (t : ℂ) * planeLeafExponent P hs μ y := by
  unfold planeLeafExponent
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => planeLinePairing_smul P hs _ t _

theorem planeLeafExponent_re {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) (y : (Fin f ⊕ Fin src) → ℝ × ℝ) :
    (planeLeafExponent P hs μ y).re = 0 := by
  unfold planeLeafExponent
  rw [Complex.re_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [planeLinePairing_apply]

theorem continuous_planeLeafExponent {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) :
    Continuous (planeLeafExponent P hs μ) := by
  unfold planeLeafExponent
  refine continuous_finsetSum _ fun l _ => ?_
  simp only [planeLinePairing_apply]
  fun_prop

/-- The phase is invariant under reanchoring at neutral slot momenta. -/
theorem planeLeafExponent_reanchor {f src : ℕ}
    (μ : (Fin f ⊕ Fin src) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0)
    (pin : Fin f ⊕ Fin src) (x : (Fin f ⊕ Fin src) → ℝ × ℝ) :
    planeLeafExponent P hs μ (referenceUV_reanchor pin x) = planeLeafExponent P hs μ x := by
  unfold planeLeafExponent referenceUV_reanchor
  simp only [map_sub, Finset.sum_sub_distrib]
  have h : ∑ k, planeLinePairing P hs (μ k) (x pin) = 0 := by
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, hμ]
    simp
  rw [h, sub_zero]

end leaf

section first

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The leaf readout of a Taylor jet measure as an integral over the segment. -/
theorem planeLeafReadout_taylorJet {f : ℕ}
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation] (k : ℕ)
    (u : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ((Fin f ⊕ Fin 0) → ℝ × ℝ)) (hu : Measurable u)
    (m : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ) (hm : Measurable m) (him : Integrable m U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (referencePlanar_p115_taylorJetMeasure k U u m) μ =
      ∫ᵛ x, m x • segmentIntegral k (planeLeafExponent P hs μ (u x))
        ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  unfold planeLeafReadout
  have h := referencePlanar_p115_taylorJetMeasure_pair k U u hu m hm him
    (planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ)
    (measurable_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ) 1
    (fun y => (norm_planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ y).le)
  refine h.trans ?_
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [segmentIntegral]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [planeLeafPhase_eq_exp, planeLeafExponent_smul]

/-- The derivative factors of the branch `(i, a)`: only the slot `i` carries a derivative. -/
theorem prod_planeDerivFactor_firstTrimDirs {f : ℕ}
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (k : Fin f × Fin 2) :
    ∏ l : Fin f, planeDerivFactor P hs (μ (.inl l)) (nativeSquareFirstTrimDirs k l) =
      planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) := by
  rw [Finset.prod_eq_single k.1]
  · simp [nativeSquareFirstTrimDirs, planeDerivFactor]
  · intro l _ hl
    simp [nativeSquareFirstTrimDirs, planeDerivFactor, hl]
  · simp

/-- The sum over the branches of the first-order trim of the leaf symbol terms is the leaf readout
minus the total mass. -/
theorem planeFirstTaylor_leafSum {f : ℕ} (pin : Fin f ⊕ Fin 0)
    (U : VectorMeasure ((Fin f ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : ∀ l, Integrable (fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => ‖x l - x pin‖) U.variation)
    (μ : (Fin f ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ k : Fin f × Fin 2,
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (nativePositionFirstTaylorRow (referenceUV_reanchor pin) U k)
        (nativeSquareFirstTrimDirs k) μ =
      planeLeafReadout (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs U μ -
        U Set.univ := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  set u : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ((Fin f ⊕ Fin 0) → ℝ × ℝ) := referenceUV_reanchor pin with hu
  have hum : Measurable u := referenceUV_reanchor_measurable pin
  set Φ : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x => planeLeafExponent P hs μ (u x) with hΦ
  have hΦc : Continuous Φ := (continuous_planeLeafExponent P hs μ).comp (by
    refine continuous_pi fun l => ?_
    exact (continuous_apply l).sub (continuous_apply pin))
  -- the coordinate functions of the displacements
  let m (k : Fin f × Fin 2) : ((Fin f ⊕ Fin 0) → ℝ × ℝ) → ℝ :=
    fun x => (![(u x (.inl k.1)).1, (u x (.inl k.1)).2] : Fin 2 → ℝ) k.2
  have hmc (k : Fin f × Fin 2) : Continuous (m k) := by
    have h1 : Continuous fun x : (Fin f ⊕ Fin 0) → ℝ × ℝ => (u x (.inl k.1)) :=
      (continuous_apply _).sub (continuous_apply pin)
    obtain ⟨i, a⟩ := k
    fin_cases a
    · exact h1.fst
    · exact h1.snd
  have hmi (k : Fin f × Fin 2) : Integrable (m k) U.variation := by
    refine (hmom (.inl k.1)).mono' (hmc k).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    obtain ⟨i, a⟩ := k
    have h1 : ‖(u x (.inl i)).1‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_fst_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    have h2 : ‖(u x (.inl i)).2‖ ≤ ‖x (.inl i) - x pin‖ := by
      have := norm_snd_le (u x (.inl i)); simpa [hu, referenceUV_reanchor] using this
    fin_cases a
    · exact h1
    · exact h2
  -- each branch
  have hbranch (k : Fin f × Fin 2) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs
        (nativePositionFirstTaylorRow u U k) (nativeSquareFirstTrimDirs k) μ =
      ∫ᵛ x, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) ∂[B; U] := by
    unfold planeLeafSymbolTerm
    rw [prod_planeDerivFactor_firstTrimDirs]
    unfold nativePositionFirstTaylorRow
    rw [planeLeafReadout_taylorJet P hs U 0 u hum (m k) (hmc k).measurable (hmi k) μ]
    rw [← referenceUV_pair_const_mul]
    · refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [Complex.real_smul]
      rfl
    · have hseg (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖segmentIntegral 0 (Φ x)‖ ≤ 1 :=
        norm_segmentIntegral_le_one 0 (planeLeafExponent_re P hs μ (u x))
      refine (hmi k).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · have : Continuous fun x => m k x • segmentIntegral 0 (Φ x) :=
          (hmc k).smul ((continuous_segmentIntegral 0).comp hΦc)
        exact this.aestronglyMeasurable
      · rw [norm_smul]
        calc ‖m k x‖ * ‖segmentIntegral 0 (Φ x)‖ ≤ ‖m k x‖ * 1 :=
              mul_le_mul_of_nonneg_left (hseg x) (norm_nonneg _)
          _ = ‖m k x‖ := mul_one _
  have hseg (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) : ‖segmentIntegral 0 (Φ x)‖ ≤ 1 :=
    norm_segmentIntegral_le_one 0 (planeLeafExponent_re P hs μ (u x))
  have hint (k : Fin f × Fin 2) : U.Integrable (fun x =>
      planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x))) := by
    refine ((hmi k).norm.const_mul ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖).mono' ?_
      (Filter.Eventually.of_forall fun x => ?_)
    · have : Continuous fun x => planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          ((m k x : ℂ) * segmentIntegral 0 (Φ x)) :=
        continuous_const.mul ((Complex.continuous_ofReal.comp (hmc k)).mul
          ((continuous_segmentIntegral 0).comp hΦc))
      exact this.aestronglyMeasurable
    · rw [norm_mul, norm_mul, Complex.norm_real]
      calc ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ * (‖m k x‖ *
            ‖segmentIntegral 0 (Φ x)‖) ≤ ‖planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2)‖ *
            (‖m k x‖ * 1) := by gcongr; exact hseg x
        _ = _ := by rw [mul_one]
  -- the pointwise sum
  have hpt (x : (Fin f ⊕ Fin 0) → ℝ × ℝ) :
      ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        ((m k x : ℂ) * segmentIntegral 0 (Φ x)) =
      Complex.exp (planeLeafExponent P hs μ x) - 1 := by
    have h1 : ∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
        (m k x : ℂ) = Φ x := by
      rw [Fintype.sum_prod_type]
      simp only [hΦ, planeLeafExponent, Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty,
        add_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      exact planeLinePairing_coords_sum P hs (μ (.inl i)) (u x (.inl i))
    calc _ = (∑ k : Fin f × Fin 2, planeLinePairing P hs (μ (.inl k.1)) (planeUnit k.2) *
          (m k x : ℂ)) * segmentIntegral 0 (Φ x) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      _ = Φ x * segmentIntegral 0 (Φ x) := by rw [h1]
      _ = Complex.exp (Φ x) - 1 := mul_integral_exp_segment (Φ x)
      _ = _ := by rw [hΦ]; simp only [hu, planeLeafExponent_reanchor P hs μ hμ pin x]
  simp_rw [hbranch]
  rw [← VectorMeasure.integral_finsetSum (B := B) Finset.univ (fun k _ => hint k)]
  simp_rw [hpt]
  have hexp : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x)) := by
    refine Integrable.of_bound (C := 1) (continuous_planeLeafExponent P hs μ).cexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, planeLeafExponent_re P hs μ x, Real.exp_zero]
  rw [VectorMeasure.integral_fun_sub hexp (integrable_const (1 : ℂ))]
  unfold planeLeafReadout
  have hread : ∫ᵛ y, planeLeafPhase (r := 0) (f := fun _ => f) (src := fun _ => 0) (v := 0) P hs μ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; U] =
      ∫ᵛ x, Complex.exp (planeLeafExponent P hs μ x) ∂[B; U] := by
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact planeLeafPhase_eq_exp P hs μ x
  rw [hread, VectorMeasure.integral_const]
  simp [hB]

end first

end TiltedIsing.Impl.Reference.Packet7R1
end
