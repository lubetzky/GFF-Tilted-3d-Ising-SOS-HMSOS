-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneTrimFirst
import Mathlib.Tactic

/-! # The quadratic plane trims: the leaf symbol of the Taylor branches

Step (b4-trim). A quadratic block (degree two, zero sources) has a trimmed row made of
`nativePositionQuadraticTaylorRow`: the displacement from the first to the second field is
expanded along the segment, with the Taylor coordinates differentiating the second field. Under
the plane trim geometry the sum over the branches of the leaf symbol terms is, for neutral slot
momenta `μ`,

* (slope, one derivative present) the leaf symbol term of the block minus the product of the
  derivative factors of the block times its total mass;
* (quadratic, no derivative present) the leaf readout minus the total mass minus the first moment
  of the plane pairing of the displacement. -/

public section

open Classical MeasureTheory Set
open scoped BigOperators

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG GMT20Parameters

theorem nativeQuadraticJetPin_measurableEmbedding' :
    MeasurableEmbedding nativeQuadraticJetPin := by
  apply Continuous.measurableEmbedding
  · apply continuous_pi
    rintro (i | i)
    · fin_cases i
      · exact continuous_const
      · exact continuous_id
    · exact Fin.elim0 i
  · intro x y h
    exact congrFun h (.inl 1)

section second

variable (P : GMT20Parameters) {s : ℝ} (hs : 0 < s)

/-- The relative displacement of a quadratic block. -/
@[expose] def quadDisplacement (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ℝ × ℝ := x (.inl 1) - x (.inl 0)

theorem continuous_quadDisplacement : Continuous quadDisplacement := by
  unfold quadDisplacement
  exact (continuous_apply _).sub (continuous_apply _)

/-- The plane pairing of the displacement at the second field. -/
@[expose] noncomputable def quadExponent (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ℂ :=
  planeLinePairing P hs (μ (.inl 1)) (quadDisplacement x)

theorem continuous_quadExponent (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) :
    Continuous (quadExponent P hs μ) := by
  unfold quadExponent
  simp only [planeLinePairing_apply]
  have := continuous_quadDisplacement
  fun_prop

theorem quadExponent_re (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane)
    (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : (quadExponent P hs μ x).re = 0 := by
  simp [quadExponent, planeLinePairing_apply]

/-- At neutral momenta the exponent of the block is the exponent of the displacement. -/
theorem planeLeafExponent_quad (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane)
    (hμ : ∑ k, μ k = 0) (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
    planeLeafExponent P hs μ x = quadExponent P hs μ x := by
  have h := planeLeafExponent_reanchor P hs μ hμ (.inl 0) x
  rw [← h]
  simp [planeLeafExponent, quadExponent, quadDisplacement, referenceUV_reanchor,
    Fintype.sum_sum_type]

/-- The readout of a quadratic Taylor row as a segment integral of the displacement. -/
theorem planeLeafReadout_quadraticTaylorRow
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (power : ℕ) (moment : ℝ × ℝ → ℝ) (hmoment : Measurable moment)
    (him : Integrable (fun x => moment (quadDisplacement x)) U.variation)
    (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) :
    planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs
      (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
        nativePositionTrimGeometryP.quadraticDisplacement power moment U) μ =
    ∫ᵛ x, moment (quadDisplacement x) • segmentIntegral power (quadExponent P hs μ x)
      ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  set φ : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) := referenceUV_reanchor (.inl 0)
    with hφ
  have hφm : Measurable φ :=
    referenceUV_reanchor_measurable (G := ℝ × ℝ) (Sum.inl (0 : Fin 2) : Fin 2 ⊕ Fin 0)
  set Ũ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ := U.map φ with hŨ
  have hŨfin : IsFiniteMeasure Ũ.variation := by
    refine ⟨lt_of_le_of_lt (VectorMeasure.variation_map_le (μ := U) (φ := φ) Set.univ) ?_⟩
    rw [Measure.map_apply_of_aemeasurable hφm.aemeasurable MeasurableSet.univ]
    exact measure_lt_top _ _
  have hu : Measurable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => x (.inl 1)) := measurable_pi_apply _
  have hmm : Measurable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1))) :=
    hmoment.comp hu
  have hmi : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1))) Ũ.variation := by
    have h1 : Integrable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1)))
        (U.variation.map φ) := by
      rw [integrable_map_measure hmm.aestronglyMeasurable hφm.aemeasurable]
      exact him
    exact h1.mono_measure (VectorMeasure.variation_map_le)
  let G : ℝ × ℝ → ℂ := fun y => planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0)
    (v := 0) P hs μ (nativeQuadraticJetPin y)
  have hGm : Measurable G := (measurable_planeLeafPhase (r := 0) (f := fun _ => 2)
    (src := fun _ => 0) (v := 0) P hs μ).comp nativeQuadraticJetPin_measurableEmbedding'.measurable
  have hGK (y : ℝ × ℝ) : ‖G y‖ ≤ 1 :=
    (norm_planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs μ _).le
  have hGexp (t : ℝ) (y : ℝ × ℝ) : G (t • y) =
      Complex.exp ((t : ℂ) * planeLinePairing P hs (μ (.inl 1)) y) := by
    simp only [G, planeLeafPhase_eq_exp, planeLeafExponent, Fintype.sum_sum_type,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero, Fin.sum_univ_two, nativeQuadraticJetPin,
      Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_add,
      planeLinePairing_smul]
  unfold nativePositionQuadraticTaylorRow planeLeafReadout
  simp only [nativePositionTrimGeometryP, VectorMeasure.mapGm_apply]
  rw [nativeQuadraticJetPin_measurableEmbedding'.integral_map_vectorMeasure]
  change ∫ᵛ y, G y ∂[B; referencePlanar_p115_taylorJetMeasure power Ũ (fun x => x (.inl 1))
    (fun x => moment (x (.inl 1)))] = _
  haveI := hŨfin
  rw [referencePlanar_p115_taylorJetMeasure_pair power Ũ (fun x => x (.inl 1)) hu
    (fun x => moment (x (.inl 1))) hmm hmi G hGm 1 hGK]
  have hF : (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1)) •
      ∫ t in Ioc (0 : ℝ) 1, (1 - t) ^ power • G (t • x (.inl 1))) =
      fun x => moment (x (.inl 1)) •
        segmentIntegral power (planeLinePairing P hs (μ (.inl 1)) (x (.inl 1))) := by
    funext x
    simp only [segmentIntegral, hGexp]
  rw [hF]
  have hFc : Continuous fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ =>
      segmentIntegral power (planeLinePairing P hs (μ (.inl 1)) (x (.inl 1))) := by
    refine (continuous_segmentIntegral power).comp ?_
    simp only [planeLinePairing_apply]
    fun_prop
  have hFm : AEStronglyMeasurable (fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1)) •
      segmentIntegral power (planeLinePairing P hs (μ (.inl 1)) (x (.inl 1))))
      (U.variation.map φ) :=
    (hmm.smul hFc.measurable).aestronglyMeasurable
  have hFi : U.Integrable ((fun x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ => moment (x (.inl 1)) •
      segmentIntegral power (planeLinePairing P hs (μ (.inl 1)) (x (.inl 1)))) ∘ φ) := by
    refine him.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((hmoment.comp (continuous_quadDisplacement.measurable)).smul
        (hFc.measurable.comp hφm)).aestronglyMeasurable
    · simp only [Function.comp, φ, referenceUV_reanchor, norm_smul]
      calc ‖moment (x (.inl 1) - x (.inl 0))‖ * ‖segmentIntegral power
            (planeLinePairing P hs (μ (.inl 1)) (x (.inl 1) - x (.inl 0)))‖ ≤
          ‖moment (x (.inl 1) - x (.inl 0))‖ * 1 :=
            mul_le_mul_of_nonneg_left (norm_segmentIntegral_le_one power (by
              simp [planeLinePairing_apply])) (norm_nonneg _)
        _ = ‖moment (quadDisplacement x)‖ := by simp [quadDisplacement]
  rw [VectorMeasure.integral_map hφm hFm hFi]
  refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [φ, referenceUV_reanchor, quadExponent, quadDisplacement]

/-- Constants pass through finite sums of integrals against integrable families. -/
theorem sum_const_mul_integral {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (U : VectorMeasure X ℂ) (c : ι → ℂ) (g : ι → X → ℂ) (hg : ∀ k, U.Integrable (g k)) :
    ∑ k, c k * ∫ᵛ x, g k x ∂[ContinuousLinearMap.mul ℝ ℂ; U] =
      ∫ᵛ x, ∑ k, c k * g k x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  rw [VectorMeasure.integral_finsetSum (B := ContinuousLinearMap.mul ℝ ℂ) Finset.univ
    (fun k _ => (hg k).const_mul (c k))]
  exact Finset.sum_congr rfl fun k _ => (referenceUV_pair_const_mul U (g k) (hg k) (c k)).symm

theorem norm_planeLinePairing_le (μ : ReferenceSamplingPlane) (y : ℝ × ℝ) :
    ‖planeLinePairing P hs μ y‖ ≤
      (‖planeLinePairing P hs μ (planeUnit 0)‖ + ‖planeLinePairing P hs μ (planeUnit 1)‖) * ‖y‖ := by
  rw [planeLinePairing_coords]
  calc _ ≤ ‖(y.1 : ℂ) * planeLinePairing P hs μ (planeUnit 0)‖ +
        ‖(y.2 : ℂ) * planeLinePairing P hs μ (planeUnit 1)‖ := norm_add_le _ _
    _ ≤ ‖y‖ * ‖planeLinePairing P hs μ (planeUnit 0)‖ + ‖y‖ * ‖planeLinePairing P hs μ (planeUnit 1)‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
        gcongr
        · exact norm_fst_le y
        · exact norm_snd_le y
    _ = _ := by ring

/-- The sum over the two branches of the slope trim of the leaf symbol terms. -/
theorem planeSlopeTrim_leafSum
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : Integrable (fun x => ‖quadDisplacement x‖) U.variation) (d e : List (Fin 2))
    (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ k : Fin 2,
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs
        (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
          nativePositionTrimGeometryP.quadraticDisplacement 0
          (fun v => nativePositionQuadraticComponent v k) U)
        (nativeSquareQuadraticSlopeDirs d e k) μ =
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs U ![d, e] μ -
        (∏ l : Fin 2, planeDerivFactor P hs (μ (.inl l)) (![d, e] l)) * U Set.univ := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  set A : ℂ := planeDerivFactor P hs (μ (.inl 0)) d * planeDerivFactor P hs (μ (.inl 1)) e with hA
  let mom (k : Fin 2) : ℝ × ℝ → ℝ := fun v => nativePositionQuadraticComponent v k
  have hmomc (k : Fin 2) : Continuous (mom k) := by
    fin_cases k
    · exact continuous_fst
    · exact continuous_snd
  have hmomb (k : Fin 2) (v : ℝ × ℝ) : ‖mom k v‖ ≤ ‖v‖ := by
    fin_cases k
    · exact norm_fst_le v
    · exact norm_snd_le v
  have hmi (k : Fin 2) : Integrable (fun x => mom k (quadDisplacement x)) U.variation :=
    hmom.mono' ((hmomc k).comp continuous_quadDisplacement).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hmomb k _)
  have hfac (k : Fin 2) : ∏ l : Fin 2, planeDerivFactor P hs (μ (.inl l))
      (nativeSquareQuadraticSlopeDirs d e k l) =
      A * planeLinePairing P hs (μ (.inl 1)) (planeUnit k) := by
    simp only [Fin.prod_univ_two, nativeSquareQuadraticSlopeDirs, Matrix.cons_val_zero,
      Matrix.cons_val_one, planeDerivFactor, List.map_cons, List.prod_cons, hA]
    ring
  let g (k : Fin 2) : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x =>
    mom k (quadDisplacement x) • segmentIntegral 0 (quadExponent P hs μ x)
  have hseg (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ‖segmentIntegral 0 (quadExponent P hs μ x)‖ ≤ 1 :=
    norm_segmentIntegral_le_one 0 (quadExponent_re P hs μ x)
  have hgi (k : Fin 2) : U.Integrable (g k) := by
    refine (hmi k).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (((hmomc k).comp continuous_quadDisplacement).smul
        ((continuous_segmentIntegral 0).comp (continuous_quadExponent P hs μ))).aestronglyMeasurable
    · simp only [g, norm_smul]
      calc _ ≤ ‖mom k (quadDisplacement x)‖ * 1 :=
            mul_le_mul_of_nonneg_left (hseg x) (norm_nonneg _)
        _ = _ := mul_one _
  have hbranch (k : Fin 2) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs
        (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
          nativePositionTrimGeometryP.quadraticDisplacement 0
          (fun v => nativePositionQuadraticComponent v k) U)
        (nativeSquareQuadraticSlopeDirs d e k) μ =
      (A * planeLinePairing P hs (μ (.inl 1)) (planeUnit k)) *
        ∫ᵛ x, g k x ∂[B; U] := by
    unfold planeLeafSymbolTerm
    rw [hfac]
    congr 1
    exact planeLeafReadout_quadraticTaylorRow P hs U 0 (mom k) (hmomc k).measurable (hmi k) μ
  simp_rw [hbranch]
  rw [sum_const_mul_integral U (fun k => A * planeLinePairing P hs (μ (.inl 1)) (planeUnit k)) g hgi]
  have hpt (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ∑ k : Fin 2, (A * planeLinePairing P hs (μ (.inl 1)) (planeUnit k)) * g k x =
        A * (Complex.exp (planeLeafExponent P hs μ x) - 1) := by
    have h1 : ∑ k : Fin 2, planeLinePairing P hs (μ (.inl 1)) (planeUnit k) *
        (mom k (quadDisplacement x) : ℂ) = quadExponent P hs μ x := by
      have := planeLinePairing_coords_sum P hs (μ (.inl 1)) (quadDisplacement x)
      simpa [mom, nativePositionQuadraticComponent, quadExponent] using this
    calc _ = A * ((∑ k : Fin 2, planeLinePairing P hs (μ (.inl 1)) (planeUnit k) *
          (mom k (quadDisplacement x) : ℂ)) * segmentIntegral 0 (quadExponent P hs μ x)) := by
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun k _ => by simp only [g, Complex.real_smul]; ring
      _ = A * (quadExponent P hs μ x * segmentIntegral 0 (quadExponent P hs μ x)) := by rw [h1]
      _ = A * (Complex.exp (quadExponent P hs μ x) - 1) := by
            rw [show quadExponent P hs μ x * segmentIntegral 0 (quadExponent P hs μ x) =
              Complex.exp (quadExponent P hs μ x) - 1 from mul_integral_exp_segment _]
      _ = _ := by rw [planeLeafExponent_quad P hs μ hμ x]
  simp_rw [hpt]
  have hexp : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x)) := by
    refine Integrable.of_bound (C := 1) (continuous_planeLeafExponent P hs μ).cexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, planeLeafExponent_re P hs μ x, Real.exp_zero]
  have hsub : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x) - 1) :=
    hexp.sub (integrable_const _)
  rw [referenceUV_pair_const_mul U _ hsub A, VectorMeasure.integral_fun_sub hexp (integrable_const (1 : ℂ))]
  unfold planeLeafSymbolTerm planeLeafReadout
  have hread : ∫ᵛ y, planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs μ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; U] =
      ∫ᵛ x, Complex.exp (planeLeafExponent P hs μ x) ∂[B; U] := by
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact planeLeafPhase_eq_exp P hs μ x
  rw [hread, VectorMeasure.integral_const]
  simp only [hB, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hA]
  simp
  ring

/-- The sum over the four branches of the quadratic trim of the leaf symbol terms. -/
theorem planeQuadraticTrim_leafSum
    (U : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) [IsFiniteMeasure U.variation]
    (hmom : Integrable (fun x => ‖quadDisplacement x‖ ^ 2) U.variation)
    (μ : (Fin 2 ⊕ Fin 0) → ReferenceSamplingPlane) (hμ : ∑ k, μ k = 0) :
    ∑ k : Fin 2 × Fin 2,
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs
        (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
          nativePositionTrimGeometryP.quadraticDisplacement 1
          (fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2) U)
        (nativeSquareQuadraticDirs k) μ =
      planeLeafReadout (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs U μ -
        U Set.univ - ∫ᵛ x, quadExponent P hs μ x ∂[ContinuousLinearMap.mul ℝ ℂ; U] := by
  classical
  set B : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ with hB
  let mom (k : Fin 2 × Fin 2) : ℝ × ℝ → ℝ :=
    fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2
  have hcomp (a : Fin 2) : Continuous (fun v : ℝ × ℝ => nativePositionQuadraticComponent v a) := by
    fin_cases a
    · exact continuous_fst
    · exact continuous_snd
  have hcompb (a : Fin 2) (v : ℝ × ℝ) : ‖nativePositionQuadraticComponent v a‖ ≤ ‖v‖ := by
    fin_cases a
    · exact norm_fst_le v
    · exact norm_snd_le v
  have hmomc (k : Fin 2 × Fin 2) : Continuous (mom k) := (hcomp k.1).mul (hcomp k.2)
  have hmomb (k : Fin 2 × Fin 2) (v : ℝ × ℝ) : ‖mom k v‖ ≤ ‖v‖ ^ 2 := by
    simp only [mom, norm_mul]
    calc _ ≤ ‖v‖ * ‖v‖ := mul_le_mul (hcompb _ _) (hcompb _ _) (norm_nonneg _) (norm_nonneg _)
      _ = _ := (sq _).symm
  have hmi (k : Fin 2 × Fin 2) : Integrable (fun x => mom k (quadDisplacement x)) U.variation :=
    hmom.mono' ((hmomc k).comp continuous_quadDisplacement).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hmomb k _)
  have hfac (k : Fin 2 × Fin 2) : ∏ l : Fin 2, planeDerivFactor P hs (μ (.inl l))
      (nativeSquareQuadraticDirs k l) =
      planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
        planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2) := by
    simp only [Fin.prod_univ_two, nativeSquareQuadraticDirs, Matrix.cons_val_zero,
      Matrix.cons_val_one, planeDerivFactor, List.map_cons, List.prod_cons, List.map_nil,
      List.prod_nil]
    ring
  let g (k : Fin 2 × Fin 2) : ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) → ℂ := fun x =>
    mom k (quadDisplacement x) • segmentIntegral 1 (quadExponent P hs μ x)
  have hseg (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) : ‖segmentIntegral 1 (quadExponent P hs μ x)‖ ≤ 1 :=
    norm_segmentIntegral_le_one 1 (quadExponent_re P hs μ x)
  have hgi (k : Fin 2 × Fin 2) : U.Integrable (g k) := by
    refine (hmi k).norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (((hmomc k).comp continuous_quadDisplacement).smul
        ((continuous_segmentIntegral 1).comp (continuous_quadExponent P hs μ))).aestronglyMeasurable
    · simp only [g, norm_smul]
      calc _ ≤ ‖mom k (quadDisplacement x)‖ * 1 :=
            mul_le_mul_of_nonneg_left (hseg x) (norm_nonneg _)
        _ = _ := mul_one _
  have hbranch (k : Fin 2 × Fin 2) :
      planeLeafSymbolTerm (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs
        (nativePositionQuadraticTaylorRow nativePositionTrimGeometryP.quadraticReanchor
          nativePositionTrimGeometryP.quadraticDisplacement 1
          (fun v => nativePositionQuadraticComponent v k.1 * nativePositionQuadraticComponent v k.2) U)
        (nativeSquareQuadraticDirs k) μ =
      (planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
        planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2)) * ∫ᵛ x, g k x ∂[B; U] := by
    unfold planeLeafSymbolTerm
    rw [hfac]
    congr 1
    exact planeLeafReadout_quadraticTaylorRow P hs U 1 (mom k) (hmomc k).measurable (hmi k) μ
  simp_rw [hbranch]
  rw [sum_const_mul_integral U (fun k => planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
    planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2)) g hgi]
  have hpt (x : (Fin 2 ⊕ Fin 0) → ℝ × ℝ) :
      ∑ k : Fin 2 × Fin 2, (planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
        planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2)) * g k x =
        Complex.exp (planeLeafExponent P hs μ x) - 1 - quadExponent P hs μ x := by
    have h1 : ∑ k : Fin 2 × Fin 2, (planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
        planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2)) * (mom k (quadDisplacement x) : ℂ) =
        quadExponent P hs μ x ^ 2 := by
      have := planeLinePairing_coords_sum_sq P hs (μ (.inl 1)) (quadDisplacement x)
      rw [Fintype.sum_prod_type]
      simpa [mom, nativePositionQuadraticComponent, quadExponent] using this
    calc _ = (∑ k : Fin 2 × Fin 2, (planeLinePairing P hs (μ (.inl 1)) (planeUnit k.1) *
          planeLinePairing P hs (μ (.inl 1)) (planeUnit k.2)) * (mom k (quadDisplacement x) : ℂ)) *
          segmentIntegral 1 (quadExponent P hs μ x) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by simp only [g, Complex.real_smul]; ring
      _ = quadExponent P hs μ x ^ 2 * segmentIntegral 1 (quadExponent P hs μ x) := by rw [h1]
      _ = Complex.exp (quadExponent P hs μ x) - 1 - quadExponent P hs μ x :=
            sq_mul_integral_exp_segment _
      _ = _ := by rw [planeLeafExponent_quad P hs μ hμ x]
  simp_rw [hpt]
  have hexp : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x)) := by
    refine Integrable.of_bound (C := 1) (continuous_planeLeafExponent P hs μ).cexp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp, planeLeafExponent_re P hs μ x, Real.exp_zero]
  have hΔ : Integrable (fun x => ‖quadDisplacement x‖) U.variation := by
    refine (hmom.add (integrable_const (1 : ℝ))).mono'
      (continuous_quadDisplacement.norm.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_norm, Pi.add_apply]
    nlinarith [norm_nonneg (quadDisplacement x), sq_nonneg (‖quadDisplacement x‖ - 1 / 2)]
  have hq : U.Integrable (fun x => quadExponent P hs μ x) := by
    refine (hΔ.const_mul (‖planeLinePairing P hs (μ (.inl 1)) (planeUnit 0)‖ +
      ‖planeLinePairing P hs (μ (.inl 1)) (planeUnit 1)‖)).mono'
      (continuous_quadExponent P hs μ).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    exact norm_planeLinePairing_le P hs _ _
  have hsub : U.Integrable (fun x => Complex.exp (planeLeafExponent P hs μ x) - 1) :=
    hexp.sub (integrable_const _)
  rw [VectorMeasure.integral_fun_sub hsub hq,
    VectorMeasure.integral_fun_sub hexp (integrable_const (1 : ℂ))]
  unfold planeLeafReadout
  have hread : ∫ᵛ y, planeLeafPhase (r := 0) (f := fun _ => 2) (src := fun _ => 0) (v := 0) P hs μ y
      ∂[ContinuousLinearMap.mul ℝ ℂ; U] =
      ∫ᵛ x, Complex.exp (planeLeafExponent P hs μ x) ∂[B; U] := by
    refine VectorMeasure.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    exact planeLeafPhase_eq_exp P hs μ x
  rw [hread, VectorMeasure.integral_const]
  simp [hB]

end second

end TiltedIsing.Impl.Reference.Packet7R1
end
