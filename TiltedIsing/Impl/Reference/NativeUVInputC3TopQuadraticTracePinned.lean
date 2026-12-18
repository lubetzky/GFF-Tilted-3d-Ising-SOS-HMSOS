-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTraceIdentity
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTrace
import TiltedIsing.Impl.RG.ReferenceUVTorusSteinerTrace
import TiltedIsing.Impl.Reference.NativeUVInputScaleBounds
import Mathlib.Tactic

/-! # The pinned quadratic coupling derivative and its cutoff difference -/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The transported quadratic derivative equals the opposite-source trace
on the pinned chart. The factor two converts the ordered source coefficient
to its opposite-chirality multidegree (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopQuadratic_couplingDerivative
    (r f : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (hf : f = 2) (j : Fin f ⊕ Fin 0) (α : Fin f → Bool × Bool) :
    let v := nativeUVTorusPotential L width hL hw
    let b : Fin 0 → Bool := Fin.elim0
    let χ := Fin.addCases b (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M (r+1) b α j =
      referenceUV_torusSourcePairTrace L v b j
        ((2 : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ α
          (referenceUV_keepSourcePair j)) := by
  subst f
  intro v b χ
  let u : Finset (Fin (2*1)) := Finset.univ
  have hu : u.card = 2 := by simp [u]
  have hh' : (h : ℤ) ≤ (M+1 : ℕ) := by exact_mod_cast hh
  obtain ⟨_, _, _, _, _, _, hb⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hv := (hb L hL hside).continuous
  have hev := (hb L hL hside).even
  have hr := nativeUVC3TopFullQuadratic_couplingDerivative r L hL top h M hh' v hv hev
    u hu j α
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)
  let B := nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b α j
  let K := nativeUVC3TopCoefficient L width hL hw top h M (r+1) b α j
  let U := nativeUVC3TopCoefficient L width hL hw top h M r χ α (referenceUV_keepSourcePair j)
  let F (x : (Fin 2 ⊕ Fin 2) → ℝ × ℝ) := v (referenceUV_sourcePairDisplacement (q := 0) L x)
  have hF : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hbound (μ : VectorMeasure ((Fin 2 ⊕ Fin 2) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure μ.variation] : μ.Integrable F :=
    Integrable.of_bound hF.aestronglyMeasurable C (Filter.Eventually.of_forall fun x =>
      hC _ (Set.mem_univ _))
  have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin ((r+1)+0)) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure W.variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ α _
  have : IsFiniteMeasure U.variation :=
    topCoefficient_finiteVariation L hL width hw hv top h M χ α _
  have : IsFiniteMeasure ((2 : ℂ) • W).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure ((2 : ℂ) • U).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have hintegrable (μ : VectorMeasure ((Fin 2 ⊕ Fin 2) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure μ.variation] : μ.Integrable fun x =>
        (((Finset.univ.filter (fun i => b i = true)).card + 1 : ℕ) : ℂ) *
        (((Finset.univ.filter (fun i => b i = false)).card + 1 : ℕ) : ℂ) *
        v (referenceUV_sourcePairDisplacement L x) := by
    simpa [F] using hbound μ
  have hsmul {X : Type} [MeasurableSpace X] (μ : VectorMeasure X ℂ) :
      (L^2 : ℝ) • μ = (L : ℂ)^2 • μ := by
    ext A hA
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  have hW : referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair j)
        ((2 : ℂ) • W) = (L^2 : ℝ) • ((2 : ℂ) • U) := by
    rw [hsmul ((2 : ℂ) • U), referenceUV_wrappedCoefficientReanchor_smul]
    have hp := nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M
      (referenceUV_keepSourcePair j) (referenceUV_keepSourcePair j) (r := r)
    change referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair j) W =
      (L : ℂ)^2 • U at hp
    rw [hp, smul_comm (2 : ℂ)]
  have hB : referenceUV_wrappedCoefficientReanchor L j B = (L : ℂ)^2 • K :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv b α top h M j j
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W at hr
  have H := congrArg (referenceUV_wrappedCoefficientReanchor L j) hr
  rw [referenceUV_wrappedCoefficientReanchor_smul, hB,
    referenceUV_restoredLabeledSourceTrace_pinned_zeroSource L v hv j W,
    ← referenceUV_torusSourcePairTrace_wrapReanchor_of_integrable L v hv.measurable
      b j j ((2 : ℂ) • W) (hintegrable _),
    hW, trace_real_smul L v b j (L^2) ((2 : ℂ) • U) (hintegrable _),
    hsmul (referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • U)),
    smul_comm (↑(r+1) : ℂ) ((L : ℂ)^2) K] at H
  have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have H' := congrArg (fun μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ => ((L : ℂ)^2)⁻¹ • μ) H
  change ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • ((↑(r+1) : ℂ) • K)) =
    ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • U)) at H'
  have hcancel (μ : VectorMeasure ((Fin 2 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • μ) = μ := by
    rw [← mul_smul, inv_mul_cancel₀ hL₂, one_smul]
  simpa only [hcancel] using H'

/-- Vary the two upper cutoff parameters before taking variation. The
deletion of the marked source pair pays only the supremum of the
Gaussian and its opposite-chirality multiplicity. -/
theorem nativeUVC3TopQuadratic_couplingDerivative_difference_norm_le
    (r f : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top top' : NativeUVC3TopDilation) (h M M' : ℕ) (hh : h ≤ M+1) (hh' : h ≤ M'+1)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ z, ‖nativeUVTorusPotential L width hL hw z‖ ≤ C)
    (κ : ℝ) (hκ : 0 ≤ κ) (hf : f = 2) (j : Fin f ⊕ Fin 0) (α : Fin f → Bool × Bool) :
    let b : Fin 0 → Bool := Fin.elim0
    let χ := Fin.addCases b (fun i : Fin 2 => decide (i = 0))
    let K t n := nativeUVC3TopCoefficient L width hL hw t h n (r+1) b α j
    let T t n := nativeUVC3TopCoefficient L width hL hw t h n r χ α
      (referenceUV_keepSourcePair j)
    ((r+1 : ℕ) : ℝ≥0∞) *
      (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(K top M-K top' M').variation) ≤
      (2 * ENNReal.ofReal C) *
        (∫⁻ x, referenceUV_torusSteinerWeight L κ x ∂(T top M-T top' M').variation) := by
  intro b χ K T
  let v := nativeUVTorusPotential L width hL hw
  let c := ((r+1 : ℕ) : ℂ)
  obtain ⟨_, _, _, _, _, _, hb⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hv := (hb L hL hside).continuous
  have hTrace (t : NativeUVC3TopDilation) (n : ℕ) (hn : h ≤ n+1) :
      c • K t n = referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • T t n) :=
    nativeUVC3TopQuadratic_couplingDerivative r f L width hL hw hside t h n hn hf j α
  have : Nonempty (Fin (r+2)) := ⟨⟨0, by omega⟩⟩
  have : IsFiniteMeasure (T top M).variation :=
    topCoefficient_finiteVariation L hL width hw hv top h M χ α _
  have : IsFiniteMeasure (T top' M').variation :=
    topCoefficient_finiteVariation L hL width hw hv top' h M' χ α _
  have : IsFiniteMeasure ((2 : ℂ) • T top M).variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure ((2 : ℂ) • T top' M').variation := by rw [VectorMeasure.variation_smul]; infer_instance
  have : IsFiniteMeasure (T top M-T top' M').variation :=
    isFiniteMeasure_of_le _ VectorMeasure.variation_sub_le
  have : IsFiniteMeasure ((2 : ℂ) • (T top M-T top' M')).variation := by
    rw [VectorMeasure.variation_smul]
    infer_instance
  have H : c • (K top M-K top' M') =
      referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • (T top M-T top' M')) := by
    rw [smul_sub, hTrace top M hh, hTrace top' M' hh', smul_sub,
      referenceUV_torusSourcePairTrace_sub L v hv]
  have hi := referenceUV_torusSourcePairTrace_steinerVariation_le L v hv C hC hbound
    b j κ hκ ((2 : ℂ) • (T top M-T top' M'))
  have hempty (p : Fin 0 → Prop) [DecidablePred p] :
      (Finset.univ.filter p).card = 0 := by simp
  dsimp only at hi
  rw [hempty, hempty, ← H] at hi
  rw [VectorMeasure.variation_smul, VectorMeasure.variation_smul, lintegral_smul_measure,
    lintegral_smul_measure] at hi
  simp only [ENNReal.smul_def, smul_eq_mul] at hi
  have hc : ‖c‖₊ = ((r+1 : ℕ) : ℝ≥0) := Complex.nnnorm_natCast _
  have htwo : ‖(2 : ℂ)‖₊ = (2 : ℝ≥0) := Complex.nnnorm_natCast 2
  simpa [hc, htwo, ← mul_assoc, mul_comm (ENNReal.ofReal C) 2] using hi

end TiltedIsing.Impl.Reference
