-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopQuarticTraceIdentity
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopContractionFourier
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopQuadraticTracePinned
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import TiltedIsing.Impl.RG.ReferenceUVTorusCoefficientProductRestore
import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
import Mathlib.Tactic

/-! # Signed reanchoring of the transported quartic product -/

public section

open MeasureTheory
open scoped BigOperators

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The anchored coordinate of the transported finite kernel is zero on
its variation, including on the coincidence strata. -/
theorem nativeUVC3TopCoefficient_pin_ae {r q f : ℕ} [Nonempty (Fin (r+q))]
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ) (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j : Fin f ⊕ Fin q) :
    ∀ᵐ x ∂(nativeUVC3TopCoefficient L width hL hw top h M r χ α j).variation, x j = 0 := by
  let v := nativeUVTorusPotential L width hL hw
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α j
  let U := nativeUVC3TopCoefficient L width hL hw top h M r χ α j
  have hwU : referenceUV_wrappedCoefficientReanchor L j W = (L : ℂ)^2 • U :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M j j
  have hdom := referenceUV_wrappedCoefficientReanchor_variation_le L j W
  rw [hwU] at hdom
  have hzero : MeasurableSet {x : (Fin f ⊕ Fin q) → ℝ × ℝ | x j = 0} :=
    (measurable_pi_apply j) (measurableSet_singleton 0)
  have he : ∀ᵐ x ∂(W.variation.map (referenceUV_wrapReanchor L j)), x j = 0 := by
    apply (ae_map_iff (referenceUV_wrapReanchor_measurable L j).aemeasurable hzero).mpr
    filter_upwards [] with x
    change referenceUV_squareCellLift L (referenceUV_toSquareTorus L (x j-x j)) = 0
    rw [sub_self]
    exact referenceUV_squareCellLift_zero L
  have hscaled := ae_mono hdom he
  have hL' : ‖(L : ℂ)^2‖₊ ≠ 0 := nnnorm_ne_zero_iff.mpr (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne'))
  rw [VectorMeasure.variation_smul, Measure.ae_smul_measure_eq hL'] at hscaled
  exact hscaled

/-- The signed restored product of two transported marked coefficients
wraps to the pinned product with one common Haar area. The retained
sources and the fermion degrees can differ between the inputs. -/
theorem nativeUVC3TopFullMarkedProduct_wrapped_eq_pinned
    {r₁ r₂ q₁ q₂ f₁ f₂ : ℕ}
    (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (top : NativeUVC3TopDilation) (h M : ℕ)
    (χ₁ : Fin (q₁+1) → Bool) (χ₂ : Fin (q₂+1) → Bool)
    (α₁ : Fin f₁ → Bool × Bool) (α₂ : Fin f₂ → Bool × Bool)
    (j : Fin (f₁+f₂) ⊕ Fin (q₁+q₂)) (he₁ : Even f₁) (he₂ : Even f₂) :
    let v := nativeUVTorusPotential L width hL hw
    let j₁ : Fin f₁ ⊕ Fin (q₁+1) := .inr (Fin.last q₁)
    let j₂ : Fin f₂ ⊕ Fin (q₂+1) := .inr (Fin.last q₂)
    referenceUV_wrappedCoefficientReanchor L j (referenceUV_restoredSourceProduct L v
      (nativeUVC3TopFullCoefficient (r := r₁) L hL v top h M χ₁ α₁ j₁)
      (nativeUVC3TopFullCoefficient (r := r₂) L hL v top h M χ₂ α₂ j₂)) =
        (L : ℂ)^2 • referenceUV_torusSourceProductPinned L v j
          (nativeUVC3TopCoefficient L width hL hw top h M r₁ χ₁ α₁ j₁)
          (nativeUVC3TopCoefficient L width hL hw top h M r₂ χ₂ α₂ j₂) := by
  intro v j₁ j₂
  have : Nonempty (Fin (r₁+(q₁+1))) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin (r₂+(q₂+1))) := ⟨⟨0, by omega⟩⟩
  let U := nativeUVC3TopCoefficient L width hL hw top h M r₁ χ₁ α₁ j₁
  let V := nativeUVC3TopCoefficient L width hL hw top h M r₂ χ₂ α₂ j₂
  have : IsFiniteMeasure U.variation := topCoefficient_finiteVariation L hL width hw hv top h M χ₁ α₁ j₁
  have : IsFiniteMeasure V.variation := topCoefficient_finiteVariation L hL width hw hv top h M χ₂ α₂ j₂
  rw [nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top h M χ₁ α₁ j₁,
    nativeUVC3TopFullCoefficient_eq_restoreCoefficient L hL width hw hv top h M χ₂ α₂ j₂]
  have H := referenceUV_torusSourceProduct_eq_pinned_of_markedPins L hL v hv j U V
    (nativeUVC3TopCoefficient_pin_ae L width hL hw hv top h M χ₁ α₁ j₁)
    (nativeUVC3TopCoefficient_pin_ae L width hL hw hv top h M χ₂ α₂ j₂) he₁ he₂
  refine H.trans ?_
  ext S hS
  simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  rfl

/-- The actual centered opposite-source quartic product at fixed
coupling order, with the outgoing fermion projection. -/
@[expose] noncomputable def nativeUVC3TopQuarticProduct
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h M : ℕ)
    (width : ℝ) (hw : 0 < width) (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ :=
  referenceUV_symmetrizeCoefficient (fun _ β k =>
    ∑ l ∈ Finset.range (r+1), referenceUV_torusSourceProductPinned L (nativeUVTorusPotential L width hL hw) k
      (nativeUVC3TopCoefficient L width hL hw top h M l (fun _ : Fin 1 => true)
        (fun i : Fin 2 => β (Fin.castAdd 2 i)) (.inr 0))
      (nativeUVC3TopCoefficient L width hL hw top h M (r-l) (fun _ : Fin 1 => false)
        (fun i : Fin 2 => β (Fin.natAdd 2 i)) (.inr 0))) Fin.elim0 α j

/-- Signed centering of the restored quartic product contributes the
area of one common Haar translation. -/
theorem nativeUVC3TopFullQuarticProduct_wrapped_eq_pinned
    (r : ℕ) (L : ℝ) [Fact (0 < L)] (hL : 0 < L) (top : NativeUVC3TopDilation) (h M : ℕ)
    (width : ℝ) (hw : 0 < width) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (α : Fin 4 → Bool × Bool) (j : Fin 4 ⊕ Fin 0) :
    referenceUV_wrappedCoefficientReanchor L j (nativeUVC3TopFullQuarticProduct r L hL top h M (nativeUVTorusPotential L width hL hw) α j) =
      (L : ℂ)^2 • nativeUVC3TopQuarticProduct r L hL top h M width hw α j := by
  let A := fun (β : Fin 4 → Bool × Bool) (k : Fin 4 ⊕ Fin 0) =>
    ∑ l ∈ Finset.range (r+1), referenceUV_torusSourceProductPinned L (nativeUVTorusPotential L width hL hw) k
      (nativeUVC3TopCoefficient L width hL hw top h M l (fun _ : Fin 1 => true)
        (fun i : Fin 2 => β (Fin.castAdd 2 i)) (.inr 0))
      (nativeUVC3TopCoefficient L width hL hw top h M (r-l) (fun _ : Fin 1 => false)
        (fun i : Fin 2 => β (Fin.natAdd 2 i)) (.inr 0))
  have hA (β : Fin 4 → Bool × Bool) (k : Fin 4 ⊕ Fin 0) :
      referenceUV_wrappedCoefficientReanchor L k
        (nativeUVC3TopFullQuarticOrderedProduct r L hL top h M (nativeUVTorusPotential L width hL hw) β) =
          (L : ℂ)^2 • A β k := by
    unfold A nativeUVC3TopFullQuarticOrderedProduct
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have H := nativeUVC3TopFullMarkedProduct_wrapped_eq_pinned (r₁ := l) (r₂ := r-l)
      L width hL hw hv top h M (fun _ : Fin 1 => true) (fun _ : Fin 1 => false)
      (fun i : Fin 2 => β (Fin.castAdd 2 i)) (fun i : Fin 2 => β (Fin.natAdd 2 i)) k
      (by decide) (by decide)
    dsimp only at H
    simpa only [Fin.eq_zero (Fin.last 0)] using H
  unfold nativeUVC3TopFullQuarticProduct nativeUVC3TopQuarticProduct
  change referenceUV_wrappedCoefficientReanchor L j
    (referenceUV_symmetrizeCoefficient
      (fun _ β _ => nativeUVC3TopFullQuarticOrderedProduct r L hL top h M (nativeUVTorusPotential L width hL hw) β)
      (Fin.elim0 : Fin 0 → Bool) α j) =
    (L : ℂ)^2 • referenceUV_symmetrizeCoefficient (fun _ β k => A β k) (Fin.elim0 : Fin 0 → Bool) α j
  unfold referenceUV_symmetrizeCoefficient
  simp only [referenceUV_wrappedCoefficientReanchor_smul, map_sum]
  rw [smul_comm ((L : ℂ)^2)]
  congr 1
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun t _ => ?_
  rw [referenceUV_wrappedMeasure_map_permutations, hA, VectorMeasure.map_smul, smul_comm]

/-- The transported quartic derivative equals the opposite-source trace
and the projected source product on the pinned chart. The factor two converts the ordered source coefficient
to its opposite-chirality multidegree (the proof of Lemma 5.49 [`lem:gaussian-uv-input`]). -/
theorem nativeUVC3TopQuartic_couplingDerivative
    (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width) (hside : 1 ≤ L)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hh : h ≤ M+1)
    (j : Fin 4 ⊕ Fin 0) (α : Fin 4 → Bool × Bool) :
    let v := nativeUVTorusPotential L width hL hw
    let b : Fin 0 → Bool := Fin.elim0
    let χ := Fin.addCases b (fun i : Fin 2 => decide (i = 0))
    (↑(r+1) : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M (r+1) b α j =
      referenceUV_torusSourcePairTrace L v b j
        ((2 : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ α
          (referenceUV_keepSourcePair j)) + nativeUVC3TopQuarticProduct r L hL top h M width hw α j := by
  intro v b χ
  have hh' : (h : ℤ) ≤ (M+1 : ℕ) := by exact_mod_cast hh
  obtain ⟨_, _, _, _, _, _, hb⟩ := nativeUVTorusPotential_uniformBounds width 0 hw le_rfl
  have hv := (hb L hL hside).continuous
  have hev := (hb L hL hside).even
  have hr := nativeUVC3TopFullQuartic_couplingDerivative r L hL top h M hh' v hv hev α j
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ α (referenceUV_keepSourcePair j)
  let B := nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M b α j
  let K := nativeUVC3TopCoefficient L width hL hw top h M (r+1) b α j
  let U := nativeUVC3TopCoefficient L width hL hw top h M r χ α (referenceUV_keepSourcePair j)
  let F (x : (Fin 4 ⊕ Fin 2) → ℝ × ℝ) := v (referenceUV_sourcePairDisplacement (q := 0) L x)
  have hF : Measurable F := hv.measurable.comp ((referenceUV_toSquareTorus_measurable L).comp
    ((measurable_pi_apply _).sub (measurable_pi_apply _)))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
  have hbound (μ : VectorMeasure ((Fin 4 ⊕ Fin 2) → ℝ × ℝ) ℂ)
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
  have hintegrable (μ : VectorMeasure ((Fin 4 ⊕ Fin 2) → ℝ × ℝ) ℂ)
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
  let P := nativeUVC3TopFullQuarticProduct r L hL top h M v α j
  let Q := nativeUVC3TopQuarticProduct r L hL top h M width hw α j
  have hP : referenceUV_wrappedCoefficientReanchor L j P = (L : ℂ)^2 • Q :=
    nativeUVC3TopFullQuarticProduct_wrapped_eq_pinned r L hL top h M width hw hv α j
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W + P at hr
  have H := congrArg (referenceUV_wrappedCoefficientReanchor L j) hr
  change referenceUV_wrappedCoefficientReanchor L j ((↑(r+1) : ℂ) • B) = _ at H
  rw [referenceUV_wrappedCoefficientReanchor_smul, hB, map_add, hP,
    referenceUV_restoredLabeledSourceTrace_pinned_zeroSource L v hv j W,
    ← referenceUV_torusSourcePairTrace_wrapReanchor_of_integrable L v hv.measurable
      b j j ((2 : ℂ) • W) (hintegrable _),
    hW, trace_real_smul L v b j (L^2) ((2 : ℂ) • U) (hintegrable _),
    hsmul (referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • U)),
    smul_comm (↑(r+1) : ℂ) ((L : ℂ)^2) K, ← smul_add] at H
  have hL₂ : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')
  have H' := congrArg (fun μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ => ((L : ℂ)^2)⁻¹ • μ) H
  change ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • ((↑(r+1) : ℂ) • K)) =
    ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • (referenceUV_torusSourcePairTrace L v b j ((2 : ℂ) • U) + Q)) at H'
  have hcancel (μ : VectorMeasure ((Fin 4 ⊕ Fin 0) → ℝ × ℝ) ℂ) :
      ((L : ℂ)^2)⁻¹ • ((L : ℂ)^2 • μ) = μ := by
    rw [← mul_smul, inv_mul_cancel₀ hL₂, one_smul]
  simpa only [hcancel] using H'

end TiltedIsing.Impl.Reference
