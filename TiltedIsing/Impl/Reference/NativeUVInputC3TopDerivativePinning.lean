-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3TopSourceSplitPinned
public import TiltedIsing.Impl.RG.ReferenceUVTorusTraceMultidegree
import TiltedIsing.Impl.Reference.NativeUVInputC3TopPinnedReadout
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopOccupiedBlock
import all TiltedIsing.Impl.Reference.NativeUVInputC3PlacedVariation
import all TiltedIsing.Impl.RG.ReferenceUVTorusRestoredTrace
import Mathlib.Tactic

/-! # Pinning the transported coupling derivative and its trace -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG

/-- The trace of the restored opposite-source coefficient, pinned at an
output slot, gives the actual trace of the pinned family. The marked
sources are deleted only after inserting the potential, and the sole
normalization is the area of the common translation. -/
theorem nativeUVC3TopCoefficientTrace_eq_pinnedFullTrace
    {r q f : ℕ} (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool)
    (j k : Fin f ⊕ Fin q) :
    let v := nativeUVTorusPotential L width hL hw
    let χ' : Fin (q+2) → Bool := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let R := ((q+2).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ) •
      nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' α (referenceUV_keepSourcePair j)
    referenceUV_torusSourcePairTrace L v χ k
      (((q+2).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ) •
        nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair k)) =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusSourcePairTrace L v χ j R) := by
  intro v χ' R
  have : Nonempty (Fin (r+(q+2))) := ⟨⟨0, by omega⟩⟩
  let a := ((q+2).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ)
  let W := a • nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair k)
  let F := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) =>
    (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
    v (referenceUV_sourcePairDisplacement L x)
  have hbound (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
      [IsFiniteMeasure μ.variation] : μ.Integrable F := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hv.continuousOn
    have hd : Measurable (referenceUV_sourcePairDisplacement (f := f) (q := q) L) :=
      (referenceUV_toSquareTorus_measurable L).comp
        ((measurable_pi_apply _).sub (measurable_pi_apply _))
    let c : ℂ := (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
      (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ)
    have hg : Measurable F := measurable_const.mul (hv.measurable.comp hd)
    apply Integrable.of_bound hg.aestronglyMeasurable (‖c‖ * C)
    filter_upwards with x
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hC _ (Set.mem_univ _)) (norm_nonneg _))
  have := topFullCoefficient_finiteVariation (r := r) L hL v hv top h M χ' α
    (referenceUV_keepSourcePair j)
  have hR : IsFiniteMeasure R.variation := by unfold R; infer_instance
  have := topCoefficient_finiteVariation (r := r) L hL width hw hv top h M χ' α
    (referenceUV_keepSourcePair k)
  have hW : IsFiniteMeasure W.variation := by unfold W; infer_instance
  have harea : referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair k) R =
      (L^2 : ℝ) • W := by
    have hc (η : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) :
        (L^2 : ℝ) • η = (L : ℂ)^2 • η := by
      ext T hT
      simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
    unfold R W
    rw [hc, referenceUV_wrappedCoefficientReanchor_smul,
      nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv, smul_comm a]
    rfl
  change referenceUV_torusSourcePairTrace L v χ k W =
    ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L k
      (referenceUV_torusSourcePairTrace L v χ j R)
  rw [← referenceUV_torusSourcePairTrace_wrapReanchor_of_integrable L v hv.measurable χ j k R
    (hbound R), harea, trace_real_smul L v χ k (L^2) W (hbound W)]
  have hc (η : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ) :
      (L^2 : ℝ) • η = (L : ℂ)^2 • η := by
    ext T hT
    simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
  rw [hc, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL.ne')), one_smul]

/-- A restored derivative identity descends to the pinned coefficient
identity with the exact source-color multiplicities. The non-trace
term must descend by the same common Haar factor. -/
theorem nativeUVC3TopCoefficient_couplingDerivative_of_full
    {f q : ℕ} (r : ℕ) (L width : ℝ) [Fact (0 < L)] (hL : 0 < L) (hw : 0 < width)
    (top : NativeUVC3TopDilation) (h M : ℕ) (hv : Continuous (nativeUVTorusPotential L width hL hw))
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (j : Fin f ⊕ Fin q)
    (R S : VectorMeasure ((Fin f ⊕ Fin q) → ℝ × ℝ) ℂ)
    (hS : referenceUV_wrappedCoefficientReanchor L j R = (L : ℂ)^2 • S)
    (he :
      let v := nativeUVTorusPotential L width hL hw
      (↑(r+1) : ℂ) • nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M χ α j =
        referenceUV_restoredLabeledSourceTrace L v (nativeUVC3TopFullCoefficient (r := r)
          L hL v top h M (Fin.addCases χ (fun i : Fin 2 => decide (i = 0))) α
            (referenceUV_keepSourcePair j)) + R) :
    let v := nativeUVTorusPotential L width hL hw
    let a := q.choose (Finset.univ.filter fun i => χ i = true).card
    ((a : ℂ) * (↑(r+1) : ℂ)) • nativeUVC3TopCoefficient L width hL hw top h M (r+1) χ α j =
      let χ' := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
      let b := (q+2).choose (Finset.univ.filter fun i => χ' i = true).card
      referenceUV_torusSourcePairTrace L v χ j
        ((b : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair j)) +
      (a : ℂ) • S := by
  intro v a
  have : Nonempty (Fin (r+(q+2))) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin ((r+1)+q)) := ⟨⟨0, by omega⟩⟩
  let χ' : Fin (q+2) → Bool := fun i => Fin.addCases χ (fun i : Fin 2 => decide (i = 0)) i
  let b := (q+2).choose (Finset.univ.filter fun i => χ' i = true).card
  let W := nativeUVC3TopFullCoefficient (r := r) L hL v top h M χ' α (referenceUV_keepSourcePair j)
  let B := nativeUVC3TopFullCoefficient (r := r+1) L hL v top h M χ α j
  let wrap := referenceUV_wrappedCoefficientReanchor L j
  have : IsFiniteMeasure W.variation :=
    topFullCoefficient_finiteVariation L hL v hv top h M χ' α _
  have ht := nativeUVC3TopCoefficientTrace_eq_pinnedFullTrace
    (r := r) L width hL hw top h M hv χ α j j
  change referenceUV_torusSourcePairTrace L v χ j
      ((b : ℂ) • nativeUVC3TopCoefficient L width hL hw top h M r χ' α (referenceUV_keepSourcePair j)) =
    ((L : ℂ)^2)⁻¹ • wrap (referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • W)) at ht
  have hp := referenceUV_restoredLabeledSourceTrace_wrap_multidegree L v hv χ j W
  change (a : ℂ) • wrap (referenceUV_restoredLabeledSourceTrace L v W) =
    wrap (referenceUV_torusSourcePairTrace L v χ j ((b : ℂ) • W)) at hp
  have hb : wrap B = (L : ℂ)^2 • nativeUVC3TopCoefficient L width hL hw top h M (r+1) χ α j :=
    nativeUVC3TopFullCoefficient_wrapped_eq_pinned L hL v hv χ α top h M j j
  have hne : (L : ℂ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hL.ne')
  change (↑(r+1) : ℂ) • B = referenceUV_restoredLabeledSourceTrace L v W + R at he
  have H := congrArg (fun ν => (a : ℂ) • wrap ν) he
  change (a : ℂ) • referenceUV_wrappedCoefficientReanchor L j ((↑(r+1) : ℂ) • B) = _ at H
  rw [referenceUV_wrappedCoefficientReanchor_smul, map_add, smul_add, hp, hb, hS] at H
  have H' := congrArg (((L : ℂ)^2)⁻¹ • ·) H
  have hmul : ((L : ℂ)^2)⁻¹ * ((a : ℂ) * ((↑(r+1) : ℂ) * (L : ℂ)^2)) =
      (a : ℂ) * (↑(r+1) : ℂ) := by
    calc
      _ = (((L : ℂ)^2)⁻¹ * (L : ℂ)^2) * ((a : ℂ) * (↑(r+1) : ℂ)) := by ac_rfl
      _ = _ := by rw [inv_mul_cancel₀ hne, one_mul]
  have hmul' : ((L : ℂ)^2)⁻¹ * ((a : ℂ) * (L : ℂ)^2) = (a : ℂ) := by
    rw [mul_comm (a : ℂ), ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  simpa only [smul_add, ← smul_assoc, smul_eq_mul, hmul, hmul', ← ht] using H'

end TiltedIsing.Impl.Reference
