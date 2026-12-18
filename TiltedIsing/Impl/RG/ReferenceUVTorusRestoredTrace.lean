-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceUVTorusShellAnchoring
public import TiltedIsing.Impl.RG.ReferenceUVTorusTraceReanchor
import Mathlib.Tactic

/-! # Restoring and pinning the actual opposite-source trace -/

public section

open MeasureTheory
open scoped ENNReal

namespace TiltedIsing.Impl.RG

private theorem trace_real_smul {f q : ℕ}
    (L : ℝ) (v : ReferenceUVSquareTorus L → ℂ) (χ : Fin q → Bool)
    (j : Fin f ⊕ Fin q) (c : ℝ)
    (μ : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ)
    (hi : μ.Integrable fun x =>
      (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
      (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
      v (referenceUV_sourcePairDisplacement L x)) :
    referenceUV_torusSourcePairTrace L v χ j (c • μ) =
      c • referenceUV_torusSourcePairTrace L v χ j μ := by
  let F := fun (x : (Fin f ⊕ Fin (q+2)) → ℝ × ℝ) =>
    (((Finset.univ.filter (fun i => χ i = true)).card + 1 : ℕ) : ℂ) *
    (((Finset.univ.filter (fun i => χ i = false)).card + 1 : ℕ) : ℂ) *
    v (referenceUV_sourcePairDisplacement L x)
  have hi' : (c • μ).Integrable F := by
    change Integrable F (c • μ).variation
    rw [VectorMeasure.variation_smul]
    exact hi.smul_measure (by simp)
  ext T hT
  rw [smul_apply, referenceUV_torusSourcePairTrace_apply L v χ j _ T hT F rfl hi',
    referenceUV_torusSourcePairTrace_apply L v χ j _ T hT F rfl hi,
    VectorMeasure.restrict_smul, VectorMeasure.integral_smul_vectorMeasure]

/-- The trace of the restored opposite-source coefficient, pinned at an
output slot, gives the actual trace of the pinned family. The marked
sources are deleted only after inserting the potential, and the sole
normalization is the area of the common translation. -/
theorem referenceUV_torusCoefficientTrace_eq_pinnedRestoredTrace
    {r q f : ℕ} (L : ℝ) [Fact (0 < L)] (hL : 0 < L)
    (v : ReferenceUVSquareTorus L → ℂ) (hv : Continuous v)
    (χ : Fin q → Bool) (α : Fin f → Bool × Bool) (M : ℕ) (h : ℤ) (n : ℕ)
    (j k : Fin f ⊕ Fin q) :
    let χ' : Fin (q+2) → Bool := Fin.addCases χ (fun i : Fin 2 => decide (i = 0))
    let R := ( (q+2).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ) •
      referenceUV_torusRestoredCoefficient (r := r) L hL v χ' α M h n (referenceUV_keepSourcePair j)
    referenceUV_torusCoefficientTrace (r := r) L hL v χ α M h n k =
      ((L : ℂ)^2)⁻¹ • referenceUV_wrappedCoefficientReanchor L k
        (referenceUV_torusSourcePairTrace L v χ j R) := by
  intro χ' R
  have : Nonempty (Fin (r+(q+2))) := ⟨⟨0, by omega⟩⟩
  let a := ((q+2).choose (Finset.univ.filter fun i => χ' i = true).card : ℂ)
  let W := referenceUV_torusCoefficientMultidegree (r := r) L hL v χ' α M h n
    (referenceUV_keepSourcePair k)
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
  have := referenceUV_torusRestoredCoefficient_finiteVariation (r := r) L hL v hv χ' α M h n
    (referenceUV_keepSourcePair j)
  have hR : IsFiniteMeasure R.variation := by unfold R; infer_instance
  have := referenceUV_torusCoefficient_finiteVariation (r := r) L hL v χ' α M h n
    (referenceUV_keepSourcePair k)
  have hW : IsFiniteMeasure W.variation := by unfold W referenceUV_torusCoefficientMultidegree; infer_instance
  have harea : referenceUV_wrappedCoefficientReanchor L (referenceUV_keepSourcePair k) R =
      (L^2 : ℝ) • W := by
    have hc (η : VectorMeasure ((Fin f ⊕ Fin (q+2)) → ℝ × ℝ) ℂ) :
        (L^2 : ℝ) • η = (L : ℂ)^2 • η := by
      ext T hT
      simp only [smul_apply, Complex.real_smul, Complex.ofReal_pow, smul_eq_mul]
    unfold R W referenceUV_torusCoefficientMultidegree
    rw [hc, referenceUV_wrappedCoefficientReanchor_smul,
      referenceUV_torusRestoredCoefficient_wrapped_eq_pinned L hL v hv, smul_comm a]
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

end TiltedIsing.Impl.RG
