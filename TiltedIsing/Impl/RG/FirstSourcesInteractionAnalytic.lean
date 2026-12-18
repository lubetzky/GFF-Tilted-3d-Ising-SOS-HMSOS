-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstSourcesInteractionIdentification
public import TiltedIsing.Impl.RG.FirstSourcesWindowNormal
import Mathlib.Tactic

/-! # Joint source analyticity with the interaction-window restriction

Step 6 of the proof of Proposition 5.12 [`st:first-sources`]; Theorem 5.13 [`thm:bulk-first-step`]. The retention predicate depends only
on interaction supports, never on source positions or source values.
-/

@[expose] public section
open Classical
open scoped BigOperators Topology NNReal
namespace TiltedIsing.Impl.RG
open Grassmann Lozenge Dimers

/-- Multilinearity survives the interaction-only restriction. -/
theorem firstSourceInteractionWindow_mul_coefficient
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (J : Finset FirstSourceEdge) (coefficient factor : FirstSourceFiniteInput J → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (fun p => factor p * coefficient p) window i U =
    (∏ v, factor (i.2 v)) * firstSourceInteractionWindowCoefficient L T D ζ radius c site
      J coefficient window i U := by
  unfold firstSourceInteractionWindowCoefficient
  split_ifs
  · unfold firstSourceCombinedLogCoefficient
    change (monomialBasis d).coord U (firstSourceCombinedCumulant L T D ζ radius c site
      (firstSourceFiniteInputMap J ∘ i.2) (fun v => factor (i.2 v)*coefficient (i.2 v))) / _ = _
    rw [firstSourceCombinedCumulant_mul_coefficient,map_smul,smul_eq_mul,mul_div_assoc]
    rfl
  · simp

/-- Actual mixed Gaussian coefficients factor into their bare Gaussian
coefficient and original vertex source factors, before resummation. -/
theorem firstSourceInteractionWindow_eq_bare_factors
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c : ℝ) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window i U =
    (∏ v, firstSourceInputFactor A Afree (firstSourceFiniteInputMap J (i.2 v))) *
      firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U := by
  have hc : firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J =
      fun p => firstSourceInputFactor A Afree (firstSourceFiniteInputMap J p) *
        firstSourceBareCoefficient Q D.weights twist J (firstSourceFiniteInputMap J p) := by
    funext p
    exact firstSourceCombinedCoefficient_eq_bare Q D.weights twist J A Afree _
  rw [hc]
  exact firstSourceInteractionWindow_mul_coefficient L T D ζ radius c site J _ _ window i U

/-- The norm of the positive-source Gaussian coefficient is exactly the
bare coefficient norm times the positive vertex envelope, without an
inequality that could lose a pure-source smallness factor. -/
theorem firstSourceInteractionWindow_constant_norm
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 ≤ R) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
        (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖ =
    ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceBareCoefficient Q D.weights twist J ∘ firstSourceFiniteInputMap J) window i U‖ *
      ∏ v, firstSourceInputMajorant R (firstSourceFiniteInputMap J (i.2 v)) := by
  rw [firstSourceInteractionWindow_eq_bare_factors,norm_mul,norm_prod]
  simp only [firstSourceInputFactor_constant,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (firstSourceInputMajorant_nonneg hR _)]
  ring

/-- Exact normalized multiplier formula for the physical window
coefficient. The same support restriction and logarithmic factorial
occur on both sides. -/
theorem firstSourceInteractionWindow_eq_activity
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 < R) {d : ℕ} (site : Fin d → ℤ × ℤ)
    (twist : Fin 3 → ℂ) (J : Finset FirstSourceEdge)
    (A : (HexVertex × HexVertex) → ℂ) (Afree : FirstSourceEdge → ℂ)
    (window : Finset HexVertex) (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J))
    (U : Finset (Fin (2*d))) :
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) window i U =
    (∏ v, firstSourceMixedMultiplier R A Afree (firstSourceFiniteInputMap J (i.2 v))) *
      firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
          (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U := by
  unfold firstSourceInteractionWindowCoefficient
  split_ifs
  · unfold firstSourceCombinedLogCoefficient
    have he : (firstSourceCombinedCoefficient Q D.weights twist A J Afree ∘ firstSourceFiniteInputMap J) ∘ i.2 =
        fun v => firstSourceMixedMultiplier R A Afree (firstSourceFiniteInputMap J (i.2 v)) *
          firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J (fun _ => (R : ℂ))
            (firstSourceFiniteInputMap J (i.2 v)) := by
      funext v
      exact (firstSourceMixedMultiplier_mul_coefficient Q D.weights twist R hR J A Afree _).symm
    rw [he,firstSourceCombinedCumulant_mul_coefficient,map_smul,smul_eq_mul,mul_div_assoc]
    rfl
  · simp

set_option backward.isDefEq.respectTransparency false in
/-- Joint analyticity for fixed actual first-integration data, from the
constant-source canonical envelope. No second parameter choice is needed. -/
theorem firstSourceInteractionWindow_jointAnalytic_of_majorant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 < R)
    {dout : ℕ} (site : Fin dout → ℤ × ℤ) (twist : Fin 3 → ℂ)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) (U : Finset (Fin (2*dout)))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ) (Afree : FirstSourceEdge → E →L[ℂ] ℂ)
    (hA : ∀ e, ‖A e‖ ≤ 1) (hfree : ∀ e, ‖Afree e‖ ≤ 1)
    (hs : Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
          (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖)) :
    AnalyticOnNhd ℂ (fun y => ∑' i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J),
      firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
          (fun e => Afree e y) ∘ firstSourceFiniteInputMap J) window i U) (Metric.ball 0 R) := by
  let I := FirstTreeInputTupleIndex (FirstSourceFiniteInput J)
  let input := firstSourceFiniteInputMap J
  let m := fun i : I => i.1+1
  let l := fun (i : I) (v : Fin (m i)) => firstSourceInputLinearForm A Afree (input (i.2 v))
  let pure := fun (i : I) (v : Fin (m i)) => firstSourceIsPure (input (i.2 v))
  let X := fun i : I => firstSourceInteractionWindowCoefficient L T D ζ radius c site J
    (firstSourceBareCoefficient Q D.weights twist J ∘ input) window i U
  have hmoment : Summable (fun i : I => ‖X i‖ * ∏ v,
      if pure i v then Real.exp (R*‖l i v‖)-1 else Real.exp (R*‖l i v‖)) := by
    apply hs.of_nonneg_of_le
    · intro i
      apply mul_nonneg (norm_nonneg _)
      apply Finset.prod_nonneg
      intro v hv
      split_ifs
      · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
      · exact (Real.exp_pos _).le
    · intro i
      rw [firstSourceInteractionWindow_constant_norm Q L T D ζ radius c R hR.le site twist J window i U]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply Finset.prod_le_prod₀
      · intro v hv
        split_ifs
        · exact sub_nonneg.mpr (Real.one_le_exp (by positivity))
        · exact (Real.exp_pos _).le
      · intro v hv
        exact firstSourceInputLinearForm_majorant_le A Afree hA hfree R hR.le _
  have hh := firstSourceMixedJoint_analytic_of_envelope m l pure X ⟨R,hR.le⟩ hR hmoment
  have hspace : (NormedField.toNormedSpace : NormedSpace ℂ ℂ) =
      (CommCStarAlgebra.toNonUnitalCommCStarAlgebra ℂ).toNonUnitalCStarAlgebra.toNormedSpace := by
    ext z w <;> rfl
  rw [hspace] at hh
  have heq (i : I) (y : E) :
      firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e y) J
          (fun e => Afree e y) ∘ input) window i U = firstSourceMixedJointTerm m l pure X i y := by
    rw [firstSourceInteractionWindow_eq_bare_factors]
    rw [mul_comm]
    change X i * (∏ v, firstSourceInputFactor (fun e => A e y) (fun e => Afree e y)
      (input (i.2 v))) = X i * (∏ v, if pure i v then Complex.exp (l i v y)-1 else Complex.exp (l i v y))
    congr 1
    apply Finset.prod_congr rfl
    intro v hv
    exact firstSourceInputFactor_linear A Afree _ y
  intro y hy
  have hy' : y ∈ Metric.ball (0 : E) ((⟨R,hR.le⟩ : ℝ≥0) : ℝ) := by
    simpa only [NNReal.coe_mk] using hy
  have hanalytic := hh y hy'
  simpa only [← heq,I,input] using hanalytic

set_option backward.isDefEq.respectTransparency false in
/-- The same constant-source majorant proves joint termwise Fréchet
differentiation on every smaller ball, for the original tuple terms. -/
theorem firstSourceInteractionWindow_termwise_fderiv_of_majorant
    {Ξ : Type} [TopologicalSpace Ξ] {F : RGAdmissible Ξ} {β : ℝ} {hβ : β ∈ F.betaRange}
    {ξ : Ξ} {hξ : ξ ∈ F.parameterRange} (Q : RGCoefficientSplitCertificate F β hβ ξ hξ)
    (L : ℕ+) (T : Dimers.PlaneHoneycombMatching) (D : FirstIntegrationCutoff)
    (ζ : ℝ × ℝ → ℂ) (radius c R : ℝ) (hR : 0 < R)
    {dout : ℕ} (site : Fin dout → ℤ × ℤ) (twist : Fin 3 → ℂ)
    (J : Finset FirstSourceEdge) (window : Finset HexVertex) (U : Finset (Fin (2*dout)))
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : (HexVertex × HexVertex) → E →L[ℂ] ℂ) (Afree : FirstSourceEdge → E →L[ℂ] ℂ)
    (hA : ∀ e, ‖A e‖ ≤ 1) (hfree : ∀ e, ‖Afree e‖ ≤ 1)
    (hs : Summable (fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
      ‖firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
          (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U‖))
    (s : ℝ) (hspos : 0 < s) (hsR : s < R) (y : E) (hy : ‖y‖ < s) :
    let Y := fun (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J)) (z : E) =>
      firstSourceInteractionWindowCoefficient L T D ζ radius c site J
        (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e z) J
          (fun e => Afree e z) ∘ firstSourceFiniteInputMap J) window i U
    HasSum (fun i => fderiv ℂ (Y i) y) (fderiv ℂ (fun z => ∑' i, Y i z) y) := by
  dsimp only
  let base := fun i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J) =>
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceCombinedCoefficient Q D.weights twist (fun _ => (R : ℂ)) J
        (fun _ => (R : ℂ)) ∘ firstSourceFiniteInputMap J) window i U
  let Y := fun (i : FirstTreeInputTupleIndex (FirstSourceFiniteInput J)) (z : E) =>
    firstSourceInteractionWindowCoefficient L T D ζ radius c site J
      (firstSourceCombinedCoefficient Q D.weights twist (fun e => A e z) J
        (fun e => Afree e z) ∘ firstSourceFiniteInputMap J) window i U
  have hm (p : FirstSourceCombinedInput) : Differentiable ℂ (fun z : E =>
      firstSourceMixedMultiplier R (fun e => A e z) (fun e => Afree e z) p) := by
    cases p with
    | inl p =>
      change Differentiable ℂ (fun z : E => (∏ e ∈ rgPlanarPatternEdges p.1,
        Complex.exp (A e z)) / (Real.exp (R*(rgPlanarPatternSize p.1 : ℝ)) : ℂ))
      simp only [div_eq_mul_inv]
      apply Differentiable.mul_const
      intro z
      exact (HasFDerivAt.finsetProd (fun e _ => (A e).hasFDerivAt.cexp)).differentiableAt
    | inr e =>
      change Differentiable ℂ (fun z : E => (Complex.exp (Afree e z)-1) / _)
      simp only [div_eq_mul_inv]
      exact ((Afree e).differentiable.cexp.sub_const 1).mul_const _
  have he (i) (z : E) : Y i z = (∏ v,
      firstSourceMixedMultiplier R (fun e => A e z) (fun e => Afree e z)
        (firstSourceFiniteInputMap J (i.2 v))) * base i :=
    firstSourceInteractionWindow_eq_activity Q L T D ζ radius c R hR site twist J _ _ window i U
  have hd (i) : Differentiable ℂ (Y i) := by
    have hp : Differentiable ℂ (fun z : E => ∏ v,
        firstSourceMixedMultiplier R (fun e => A e z) (fun e => Afree e z)
          (firstSourceFiniteInputMap J (i.2 v))) := by
      intro z
      exact (HasFDerivAt.finsetProd (fun v _ =>
        (hm (firstSourceFiniteInputMap J (i.2 v)) z).hasFDerivAt)).differentiableAt
    have h := hp.mul_const (base i)
    simpa only [← he] using h
  have hb (i) (z : E) (hz : ‖z‖ < R) : ‖Y i z‖ ≤ ‖base i‖ := by
    rw [he,norm_mul,norm_prod]
    have hp : (∏ v, ‖firstSourceMixedMultiplier R (fun e => A e z) (fun e => Afree e z)
        (firstSourceFiniteInputMap J (i.2 v))‖) ≤ 1 := by
      apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      intro v hv
      apply firstSourceMixedMultiplier_norm_le R hR _ _ J
      · intro e
        exact ((A e).le_opNorm z).trans ((mul_le_mul_of_nonneg_right (hA e) (norm_nonneg _)).trans
          (by simpa using hz.le))
      · intro e he
        exact ((Afree e).le_opNorm z).trans ((mul_le_mul_of_nonneg_right (hfree e) (norm_nonneg _)).trans
          (by simpa using hz.le))
    exact (mul_le_mul_of_nonneg_right hp (norm_nonneg (base i))).trans_eq (one_mul _)
  exact firstSourceNormal_termwise_fderiv Y (fun i => ‖base i‖) hs (fun _ => norm_nonneg _)
    hd R s hspos hsR hb y hy

end TiltedIsing.Impl.RG
