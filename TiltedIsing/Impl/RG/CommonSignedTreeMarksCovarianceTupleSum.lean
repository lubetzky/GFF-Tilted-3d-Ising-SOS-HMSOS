-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksColorDerivative
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksInheritedDatumDerivative

import TiltedIsing.Impl.RG.CommonSignedTreeMarksPolynomialExhaustion
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksFullDatumPath
import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Covariance differentiation and summation over ordinary child addresses -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open scoped ENNReal BigOperators
open Metric Filter

/-- A fresh covariance mark at a fixed canonical datum can be reassembled
over the actual ordered child tuples. Absolute convergence at the original
finite interpolation nodes follows from multilinearity and the incoming
norms. There is no summability assumption on the differentiated tuple family. -/
theorem signedCovarianceDatumCoefficient_tsum_children_of_finiteMass
    {p : Fin 2 → ℝ × ℝ} {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (g dg : JetKernelOneStepPairingData p) (Q : JetKernelTreeNormParameters) (c₁ cΓ d : ℝ)
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    (I : Fin (r + 1) → Type) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt Q.κ Q.ρ Q.s) < ⊤)
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    let C (u : (i : Fin (r + 1)) → I i) :=
      signedCovarianceDatumCoefficient a g dg Q.s cΓ (fun i => K i (u i)) (n + 2) α x
    Summable (fun u => ‖C u‖) ∧
      (∑' u, C u) = signedCovarianceDatumCoefficient a g dg Q.s cΓ
        (fun i => JetKernel.tsum (K i)) (n + 2) α x := by
  intro C
  let X := (i : Fin (r + 1)) → I i
  let P := coefficientRgPretrimParameters Q
  let A (i : Fin (r + 1)) (t : I i) : JetKernelFiniteInputSpace p Q :=
    ⟨K i t, (ENNReal.le_tsum t).trans_lt (hK i)⟩
  let B (u : X) (θ : ℂ) :=
    (jetPropagatorMarkNormalizedDatum a g dg (fun i => K i (u i)) 1 θ).value (n + 2) α x
  let v := jetPropagatorMarkNodes d a.pairs
  have hv := jetPropagatorMarkNodes_injective d a.pairs hd
  have hnode j := jetPropagatorMarkNodes_norm_le d a.pairs hd j
  have hA (i : Fin (r + 1)) : Summable (fun t => ‖A i t‖) :=
    ENNReal.summable_toReal (hK i).ne
  have hfinite (i : Fin (r + 1)) (t : I i) : (K i t).FiniteAt Q.κ Q.ρ Q.s := (A i t).property
  have hprod : Summable (fun u : X => ∏ i, ‖A i (u i)‖) := by
    have hs (i : Fin (r + 1)) : Summable (fun t => ‖((‖A i t‖ : ℝ) : ℂ)‖) := by
      simpa only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using hA i
    simpa only [norm_prod, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)] using
      (jetKernelTree_finPi_product_hasSum (r + 1) I (fun i t => ((‖A i t‖ : ℝ) : ℂ)) hs).1
  have hB (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) : Summable (fun u : X => B u θ) := by
    let Sθ := S.perturb T hd θ hθ
    obtain ⟨M, hM⟩ := exists_continuousFullDatum Q Sθ a 1 one_ne_zero
    let ev := jetKernelTreeFullCoefficientCLM (p := p) P n α x
    have he (u : X) : ev (M fun i => A i (u i)) = B u θ := by
      change (M fun i => A i (u i)).val.value (n + 2) α x = _
      rw [hM, Sθ.vertexNormalized_apply]
      rfl
    apply Summable.of_norm
    apply (hprod.mul_left (‖ev‖ * ‖M‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro u
    rw [← he u, mul_assoc]
    exact (ev.le_opNorm _).trans (mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _))
  have hpoly (u : X) : ∃ F : Polynomial ℂ,
      F.degree < Fintype.card (Fin (a.pairs + 1)) ∧ ∀ θ, F.eval θ = B u θ := by
    obtain ⟨F, hF, he⟩ := jetPropagatorMark_colorContraction_polynomial a g dg Q.κ Q.ρ Q.s c₁ cΓ d
      S T hd Q.rho_pos (fun i => K i (u i)) (fun i => hfinite i (u i)) v hv hnode (n + 2) α x
    refine ⟨Polynomial.C ((r + 1).factorial : ℂ)⁻¹ * F, ?_, ?_⟩
    · simpa only [Fintype.card_fin] using (jetPropagatorMark_degree_C_mul_le _ F).trans_lt hF
    · intro θ
      simp only [Polynomial.eval_mul, Polynomial.eval_C, he, B, jetPropagatorMarkNormalizedDatum,
        JetKernel.normalize, JetKernel.smul, inv_one, one_pow, one_mul]
  choose F hF he using hpoly
  have hnodes (j : Fin (a.pairs + 1)) : Summable (fun u => (F u).eval (v j)) := by
    simp only [he]
    exact hB (v j) (hnode j)
  obtain ⟨habs, hder⟩ := polynomial_hasDerivAt_tsum_of_node_summable v hv F hF hnodes
  have hpoint (u : X) : (F u).derivative.eval 0 = C u := by
    have hp := ((F u).hasDerivAt (0 : ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun θ => (he u θ).symm))
    exact hp.unique (normalizedDatum_hasDerivAt_signedCovarianceCoefficient a g dg Q.κ Q.ρ Q.s
      c₁ cΓ d S T hd Q.rho_pos (fun i => K i (u i)) (fun i => hfinite i (u i)) (n + 2) α x)
  simp only [hpoint] at habs hder
  refine ⟨habs, ?_⟩
  let K₀ (i : Fin (r + 1)) := JetKernel.tsum (K i)
  have hK₀ (i : Fin (r + 1)) : (K₀ i).FiniteAt Q.κ Q.ρ Q.s :=
    (JetKernel.tsum_normAt_le (K i) Q.κ Q.ρ Q.s).trans_lt (hK i)
  have hval (θ : ℂ) (hθ : ‖θ‖ ≤ d⁻¹) :
      (∑' u, (F u).eval θ) = (jetPropagatorMarkNormalizedDatum a g dg K₀ 1 θ).value (n + 2) α x := by
    let Sθ := S.perturb T hd θ hθ
    have hr := Sθ.vertex_tsum Q.ρ Q.rho_pos a I K hK
    have he' := congrArg (fun L : JetKernel p =>
      (L.smul ((r + 1).factorial : ℂ)⁻¹).normalize 1) hr
    rw [jetKernelTree_smul_tsum, JetKernel.normalize_tsum] at he'
    simp only [he]
    exact congrArg (fun L : JetKernel p => L.value (n + 2) α x) he'.symm
  have hder' := hder.congr_of_eventuallyEq (by
    filter_upwards [ball_mem_nhds (0 : ℂ) (inv_pos.mpr hd)] with θ hθ
    exact (hval θ (by simpa only [mem_ball, dist_zero_right] using (le_of_lt (mem_ball.mp hθ)))).symm)
  exact hder'.unique (normalizedDatum_hasDerivAt_signedCovarianceCoefficient a g dg Q.κ Q.ρ Q.s
    c₁ cΓ d S T hd Q.rho_pos K₀ hK₀ (n + 2) α x)

end TiltedIsing.Impl.RG.Packet3
