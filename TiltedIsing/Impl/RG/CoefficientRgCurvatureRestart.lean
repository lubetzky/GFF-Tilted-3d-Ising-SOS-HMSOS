-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPropagatorMarksSuffixCauchy
import TiltedIsing.Impl.RG.CoefficientRgCurvatureSampledOneStep
public import TiltedIsing.Impl.RG.JetKernelCalculusConstantChoice
import TiltedIsing.Impl.RG.JetKernelSharpCarrySplit
import TiltedIsing.Impl.RG.JetKernelPropagatorMarksPropositionFour
import Mathlib.Tactic

/-! # The normalized sampled restart after a curvature mark -/

public section

namespace TiltedIsing.Impl.RG

open Filter Metric
open scoped Topology ENNReal

private theorem curvatureRestart_cauchy
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : ℂ → E) {d R : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2)
    (hP : DiffContOnCl ℂ P (ball 0 d⁻¹))
    (hbP : ∀ u, ‖u‖ ≤ d⁻¹ → ‖P u‖ ≤ R) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    ∃ v, HasDerivAt P v (t : ℂ) ∧ ‖v‖ ≤ 2 * d * R := by
  have ht' : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have hrad : 1 + (2 * d)⁻¹ ≤ d⁻¹ := by
    rw [← one_div (2 * d), ← one_div d]
    apply (le_div_iff₀ hd).mpr
    rw [add_mul, one_mul, show (1 / (2 * d)) * d = (1 / 2 : ℝ) by field_simp]
    linarith
  have hmap : Set.MapsTo (fun u : ℂ => (t : ℂ) + u) (ball 0 (2 * d)⁻¹) (ball 0 d⁻¹) := by
    intro u hu
    rw [mem_ball_zero_iff] at hu ⊢
    exact (norm_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt ht' hu).trans_le hrad)
  have hline : Differentiable ℂ (fun u : ℂ => (t : ℂ) + u) := by fun_prop
  have hf := hP.comp hline.diffContOnCl hmap
  have hb := jetPropagatorMark_cauchy_of_bound (fun u : ℂ => P ((t : ℂ) + u))
    (2 * d) R (by positivity) hf (fun u hu => hbP _ ((norm_add_le _ _).trans
      ((add_le_add ht' (by simpa only [mem_closedBall_zero_iff] using sphere_subset_closedBall hu)).trans hrad)))
  have htball : (t : ℂ) ∈ ball 0 d⁻¹ := by
    simpa only [add_zero] using hmap (show (0 : ℂ) ∈ ball 0 (2 * d)⁻¹ from mem_ball_self (by positivity))
  have hp := (hP.differentiableAt isOpen_ball htball).hasDerivAt
  have hshift := HasDerivAt.comp_const_add (t : ℂ) 0 (by simpa only [add_zero] using hp)
  rw [hshift.deriv] at hb
  exact ⟨_, hp, hb⟩

/-- The contracted kernel is finite at the output scale under the
ordinary one-step reserve. -/
theorem coefficientRgCurvatureBeta_finiteAt
    {p : Fin 2 → ℝ × ℝ} (C : JetFlowConstants)
    (g : ℕ → JetKernelOneStepPairingData p) (k : ℕ) (s : ℝ) (hs : 0 < s)
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (V : JetKernel p) {x : ℝ} (hx : 0 ≤ x)
    (S : JetKernelTreeShellControl (g k) C.κ s C.c₁ C.cΓ)
    (hV : V.normAt C.κ C.ρ s ≤ ENNReal.ofReal x) (hsmall : (C.c₁ / C.cΓ) * x ≤ 1) :
    ((jetKernelCanonicalIntegration g).betaKernel k ζ V).FiniteAt C.κ C.ρ (s / 2) := by
  have hρ := zero_lt_one.trans_le C.rho_ge_one
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have h := jetKernelOneStep_le_self_constant 0
    norm_num at h
    linarith
  have hres : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1 := by
    have hn := jetSharp_normalization_reserve ζ hζ
    linarith [C.gram_reserve]
  exact JetKernel.finiteAt_half_of_pretrimNorm_lt_top C.κ_pos.le hs.le
    (((jetKernelCanonicalIntegration g).betaKernel_pretrimNorm_bound_of_oneStepNormEstimate
      k C.κ C.ρ s C.c₁ C.cΓ jetKernelOneStepSelfConstant (1 / 96) ζ
      (S.oneStepEstimate C.ρ (1 / 96) ζ hρ (by norm_num)) hζ hres hs.le hCs
      V x hx hV (div_pos C.c₁_pos C.cΓ_pos).le hsmall).trans_lt ENNReal.ofReal_lt_top)

private theorem curvatureRestart_trim
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p)
    (C : JetFlowConstants) (D : InfraredShellData) (k : ℕ) (hdₛ : JetSamplingKernel.Valid D (k + 1))
    (ζ : ℂ) (hζ : ‖ζ - 1‖ ≤ 1 / 96) (l : JetLocalCoefficients)
    (I : JetKernel p) (hIr : I.IsIrrelevant)
    (hIf : I.FiniteAt C.κ C.ρ (infraredScale D k)) :
    let V := (JetKernel.localize p (infraredScale D k) l).add I
    (G.betaKernel k ζ V).FiniteAt C.κ C.ρ (infraredScale D k / 2) →
    ((G.integration k V).normalize ζ).trim D (k + 1) =
      (I.normalize ζ).add ((G.betaKernel k ζ V).trim D (k + 1)) := by
  intro V hf
  have hs : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hρ := zero_lt_one.trans_le C.rho_ge_one
  let L := JetKernel.localize p (infraredScale D k) l
  have hca : (I.normalize ζ).FiniteAt C.κ C.ρ (infraredScale D k / 2) :=
    (hIr.carry_bound ζ hζ C.κ C.ρ (infraredScale D k) C.κ_pos.le hρ.le hs).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hIf)
  have hLf := JetKernel.normalize_localize_finiteAt p (infraredScale D k) l ζ C.κ C.ρ
    (infraredScale D k / 2)
  have he : (G.integration k V).normalize ζ =
      ((L.normalize ζ).add (I.normalize ζ)).add (G.betaKernel k ζ V) := by
    apply JetKernel.ext_value
    funext n labels sites
    simp only [JetKernelIntegration.integration, JetKernelIntegration.betaKernel, JetKernel.normalize,
      JetKernel.add, V, L, mul_add, add_assoc]
  rw [he, JetKernel.trim_add_of_finiteAt (hLf.add hca (half_pos hs).le) hf
      C.κ_pos hρ (half_pos hs) D (k + 1) hdₛ,
    JetKernel.trim_add_of_finiteAt hLf hca C.κ_pos hρ (half_pos hs) D (k + 1) hdₛ,
    JetKernel.trim_normalize_localize, (hIr.normalize ζ).trim_eq]
  apply JetKernel.ext_value
  funext n labels sites
  exact congrArg (· + _) (zero_add _)

/-- The actual normalized and trimmed one-step output is analytic in the
suffix chart. The unchanged irrelevant carry is included in its size,
and only the contracted part enters its derivative (the proof of Proposition 5.21 [`prop:conditional-beta-comparison`]).
The calculus constants accommodate twice the unmarked shell bounds. -/
theorem coefficientRgCurvatureRestart_of_shellControl
    [JetSamplingKernel] {p : Fin 2 → ℝ × ℝ}
    (C : JetFlowConstants) (bounds : JetFlowCalculusBounds C)
    (D : InfraredShellData) (k : ℕ) (hdₛ : JetSamplingKernel.Valid D (k + 1))
    (g Δg : JetKernelOneStepPairingData p) (ζ : ℂ)
    (l : JetLocalCoefficients) (I : JetKernel p)
    {d x a : ℝ} (hd : 0 < d) (hdhalf : d ≤ 1 / 2) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hζ : ‖ζ - 1‖ ≤ 1 / 96)
    (S : JetKernelTreeShellControl g C.κ (infraredScale D k) (C.c₁ / 2) (C.cΓ / 2))
    (T : JetKernelTreeShellControl Δg C.κ (infraredScale D k)
      (d * (C.c₁ / 2)) (d * (C.cΓ / 2)))
    (hsmall : (C.c₁ / C.cΓ) * x ≤ 1)
    (hIr : I.IsIrrelevant)
    (hI : I.normAt C.κ C.ρ (infraredScale D k) ≤ ENNReal.ofReal a)
    (hV : ((JetKernel.localize p (infraredScale D k) l).add I).normAt
      C.κ C.ρ (infraredScale D k) ≤ ENNReal.ofReal x) :
    let V := (JetKernel.localize p (infraredScale D k) l).add I
    let M := C.cR * (4 * jetKernelOneStepSelfConstant * (Real.sqrt C.cΓ / C.ρ) ^ 2 + 2)
    let Q := jetPropagatorMarkSuffixQ C D (k + 1)
    ∃ P : ℂ → JetKernelTreeFiniteSpace p Q,
      (∀ u, ‖u‖ ≤ d⁻¹ → (P u).val =
        (((jetKernelCanonicalIntegration (fun _ => g.perturb Δg u)).integration k V).normalize ζ).trim
          D (k + 1)) ∧
      (∀ u, ‖u‖ ≤ d⁻¹ → ‖P u‖ ≤ a + M * x) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ v,
        HasDerivAt P v (t : ℂ) ∧ ‖v‖ ≤ 2 * d * (M * x) := by
  intro V M Q
  have hout : Q.s = infraredScale D (k + 1) := by
    change infraredScale (jetPropagatorMarkShiftShell D (k + 1)) 0 = _
    rw [jetPropagatorMarkShiftShell_scale, Nat.add_zero]
  have hin : 2 * Q.s = infraredScale D k := by rw [hout, infraredScale_succ]; ring
  have hs : 0 < infraredScale D k := div_pos D.dStar.property (by positivity)
  have hζ₀ : ζ ≠ 0 := by
    intro h
    rw [h, zero_sub, norm_neg, norm_one] at hζ
    norm_num at hζ
  have hΓ : 2 * (C.cΓ / 2) = C.cΓ := by ring
  have h₁ : 2 * (C.c₁ / 2) = C.c₁ := by ring
  have hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt (2 * (C.cΓ / 2)) / Q.ρ) ≤ 1 := by
    rw [hΓ, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by positivity : 0 ≤ 2 * ‖ζ‖)]
    have hn := jetSharp_normalization_reserve ζ hζ
    change _ + 4 * (Real.sqrt C.cΓ / C.ρ) ≤ 1
    linarith [C.gram_reserve]
  have htrim (K : JetKernel p) : (K.trim D (k + 1)).normAt Q.κ Q.ρ Q.s ≤
      ENNReal.ofReal C.cR * K.pretrimNorm Q.κ Q.ρ (2 * Q.s) := by
    rw [hin, hout]
    exact bounds.trim_bound D k hdₛ p K
  have hS : JetKernelTreeShellControl g Q.κ (2 * Q.s) (C.c₁ / 2) (C.cΓ / 2) := by
    rw [hin]
    exact S
  have hT : JetKernelTreeShellControl Δg Q.κ (2 * Q.s) (d * (C.c₁ / 2)) (d * (C.cΓ / 2)) := by
    rw [hin]
    exact T
  have hV' : V.normAt Q.κ Q.ρ (2 * Q.s) ≤ ENNReal.ofReal x := by
    rw [hin]
    exact hV
  have hsmall' : (2 * (C.c₁ / 2) / (2 * (C.cΓ / 2))) * x ≤ 1 := by
    simpa only [h₁, hΓ] using hsmall
  have hCR : 0 ≤ C.cR := by linarith [bounds.cR_ge_one]
  obtain ⟨P₀, hP₀, hPe, hPn⟩ := coefficientRgCurvatureSampledOneStep_of_shellControl Q C.κ_pos g Δg
    (C.c₁ / 2) (C.cΓ / 2) d (1 / 96) x ζ hS hT hd hx hζ₀
    le_rfl hζ hreserve V hV' hsmall' D (k + 1) hdₛ C.cR hCR htrim
  have hcarry : (I.normalize ζ).normAt C.κ C.ρ Q.s ≤ ENNReal.ofReal a := by
    rw [hout, infraredScale_succ]
    have hq : (2 : ℝ) ^ (-(15 / 16 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    refine (hIr.carry_bound ζ hζ C.κ C.ρ (infraredScale D k)
      C.κ_pos.le Q.rho_pos.le hs).trans ?_
    calc
      _ ≤ (1 : ENNReal) * I.normAt C.κ C.ρ (infraredScale D k) :=
        mul_le_mul_left (ENNReal.ofReal_le_one.mpr hq) _
      _ ≤ _ := by rwa [one_mul]
  let A : JetKernelTreeFiniteSpace p Q :=
    ⟨I.normalize ζ, hIr.normalize ζ, hcarry.trans_lt ENNReal.ofReal_lt_top⟩
  have hA : ‖A‖ ≤ a := ENNReal.toReal_le_of_le_ofReal ha hcarry
  have hB (u : ℂ) (hu : ‖u‖ ≤ d⁻¹) : ‖P₀ u‖ ≤ M * x := by
    have hlin := jetPropagatorMark_oneStep_envelope_linear C.cR jetKernelOneStepSelfConstant
      (Real.sqrt C.cΓ / C.ρ) (C.c₁ / C.cΓ) x (by linarith [bounds.cR_ge_one]) hx hsmall
    have hn := hPn u hu
    rw [hΓ, h₁, show Q.ρ = C.ρ from rfl] at hn
    exact hn.trans (by simpa only [M, mul_assoc] using hlin)
  refine ⟨fun u => A + P₀ u, ?_, fun u hu => (norm_add_le _ _).trans (add_le_add hA (hB u hu)), ?_⟩
  · intro u hu
    let G := jetKernelCanonicalIntegration (fun _ => g.perturb Δg u)
    have hp : (P₀ u).val = (G.betaKernel k ζ V).trim D (k + 1) := by
      rw [hPe u hu]
      rfl
    have hgu : JetKernelTreeShellControl (g.perturb Δg u) C.κ (infraredScale D k) C.c₁ C.cΓ := by
      simpa only [h₁, hΓ] using S.perturb T hd u hu
    have hf := coefficientRgCurvatureBeta_finiteAt C (fun _ => g.perturb Δg u) k
      (infraredScale D k) hs ζ hζ V hx hgu hV hsmall
    change (I.normalize ζ).add (P₀ u).val = ((G.integration k V).normalize ζ).trim D (k + 1)
    rw [hp, curvatureRestart_trim G C D k hdₛ ζ hζ l I hIr (hI.trans_lt ENNReal.ofReal_lt_top) hf]
  · intro t ht
    obtain ⟨v, hv, hb⟩ := curvatureRestart_cauchy P₀ hd hdhalf hP₀ hB t ht
    exact ⟨v, hv.const_add A, hb⟩

end TiltedIsing.Impl.RG
