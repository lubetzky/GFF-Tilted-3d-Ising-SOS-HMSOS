-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksPencilDatumSigned

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # The derivative after summing the ordinary children of a datum -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal BigOperators Topology

/-- Collapse the ordinary tuple sum of a selected production datum on a
neighbourhood of zero and differentiate the collapsed datum. The
differential acts on the covariance plus the ordered child slots. The
equality uses the same underlying production address functions throughout
the neighbourhood. -/
theorem collapsedPencilDatum_derivativeCoefficient
    {p : Fin 2 → ℝ × ℝ} {I E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Q P : JetKernelTreeNormParameters) {g dg : JetKernelOneStepPairingData p}
    {c₁ cΓ d : ℝ} (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (θ : E → ℂ) (L : E →L[ℂ] ℂ) (hθ : HasFDerivAt θ L 0) (hθ₀ : θ 0 = 0)
    (K : I → E → JetKernel p)
    (U : E → JetKernelFiniteInputSpace p Q) (dU : E →L[ℂ] JetKernelFiniteInputSpace p Q)
    (hdU : HasFDerivAt U dU 0)
    (F : (Fin (r + 1) → I) → E → JetKernelTreeFullSpace p P)
    (dF : E →L[ℂ] JetKernelTreeFullSpace p P)
    (hF : ∀ t x, (F t x).val = jetPropagatorMarkNormalizedDatum a g dg
      (fun i => K (t i) x) 1 (θ x))
    (hdF : HasFDerivAt (fun x => ∑' t, F t x) dF 0)
    (hmass : ∀ᶠ x in 𝓝 (0 : E), ‖θ x‖ ≤ d⁻¹ ∧
      (∑' t, (K t x).normAt Q.κ Q.ρ Q.s) < ⊤ ∧
      (U x).val = JetKernel.tsum (fun t => K t x) ∧ Summable (fun t => ‖F t x‖))
    (v : E) (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → ℤ × ℤ) :
    (dF v).val.value (n + 2) α x =
      L v * signedCovarianceDatumCoefficient a g dg Q.s cΓ (fun _ => (U 0).val) (n + 2) α x +
        (∑ i : Fin (r + 1), S.vertexNormalized Q a 1
          (Function.update (fun _ => U 0) i (dU v))).value (n + 2) α x := by
  let U' (x : E) (_ : Fin (r + 1)) := U x
  let dU' := ContinuousLinearMap.pi (fun _ : Fin (r + 1) => dU)
  have hdU' : HasFDerivAt U' dU' 0 := hasFDerivAt_pi.mpr (fun _ => hdU)
  have hθ' : DifferentiableOn ℂ θ ({0} : Set E) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hθ.differentiableAt.differentiableWithinAt
  have hU' : DifferentiableOn ℂ U' ({0} : Set E) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hdU'.differentiableAt.differentiableWithinAt
  obtain ⟨G, dG, _, hdG, hG, hval⟩ := exists_hasFDerivAt_signedPencilDatum
    Q S T hd a 1 one_pos {0} θ U' hθ' hU' 0 L dU' hθ₀ hθ hdU'
  let ev := jetKernelTreeFullCoefficientCLM (p := p) P n α x
  have hGeq : (fun y => ev (∑' t, F t y)) =ᶠ[𝓝 (0 : E)]
      (fun y => (G y).val.value (n + 2) α x) := by
    filter_upwards [hmass] with y hy
    obtain ⟨hyθ, hyK, hyU, hyF⟩ := hy
    let Sy := S.perturb T hd (θ y) hyθ
    have hv := Sy.vertex_tsum Q.ρ Q.rho_pos a (fun _ => I) (fun _ t => K t y)
      (fun _ => hyK)
    have hcollapse : JetKernel.tsum (fun t : Fin (r + 1) → I => jetPropagatorMarkNormalizedDatum a g dg
        (fun i => K (t i) y) 1 (θ y)) =
        jetPropagatorMarkNormalizedDatum a g dg (fun _ => (U y).val) 1 (θ y) := by
      have h := congrArg (fun z : JetKernel p =>
        (z.smul ((r + 1).factorial : ℂ)⁻¹).normalize 1) hv
      rw [jetKernelTree_smul_tsum, JetKernel.normalize_tsum] at h
      rw [hyU]
      exact h.symm
    have hfull := jetKernelTreeFullSpace_tsum_val P (fun t => F t y) hyF
    simp only [hF] at hfull
    change (∑' t, F t y).val.value (n + 2) α x = _
    rw [hfull, hcollapse, hG]
  have he := (ev.hasFDerivAt.comp 0 hdF).congr_of_eventuallyEq hGeq.symm
  have he' := (jetKernelTreeFullCoefficientCLM _ n α x).hasFDerivAt.comp 0 hdG
  have hEq := congrArg (fun A : E →L[ℂ] ℂ => A v) (he.unique he')
  change (dF v).val.value (n + 2) α x = (dG v).val.value (n + 2) α x at hEq
  rw [hEq, hval]
  rfl

end TiltedIsing.Impl.RG.Packet3
