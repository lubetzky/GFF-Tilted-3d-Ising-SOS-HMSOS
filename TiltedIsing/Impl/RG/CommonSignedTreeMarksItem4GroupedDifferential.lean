-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksGroupedShellDifferential
public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem4NormalizationDifferential

import TiltedIsing.Impl.RG.JetKernelTreeFullChartSeries
import Mathlib.Tactic

/-! # Differentiating the contracted positive-shell groups in moving field units -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter
open scoped ENNReal Topology

/-- The old-unit differential of one collapsed contracted datum, before
paying the outgoing field conversion. The normalized ordinary lifts
supply convergence of the child tuples at their actual output weights.
The old-unit group coefficient is extracted using only its fixed degree. -/
theorem item4_hasDerivAt_oldUnitDatum_of_normalizedMass
    {p : Fin 2 → ℝ × ℝ} {I : Type} (Q P : JetKernelTreeNormParameters)
    {g dg : JetKernelOneStepPairingData p} {c₁ cΓ d : ℝ}
    (S : JetKernelTreeShellControl g Q.κ Q.s c₁ cΓ)
    (T : JetKernelTreeShellControl dg Q.κ Q.s (d * c₁) (d * cΓ)) (hd : 0 < d)
    {r : ℕ} (a : JetKernelOneStepColorDatum (r + 1))
    (ζ : ℂ → ℂ) (θ : ℂ → ℂ) {dθ : ℂ}
    (hθ : HasDerivAt θ dθ 0) (hθ₀ : θ 0 = 0)
    (K : I → ℂ → JetKernel p)
    (U : ℂ → JetKernelFiniteInputSpace p Q) (dU : JetKernelFiniteInputSpace p Q)
    (hdU : HasDerivAt U dU 0)
    (F : (Fin (r + 1) → I) → ℂ → JetKernelTreeFullSpace p P)
    (hmass : ∀ᶠ y in 𝓝 (0 : ℂ), ‖θ y‖ ≤ d⁻¹ ∧
      (∑' i, (K i y).normAt Q.κ Q.ρ Q.s) < ⊤ ∧
      (U y).val = JetKernel.tsum (fun i => K i y) ∧ Summable (fun t => ‖F t y‖) ∧
      ζ y ≠ 0 ∧ ∀ t, (F t y).val =
        (jetPropagatorMarkNormalizedDatum a g dg (fun i => K (t i) y) 1 (θ y)).normalize (ζ y))
    (n : ℕ) (α : Fin (n + 2) → JetLeg) (x : Fin (n + 2) → Pt) :
    let m := (n + 2) / 2
    HasDerivAt
      (fun y => ζ y ^ m * (∑' t, F t y).val.value (n + 2) α x)
      (dθ * signedCovarianceDatumCoefficient a g dg Q.s cΓ (fun _ => (U 0).val) (n + 2) α x +
        (∑ i : Fin (r + 1), S.vertexNormalized Q a 1
          (Function.update (fun _ => U 0) i dU)).value (n + 2) α x) 0 := by
  intro m
  let A : ℂ →L[ℂ] ℂ := ContinuousLinearMap.toSpanSingleton ℂ dθ
  let D : ℂ →L[ℂ] JetKernelFiniteInputSpace p Q :=
    ContinuousLinearMap.toSpanSingleton ℂ dU
  let U' (y : ℂ) (_ : Fin (r + 1)) := U y
  let dU' := ContinuousLinearMap.pi (fun _ : Fin (r + 1) => D)
  have hdU' : HasFDerivAt U' dU' 0 := hasFDerivAt_pi.mpr (fun _ => hdU.hasFDerivAt)
  have hθ' : DifferentiableOn ℂ θ ({0} : Set ℂ) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hθ.differentiableAt.differentiableWithinAt
  have hU' : DifferentiableOn ℂ U' ({0} : Set ℂ) := by
    intro y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact hdU'.differentiableAt.differentiableWithinAt
  obtain ⟨G, dG, _, hdG, hG, hval⟩ := exists_hasFDerivAt_signedPencilDatum
    Q S T hd a 1 one_pos {0} θ U' hθ' hU' 0 A dU' hθ₀ hθ.hasFDerivAt hdU'
  have hGeq : (fun y => ζ y ^ m * (∑' t, F t y).val.value (n + 2) α x) =ᶠ[𝓝 (0 : ℂ)]
      (fun y => (G y).val.value (n + 2) α x) := by
    filter_upwards [hmass] with y hy
    obtain ⟨hyθ, hyK, hyU, hyF, hyζ, hFy⟩ := hy
    let Sy := S.perturb T hd (θ y) hyθ
    have hv := Sy.vertex_tsum Q.ρ Q.rho_pos a (fun _ => I) (fun _ t => K t y) (fun _ => hyK)
    have hcollapse : JetKernel.tsum (fun t : Fin (r + 1) → I => jetPropagatorMarkNormalizedDatum a g dg
        (fun i => K (t i) y) 1 (θ y)) =
        jetPropagatorMarkNormalizedDatum a g dg (fun _ => (U y).val) 1 (θ y) := by
      have h := congrArg (fun z : JetKernel p =>
        (z.smul ((r + 1).factorial : ℂ)⁻¹).normalize 1) hv
      rw [jetKernelTree_smul_tsum, JetKernel.normalize_tsum] at h
      rw [hyU]
      exact h.symm
    rw [jetKernelTreeFullSpace_tsum_val P _ hyF]
    simp only [hFy]
    rw [← JetKernel.normalize_tsum, hcollapse]
    have hGy : (G y).val = jetPropagatorMarkNormalizedDatum a g dg
        (fun _ => (U y).val) 1 (θ y) := hG y
    rw [← hGy]
    change ζ y ^ m * ((ζ y)⁻¹ ^ m * (G y).val.value (n + 2) α x) = _
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hyζ, one_pow, one_mul]
  have h := (jetKernelTreeFullCoefficientCLM _ n α x).hasFDerivAt.comp 0 hdG
  have h' := h.hasDerivAt.congr_of_eventuallyEq hGeq
  change HasDerivAt _ ((dG 1).val.value (n + 2) α x) 0 at h'
  rw [hval] at h'
  simpa only [A, dU', D, ContinuousLinearMap.toSpanSingleton_apply_one,
    ContinuousLinearMap.pi_apply, U'] using h'

end TiltedIsing.Impl.RG.Packet3
