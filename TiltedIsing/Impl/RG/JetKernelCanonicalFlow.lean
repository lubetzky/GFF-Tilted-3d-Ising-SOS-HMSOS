-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowBetaBound
public import TiltedIsing.Impl.RG.JetKernelOneStepNormEstimateAssembly
import Mathlib.Tactic

/-!
# The canonical integration in the unpinned flow

The beta clause of the flow bounds; Theorem 5.17 [`thm:conditional-renormalized-trees`]. The contraction operators are the concrete canonical color
operators. Primitive Gram and weighted shell bounds discharge the numerical
one-step interface. No numerical contraction estimate is a premise.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- Actual shell-by-shell canonical integration, with contracted one-input
indices disjoint from the carry and the higher-input factorial in `integration`. -/
@[expose] noncomputable def jetKernelCanonicalIntegration
    {p : Fin 2 → ℝ × ℝ} (g : ℕ → JetKernelOneStepPairingData p) :
    JetKernelIntegration p where
  branchingDatum _ := JetKernelOneStepColorDatum
  selfDatum _ := JetKernelOneStepCanonicalSelfIndex
  branching h := JetKernel.oneStepColorContraction (g h)
  self h := JetKernel.oneStepCanonicalSelf (g h)

/-- Primitive shell and Gram data imply the exact estimate consumed by the
flow, for its actual canonical integration object. -/
theorem jetKernelCanonicalIntegration_oneStepEstimate
    {p : Fin 2 → ℝ × ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (g : ℕ → JetKernelOneStepPairingData p) (h : ℕ)
    (A B : JetLeg × (ℤ × ℤ) → E)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ)
    (hε : ε ≤ (1 / 96 : ℝ))
    (hg : ∀ l m, (g h).value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖(g h).value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖(g h).value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s) :
    (jetKernelCanonicalIntegration g).OneStepEstimate h κ ρ s c₁ cΓ
      jetKernelOneStepSelfConstant ε ζ :=
  jetKernelOneStep_oneStepNormEstimate (g h) A B κ ρ s c₁ cΓ ε ζ
    hρ hκ hs hc₁ hcΓ hε hg hA hB hgs hgl

/-- The flow-bound beta estimate for the concrete canonical recursion. The
readout constant precedes all shell, history, scale and interaction data. -/
theorem jetCanonicalFlowBeta_bound (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (p : Fin 2 → ℝ × ℝ)
      (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
      (g : ℕ → JetKernelOneStepPairingData p)
      (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
      (h : ℕ) (A B : JetLeg × (ℤ × ℤ) → E) (ρ c₁ cΓ ε x : ℝ),
      1 ≤ ρ → 0 < c₁ → 0 < cΓ → ε ≤ (1 / 96 : ℝ) →
      (∀ l m, (g h).value l m = ⟪A l, B m⟫_ℂ) →
      (∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * infraredScale D h) *
        (infraredScale D h) ^ l.1.2.order) →
      (∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * infraredScale D h) *
        (infraredScale D h) ^ l.1.2.order) →
      (∀ l m, Summable (fun z => ‖(g h).value (l,z) (m,0)‖ *
        jetKernelOneStepLineWeight κ (infraredScale D h) z)) →
      (∀ l m, (∑' z, ‖(g h).value (l,z) (m,0)‖ *
        jetKernelOneStepLineWeight κ (infraredScale D h) z) ≤
          c₁ * (infraredScale D h) ^ (l.2.order + m.2.order) / infraredScale D h) →
      ‖H.normalization h - 1‖ ≤ ε →
      (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      0 ≤ x →
      ((jetKernelCanonicalIntegration g).flowInput D H V₀ h).normAt κ ρ
        (infraredScale D h) ≤ ENNReal.ofReal x →
      (c₁ / cΓ) * x ≤ 1 →
      ENNReal.ofReal (((jetKernelCanonicalIntegration g).flowBeta D H V₀ h).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
          ((4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 +
            2 * (c₁ / cΓ) * x) * x)) := by
  obtain ⟨CL, hCL, hb⟩ := jetFlowBeta_bound_of_oneStepNormEstimate κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro p E _ _ g D H V₀ h A B ρ c₁ cΓ ε x hρ hc₁ hcΓ hε hg hA hB hgs hgl
    hζ hreserve hx hV hsmall
  have hs : 0 < infraredScale D h := div_pos D.dStar.property (by positivity)
  have hstep := jetKernelCanonicalIntegration_oneStepEstimate g h A B κ ρ
    (infraredScale D h) c₁ cΓ ε (H.normalization h) (by linarith) hκ.le hs hc₁ hcΓ hε
    hg hA hB hgs hgl
  apply hb p (jetKernelCanonicalIntegration g) D H V₀ h ρ c₁ cΓ
    jetKernelOneStepSelfConstant ε x hstep hζ hreserve hρ
    (by have hh := jetKernelOneStep_le_self_constant 0; norm_num at hh; linarith) hx hV
    (div_nonneg hc₁.le hcΓ.le) hsmall

end TiltedIsing.Impl.RG
