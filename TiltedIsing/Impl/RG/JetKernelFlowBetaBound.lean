-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFlowMajorant
public import TiltedIsing.Impl.RG.JetKernelReadoutBound
import Mathlib.Tactic

/-!
# The beta estimate from the exact numerical interface

Theorem 5.17 [`thm:conditional-renormalized-trees`].
The propagated interaction cancels as an equality of actual kernels.
No locality or linearity assumption on the integration data is needed
for this estimate. The separate irrelevant-flow estimate additionally
needs the structural identities of physical self-contractions.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The pre-trimming norm has the triangle inequality with constant one. -/
theorem JetKernel.add_pretrimNorm_le {p : Fin 2 → ℝ × ℝ}
    (K L : JetKernel p) (κ ρ s : ℝ) (hs : 0 ≤ s) :
    (K.add L).pretrimNorm κ ρ s ≤ K.pretrimNorm κ ρ s + L.pretrimNorm κ ρ s := by
  have hd (n : ℕ) : (K.add L).pretrimDegreeNorm κ s n ≤
      K.pretrimDegreeNorm κ s n + L.pretrimDegreeNorm κ s n := by
    unfold pretrimDegreeNorm
    rw [← mul_add, ← ENNReal.tsum_add]
    apply mul_le_mul_right
    apply ENNReal.tsum_le_tsum
    intro a
    rw [((K.add L).sector (n + 2) a).pinnedNorm_eq_anchorMass _ 0,
      (K.sector (n + 2) a).pinnedNorm_eq_anchorMass _ 0,
      (L.sector (n + 2) a).pinnedNorm_eq_anchorMass _ 0]
    unfold RenormalizedCovariantKernel.anchorMass
    rw [← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum
    intro z
    change ENNReal.ofReal (‖K.value (n + 2) a _ + L.value (n + 2) a _‖ * _) ≤ _
    calc
      _ ≤ ENNReal.ofReal ((‖K.value (n + 2) a _‖ + ‖L.value (n + 2) a _‖) *
          ((s / 2) ^ jetWordOrder a * jetPositionWeight κ s z.val)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (mul_nonneg (pow_nonneg (by linarith : 0 ≤ s / 2) _) (Real.exp_pos _).le)
      _ ≤ _ := by rw [add_mul]; exact ENNReal.ofReal_add_le
  unfold pretrimNorm
  rw [← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [← mul_add]
  exact mul_le_mul_right (hd n) _

/-- The kernel whose readout is beta, after exact subtraction of the
normalized no-contraction term. -/
@[expose] noncomputable def JetKernelIntegration.betaKernel {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (ζ : ℂ) (V : JetKernel p) : JetKernel p :=
  ((G.selfPart h V).normalize ζ).add ((G.branchingPart h V).normalize ζ)

/-- Subtraction is performed before a norm or a symbol is evaluated. -/
theorem JetKernelIntegration.integration_sub_input {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (ζ : ℂ) (V : JetKernel p) :
    ((G.integration h V).normalize ζ).add ((V.normalize ζ).smul (-1)) =
      G.betaKernel h ζ V := by
  apply JetKernel.ext_value
  funext n a x
  change ζ⁻¹ ^ (n / 2) * ((V.value n a x + (G.selfPart h V).value n a x) +
      (G.branchingPart h V).value n a x) + (-1) * (ζ⁻¹ ^ (n / 2) * V.value n a x) =
    ζ⁻¹ ^ (n / 2) * (G.selfPart h V).value n a x +
      ζ⁻¹ ^ (n / 2) * (G.branchingPart h V).value n a x
  ring

/-- The flow's actual beta is the readout of the two contracted parts. -/
theorem JetKernelIntegration.flowBeta_eq {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    G.flowBeta D H V₀ h =
      (G.betaKernel h (H.normalization h) (G.flowInput D H V₀ h)).localReadout
        (infraredScale D (h + 1)) := by
  unfold flowBeta flowOutput
  rw [G.integration_sub_input]

/-- The complete beta kernel has the self-contraction plus quadratic
branching bound, consuming the literal two-clause proposition. -/
theorem JetKernelIntegration.betaKernel_pretrimNorm_bound_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hs : 0 ≤ s) (hCs : 0 ≤ Cs) (V : JetKernel p) (x : ℝ) (hx : 0 ≤ x)
    (hV : V.normAt κ ρ s ≤ ENNReal.ofReal x)
    (hlam : 0 ≤ c₁ / cΓ) (hsmall : (c₁ / cΓ) * x ≤ 1) :
    (G.betaKernel h ζ V).pretrimNorm κ ρ s ≤
      ENNReal.ofReal ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x) := by
  calc
    _ ≤ ((G.selfPart h V).normalize ζ).pretrimNorm κ ρ s +
        ((G.branchingPart h V).normalize ζ).pretrimNorm κ ρ s :=
      JetKernel.add_pretrimNorm_le _ _ κ ρ s hs
    _ ≤ ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * ENNReal.ofReal x +
        ENNReal.ofReal (2 * (c₁ / cΓ) * x ^ 2) :=
      add_le_add ((G.selfPart_pretrimNorm_le_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
        hA hζ hreserve V).trans (mul_le_mul_right hV _))
        (G.branchingPart_quadratic_bound_of_oneStepNormEstimate h κ ρ s c₁ cΓ Cs ε ζ
          hA hζ hreserve V x hx hV hlam hsmall)
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul' hx]
      rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 * x)
        (by positivity : 0 ≤ 2 * (c₁ / cΓ) * x ^ 2)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The flow-bound beta inequality for the actual scale recursion, with
the integration estimate as its sole unproved hypothesis. Constants are chosen
before the integration data, scale, history and initial interaction. -/
theorem jetFlowBeta_bound_of_oneStepNormEstimate (κ : ℝ) (hκ : 0 < κ) :
    ∃ CL : ℝ, 0 < CL ∧ ∀ (p : Fin 2 → ℝ × ℝ) (G : JetKernelIntegration p)
      (D : InfraredShellData) (H : JetKernelPrescribedHistory) (V₀ : JetKernel p)
      (h : ℕ) (ρ c₁ cΓ Cs ε x : ℝ),
      JetKernel.OneStepNormEstimate κ ρ (infraredScale D h) c₁ cΓ Cs ε
        (H.normalization h) (G.branchingDatum h) (G.selfDatum h)
        (G.branching h) (G.self h) →
      ‖H.normalization h - 1‖ ≤ ε →
      (2 * ‖H.normalization h‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1 →
      1 ≤ ρ → 0 ≤ Cs → 0 ≤ x →
      (G.flowInput D H V₀ h).normAt κ ρ (infraredScale D h) ≤ ENNReal.ofReal x →
      0 ≤ c₁ / cΓ → (c₁ / cΓ) * x ≤ 1 →
      ENNReal.ofReal ((G.flowBeta D H V₀ h).magnitude : ℝ) ≤
        ENNReal.ofReal (CL * ρ⁻¹ ^ 2 *
          ((4 * Cs * (Real.sqrt cΓ / ρ) ^ 2 + 2 * (c₁ / cΓ) * x) * x)) := by
  obtain ⟨CL, hCL, hb⟩ := jetLocalReadout_pretrim_bound κ hκ
  refine ⟨CL, hCL, ?_⟩
  intro p G D H V₀ h ρ c₁ cΓ Cs ε x hA hζ hreserve hρ hCs hx hV hlam hsmall
  have hs : 0 < infraredScale D h := div_pos D.dStar.property (by positivity)
  rw [G.flowBeta_eq, infraredScale_succ]
  apply (hb p (G.betaKernel h (H.normalization h) (G.flowInput D H V₀ h)) ρ
    (infraredScale D h) hρ hs).trans
  have hh := G.betaKernel_pretrimNorm_bound_of_oneStepNormEstimate h κ ρ
    (infraredScale D h) c₁ cΓ Cs ε (H.normalization h) hA hζ hreserve hs.le hCs
      (G.flowInput D H V₀ h) x hx hV hlam hsmall
  have hc : 0 ≤ CL * ρ⁻¹ ^ 2 := by positivity
  have hh' := mul_le_mul_right hh (ENNReal.ofReal (CL * ρ⁻¹ ^ 2))
  rw [← ENNReal.ofReal_mul hc] at hh'
  simpa only [mul_assoc] using hh'

end TiltedIsing.Impl.RG
