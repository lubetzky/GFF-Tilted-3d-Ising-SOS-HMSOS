-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSeries
public import TiltedIsing.Impl.RG.JetKernelOneStepEstimateInterface
public import TiltedIsing.Impl.RG.JetKernelTrimming
public import TiltedIsing.Impl.RG.JetKernelReadoutVanishing
import Mathlib.Tactic

/-!
# The single-scale unpinned flow

The integration
operators are explicit data, to be instantiated by the contraction
realization. This file does not assert their norm estimate or identify
an arbitrary operator with the physical Gaussian integration.

Local endpoints enter only at their own scale. The one-input term
without a contraction occurs once, as the carry in `integration`.
All higher-input terms retain the exponential-series factorial.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

variable [JetSamplingKernel]

/-- The contraction data at every scale, including the contracted
one-input data separately from the no-contraction identity. -/
structure JetKernelIntegration (p : Fin 2 → ℝ × ℝ) where
  branchingDatum : ℕ → ℕ → Type
  selfDatum : ℕ → Type
  branching : (h r : ℕ) → branchingDatum h r → (Fin r → JetKernel p) → JetKernel p
  self : (h : ℕ) → selfDatum h → JetKernel p → JetKernel p

/-- The contracted one-input part of a shell integration. -/
@[expose] noncomputable def JetKernelIntegration.selfPart {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (V : JetKernel p) : JetKernel p :=
  JetKernel.tsum (fun a : G.selfDatum h => G.self h a V)

/-- The part with at least two inputs. The same input interaction is
inserted in each slot, with the exact `1/r!` symmetry factor. -/
@[expose] noncomputable def JetKernelIntegration.branchingPart {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (V : JetKernel p) : JetKernel p :=
  JetKernel.tsum (fun r : ℕ => JetKernel.tsum (fun a : G.branchingDatum h (r + 2) =>
    (G.branching h (r + 2) a (fun _ => V)).smul ((Nat.factorial (r + 2) : ℂ)⁻¹)))

/-- One integration, with its single no-contraction term explicit. -/
@[expose] noncomputable def JetKernelIntegration.integration {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (V : JetKernel p) : JetKernel p :=
  (V.add (G.selfPart h V)).add (G.branchingPart h V)

/-- The exact proposition for this integration's data. This
is a statement to prove for a physical realization, not a field of G. -/
@[expose] def JetKernelIntegration.OneStepEstimate {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (h : ℕ) (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ) : Prop :=
  JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
    (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h)

/-- The prescribed local coefficients and normalization ratios are
independent of the computed beta increments. -/
structure JetKernelPrescribedHistory where
  localCoefficients : ℕ → JetLocalCoefficients
  normalization : ℕ → ℂ

/-- The irrelevant part of the canonical recursion, initialized by the sampled R₀.
Reduction is already included in the actual trimming map. -/
@[expose] noncomputable def JetKernelIntegration.irrelevantFlow
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) : ℕ → JetKernel p
  | 0 => V₀.trim D 0
  | h + 1 =>
    ((G.integration h ((JetKernel.localize p (infraredScale D h)
      (H.localCoefficients h)).add (G.irrelevantFlow D H V₀ h))).normalize
        (H.normalization h)).trim D (h + 1)

/-- The full input V_h consists of the prescribed local part and I_h. -/
@[expose] noncomputable def JetKernelIntegration.flowInput {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) : JetKernel p :=
  (JetKernel.localize p (infraredScale D h) (H.localCoefficients h)).add
    (G.irrelevantFlow D H V₀ h)

/-- The untrimmed output U_{h+1}, normalized exactly once. -/
@[expose] noncomputable def JetKernelIntegration.flowOutput {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) : JetKernel p :=
  (G.integration h (G.flowInput D H V₀ h)).normalize (H.normalization h)

/-- The beta increment excludes the propagated input. Self-contractions
of a single local endpoint remain in the integration data. -/
@[expose] noncomputable def JetKernelIntegration.flowBeta {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) : JetLocalCoefficients :=
  ((G.flowOutput D H V₀ h).add
    (((G.flowInput D H V₀ h).normalize (H.normalization h)).smul (-1))).localReadout
      (infraredScale D (h + 1))

/-- The scale recursion is exactly the normalized integration followed
by trimming; no skipped internal scales occur. -/
theorem JetKernelIntegration.irrelevantFlow_succ {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    G.irrelevantFlow D H V₀ (h + 1) = (G.flowOutput D H V₀ h).trim D (h + 1) := rfl

/-- Every scale output lies in the irrelevant carrier by construction. -/
theorem JetKernelIntegration.irrelevantFlow_isIrrelevant {p : Fin 2 → ℝ × ℝ}
    (G : JetKernelIntegration p) (D : InfraredShellData)
    (H : JetKernelPrescribedHistory) (V₀ : JetKernel p) (h : ℕ) :
    (G.irrelevantFlow D H V₀ h).IsIrrelevant := by
  cases h with
  | zero => exact V₀.trim_isIrrelevant D 0
  | succ h => exact (G.flowOutput D H V₀ h).trim_isIrrelevant D (h + 1)

/-- The contracted one-input estimate for the actual infinite datum
sum, consuming exactly the numerical interface. -/
theorem JetKernelIntegration.selfPart_pretrimNorm_le_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) :
    ((G.selfPart h V).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal (4 * Cs * (Real.sqrt cΓ / ρ) ^ 2) * V.normAt κ ρ s := by
  rw [selfPart, JetKernel.normalize_tsum]
  exact (JetKernel.tsum_pretrimNorm_le _ κ ρ s).trans ((hA hζ hreserve).2 V)

/-- The estimate for the actual higher-input series, with every symmetry
factor, input power and datum sum retained. This helper assumes the
interface rather than asserting the missing realization theorem. -/
theorem JetKernelIntegration.branchingPart_pretrimNorm_le_of_oneStepNormEstimate
    {p : Fin 2 → ℝ × ℝ} (G : JetKernelIntegration p) (h : ℕ)
    (κ ρ s c₁ cΓ Cs ε : ℝ) (ζ : ℂ)
    (hA : JetKernel.OneStepNormEstimate κ ρ s c₁ cΓ Cs ε ζ
      (G.branchingDatum h) (G.selfDatum h) (G.branching h) (G.self h))
    (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : (2 * ‖ζ‖) ^ (-(1 / 2 : ℝ)) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (V : JetKernel p) :
    ((G.branchingPart h V).normalize ζ).pretrimNorm κ ρ s ≤
      ∑' r : ℕ, ENNReal.ofReal
        ((4 / (((r + 2 : ℕ) : ℝ) * (r + 1 : ℕ))) *
          (c₁ / cΓ) ^ (r + 1) * ((2 : ℝ) ^ (r + 2))⁻¹) *
            V.normAt κ ρ s ^ (r + 2) := by
  rw [branchingPart, JetKernel.normalize_tsum]
  apply (JetKernel.tsum_pretrimNorm_le _ κ ρ s).trans
  apply ENNReal.tsum_le_tsum
  intro r
  rw [JetKernel.normalize_tsum]
  apply (JetKernel.tsum_pretrimNorm_le _ κ ρ s).trans
  simpa only [show r + 2 - 1 = r + 1 from by omega,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using (hA hζ hreserve).1 (r + 2) (by omega) (fun _ => V)

end TiltedIsing.Impl.RG
