-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedCarry
import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartPreparedRestart

/-! # The centered chart of two actual regular moments -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Transfer

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- A centered chart for the normalized outputs of the two prepared
steps represents the centered actual regular input at the next shell.
The same projection acts on the chart and both actual moments. -/
theorem physicalT3RegularMoment_centeredPrepared_succ_eq_chart_of_normalized_sub
    (UV₀ UV₁ : Algebra G.modes) (j : ℕ)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (cap : ℕ)
    (ψ : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace G.modes) (v : SourcedJetChart Γ) :
    let Y (UV : Algebra G.modes) := physicalT3RegularMoment G A u UV j
    GrassmannEven (Y UV₀) → GrassmannEven (Y UV₁) →
    grassmannScalarPart G.modes (Y UV₀) ≠ 0 → grassmannScalarPart G.modes (Y UV₁) ≠ 0 →
    let step (UV : Algebra G.modes) :=
      physicalT3PreparedStep G A u j (physicalT3HybridPreparedOf G A u j (Y UV))
    let normalize (Z : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Z)⁻¹ • Z)
    normalize (step UV₁) - normalize (step UV₀) =
        sourcedJetChartPolynomial Γ e κ ρ s cap ψ v →
    let P := G.projection (physicalNativeShellChart A) (j + 1)
    let prep (UV : Algebra G.modes) := physicalT3NativeRegularPrepared G A u UV (j + 1)
    let F := diracScalarGeneratorMap (physicalT3HybridFieldScale A u (j + 1)) id id
    ExteriorAlgebra.map P (prep UV₁) - ExteriorAlgebra.map P (prep UV₀) =
      sourcedJetChartPolynomial Γ e κ ρ s cap (fun l x => P (F (ψ l x))) v := by
  intro Y hEven₀ hEven₁ hScalar₀ hScalar₁ step normalize hRead P prep F
  have h₀ : prep UV₀ = physicalT3HybridPreparedOf G A u (j + 1) (step UV₀) :=
    (physicalT3HybridPreparedOf_succ_eq_nativePrepared G A u UV₀ j).symm.trans
      (physicalT3RegularMoment_prepared_succ G A u UV₀ j hEven₀ hScalar₀)
  have h₁ : prep UV₁ = physicalT3HybridPreparedOf G A u (j + 1) (step UV₁) :=
    (physicalT3HybridPreparedOf_succ_eq_nativePrepared G A u UV₁ j).symm.trans
      (physicalT3RegularMoment_prepared_succ G A u UV₁ j hEven₁ hScalar₁)
  rw [← map_sub, h₀, h₁,
    physicalT3HybridPreparedOf_sub_eq_chart_of_normalized_sub G A u (j + 1)
      (step UV₀) (step UV₁) Γ e κ ρ s cap ψ v hRead,
    sourcedJetChartPolynomial_map]

end TiltedIsing.Impl.RG.Packet3
