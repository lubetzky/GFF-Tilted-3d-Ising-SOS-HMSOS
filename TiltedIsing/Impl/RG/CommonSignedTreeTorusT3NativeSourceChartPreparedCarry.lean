-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceChartReadout
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceRegularHybrid

/-! # Prepared coordinates of the surviving sourced chart -/

public section

namespace TiltedIsing.Impl.RG

open Grassmann Transfer

/-- A linear map of the Grassmann generators acts on the chart readout
by applying the same map to each entry of its field table. -/
theorem sourcedJetChartPolynomial_map
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m d d' : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (cap : ℕ)
    (ψ : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace d)
    (F : GeneratorSpace d →ₗ[ℂ] GeneratorSpace d') (v : SourcedJetChart Γ) :
    ExteriorAlgebra.map F (sourcedJetChartPolynomial Γ e κ ρ s cap ψ v) =
      sourcedJetChartPolynomial Γ e κ ρ s cap (fun l x => F (ψ l x)) v := by
  simp only [sourcedJetChartPolynomial, LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, ExteriorAlgebra.map_apply_ιMulti]
  rfl

namespace Packet3

variable {T : RGTorusShape} (G : CoefficientRgSampledPhysicalGrid T)
  (A : AdaptedInfraredCutoffData) (u : (j : ℕ) → KernelState (physicalKernelChart A false) j)

/-- The common kinetic term cancels in the prepared source difference.
The field rescale acts once on each generator of the surviving chart. -/
theorem physicalT3HybridPreparedOf_sub_eq_chart_of_normalized_sub
    (j : ℕ) (Y₀ Y₁ : Algebra G.modes)
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)] {m : ℕ}
    (e : Fin m → (ℤ × ℤ) ⧸ Γ) (κ ρ s : ℝ) (cap : ℕ)
    (ψ : JetLeg → (ℤ × ℤ) ⧸ Γ → GeneratorSpace G.modes) (v : SourcedJetChart Γ) :
    let normalize (Y : Algebra G.modes) :=
      finiteVolumeConnectedInteraction ((grassmannScalarPart G.modes Y)⁻¹ • Y)
    normalize Y₁ - normalize Y₀ = sourcedJetChartPolynomial Γ e κ ρ s cap ψ v →
    let F := diracScalarGeneratorMap (physicalT3HybridFieldScale A u j) id id
    physicalT3HybridPreparedOf G A u j Y₁ - physicalT3HybridPreparedOf G A u j Y₀ =
      sourcedJetChartPolynomial Γ e κ ρ s cap (fun l x => F (ψ l x)) v := by
  intro normalize h F
  change ExteriorAlgebra.map F (normalize Y₁ + _) - ExteriorAlgebra.map F (normalize Y₀ + _) = _
  rw [← map_sub, add_sub_add_right_eq_sub, h, sourcedJetChartPolynomial_map]

end Packet3

end TiltedIsing.Impl.RG
