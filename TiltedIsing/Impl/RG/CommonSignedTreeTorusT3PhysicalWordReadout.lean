-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSampledPhysicalIntegration
public import TiltedIsing.Impl.RG.CoefficientRgSourceTaylorReadout
public import TiltedIsing.Impl.RG.CommonSignedTreePhysicalShell
public import TiltedIsing.Impl.RG.DiracParityGaussian
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFChartOrder

/-! # Ordered physical readouts at the torus preparation boundary -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann Lozenge

/-- The coordinate of a supplied prepared interaction, with the
factorial for the ordered source word. At finite cutoff the argument
is the independently truncated interaction. -/
@[expose] noncomputable def physicalT3PreparedInteractionReadout
    {d : ℕ} {E : Finset CoefficientRgEdge} (U : CoefficientRgFiniteSource E → Algebra d)
    {m : ℕ} (w : Fin m → E) (I : Finset (Fin (2 * d))) : ℂ :=
  coefficientRgSourceTaylorReadout (fun X => (monomialBasis d).coord I (U X)) w

/-- The native quotient-site field in the original Fourier coordinates,
including the shifted-grid momentum, charge phase and black volume factor. -/
@[expose] noncomputable def physicalT3SiteGenerator {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (l : JetLeg × ((ℤ × ℤ) ⧸ torusFirstStepModePeriodLattice T)) : GeneratorSpace G.modes :=
  let Γ := torusFirstStepModePeriodLattice T
  finiteVolumeBBFSiteField Γ (G.flavorTwist (physicalNativeShellChart A))
    (finiteVolumeBBFGridField Γ G.grid) l.1.1 l.1.2 l.2

/-- The single incoming field conversion. At depth zero the compensated
UV polynomial is already in the incoming units. At positive depth `z`
is the bulk incoming reference scalar. -/
@[expose] noncomputable def physicalT3PreparationFieldMap {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ) (z : ℂ) :
    GeneratorSpace G.modes →ₗ[ℂ] GeneratorSpace G.modes :=
  if k = 0 then LinearMap.id else diracScalarGeneratorMap ((1 + z)^(-(1/2 : ℂ))) id id

/-- The prepared coordinate of an ordered inherited word. The physical
retained projection is applied to each slot before field conversion. -/
@[expose] noncomputable def physicalT3PreparedWordReadout {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (I : Finset (Fin (2 * G.modes))) {d : ℕ}
    (v : Fin d → GeneratorSpace G.modes) : ℂ :=
  (monomialBasis G.modes).coord I (ExteriorAlgebra.ιMulti ℂ d fun i =>
    physicalT3PreparationFieldMap G k z (G.projection (physicalNativeShellChart A) k (v i)))

/-- The slotwise readout agrees with projection and field conversion of
the exterior product in the same order. -/
theorem physicalT3PreparedWordReadout_eq_map {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (A : AdaptedInfraredCutoffData)
    (k : ℕ) (z : ℂ) (I : Finset (Fin (2 * G.modes))) {d : ℕ}
    (v : Fin d → GeneratorSpace G.modes) :
    physicalT3PreparedWordReadout G A k z I v =
      (monomialBasis G.modes).coord I
        (ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z)
          (ExteriorAlgebra.map (G.projection (physicalNativeShellChart A) k)
            (ExteriorAlgebra.ιMulti ℂ d v))) := by
  rw [ExteriorAlgebra.map_apply_ιMulti, ExteriorAlgebra.map_apply_ιMulti]
  rfl

/-- A kinetic or prescribed local word already in the retained
coordinates goes through the same field conversion. -/
theorem physicalT3PreparationFieldMap_insertedWord {T : RGTorusShape}
    (G : CoefficientRgSampledPhysicalGrid T) (k : ℕ) (z : ℂ) {d : ℕ}
    (v : Fin d → GeneratorSpace G.modes) :
    ExteriorAlgebra.map (physicalT3PreparationFieldMap G k z) (ExteriorAlgebra.ιMulti ℂ d v) =
      ExteriorAlgebra.ιMulti ℂ d (physicalT3PreparationFieldMap G k z ∘ v) :=
  ExteriorAlgebra.map_apply_ιMulti _ _

end TiltedIsing.Impl.RG.Packet3

