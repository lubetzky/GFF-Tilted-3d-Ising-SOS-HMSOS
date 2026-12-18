-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferencePlanarActualSourceShell
public import TiltedIsing.Impl.RG.ReferencePlanarFlowSmallness
public import TiltedIsing.Impl.RG.ReferencePlanarTorusFixedExponent
public import TiltedIsing.Impl.RG.ReferencePlanarTwistCancellation
public import TiltedIsing.Impl.RG.DressedDispersionSourceInstance

/-! # Matching the honeycomb profile

Matching requires the reference and dressed cutoffs to agree. The canonical planar
reference family uses `honeycombShellCutoff`; this file identifies the cutoff of
its concrete dressed honeycomb instance. This does not assert profile matching
for a general dressed family.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The concrete dressed honeycomb family uses the planar reference profile. -/
theorem referencePlanar_honeycomb_dressed_profile :
    honeycombDressedDispersionFastFamily.toSmall.source.chart.chi =
      honeycombShellCutoff := by
  rfl

/-- The adapted shell of the concrete family retains that same profile. -/
theorem referencePlanar_honeycomb_adapted_profile
    (y : DressedSourceParameter honeycombDressedDispersionFastFamily.toSmall.s₀.1
      honeycombDressedDispersionFastFamily.toSmall.bStar) :
    (honeycombDressedDispersionFastFamily.toSmall.adaptedShellData y).shell.chi =
      honeycombShellCutoff := by
  rfl

end TiltedIsing.Impl.RG
