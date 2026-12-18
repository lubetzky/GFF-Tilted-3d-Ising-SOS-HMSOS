-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgWeakStatement
public import TiltedIsing.Impl.Transfer.PhysicalRgApplicationClauses
public import TiltedIsing.External.RootedPolymerConvergence
import TiltedIsing.Impl.Transfer.InterfaceCoefficientRgApplication
import TiltedIsing.Impl.Ising.IsingAdmissiblePerturbationInstance

/-! # The effective-contact Ising application of Theorem 5.1 -/

@[expose] public section
namespace TiltedIsing.Impl.RG.Weak51
open TiltedIsing Lozenge Transfer Filter Topology
noncomputable section

open Interface Ising RGExternalDraft
open scoped Classical ENNReal Interface.InterfaceDiscreteMeasurable

/-- The Ising image clauses at the effective contact supplied by the polymer input (§6.6.4 [`sec:ising-rg-application`]). -/
theorem isingBubbleApplication_of_coefficientRgTheorem_and_polymer (g : CoefficientRgTheorem) (p : RootedPolymerConvergenceInput) :
    PhysicalRg.AtImage PhysicalRg.bubbleImage :=
  show PhysicalRg.AtImage (interfaceImageMeasure (isingEffectiveInterfacePerturbation p)) from
    interfaceApplication_of_coefficientRgTheorem g (isingEffectiveInterfacePerturbation p)

end
end TiltedIsing.Impl.RG.Weak51
end
