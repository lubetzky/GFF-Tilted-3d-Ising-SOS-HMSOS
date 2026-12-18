-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsAlignmentOn
public import TiltedIsing.Impl.RG.SectorLawStoppedProducerInputsInput12
public import TiltedIsing.External.GMT17Proposition10
import TiltedIsing.Impl.Reference.W4UniformChartBounds

/-! # The GMT17 Proposition 10 cap for the stopped sector-law alignment -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The GMT17 Proposition 10 input supplies the reference estimates on the stopped run once the
selection used to build its alignment satisfies the shared cap. -/
@[expose] noncomputable def Packet10SectorLawStoppedProducerInputsForP8On.of_alignment_of_proposition10
    {F : Family} {hF : Admissible F} (P : Packet10SectorLawStoppedProducerInputsOn F)
    (hRun : Packet10StoppedP188AlignmentOn hF P)
    (hPrinted : GMT17Printed.GMT17Proposition10Input)
    (hcap : hRun.selection.s.val ≤
      (packet10_stoppedP188_packet7ScaleCap_of_proposition10 hRun.support hPrinted).choose.val) :
    Packet10SectorLawStoppedProducerInputsForP8On F hF := by
  let estimates :=
    (packet10_stoppedP188_packet7ScaleCap_of_proposition10 hRun.support hPrinted).choose_spec
      hRun.selection hcap
  exact .of_alignment P hRun (by exact packet7W4_selectedChart_discriminant_ge hRun.selection.P)
    estimates.1 estimates.2

end TiltedIsing.Impl.RG.Weak51
