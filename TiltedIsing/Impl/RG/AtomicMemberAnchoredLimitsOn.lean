-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicPlaneFromMemberOn
public import TiltedIsing.Impl.Reference.SelectedReceivingVacua
import TiltedIsing.Impl.RG.AtomicFourSourceSupply

/-! # Signed shell volume limits on a compact stopped member -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed
open TiltedIsing.Impl.Reference.Packet7R1

/-- Signed volume limits on each chart of the selected member, on one real
coupling interval and one test-radius range. The witnesses in
`Packet8AtomicAnchored` are sigma-finite measures and integrable densities
for the tested, labelled shell derivatives. -/
def Packet8AtomicMemberAnchoredLimitsOn {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF) : Prop :=
  ∃ R > (0 : ℝ), ∃ cap > (0 : ℝ),
    ∀ i (g : ℝ), (g : ℂ) ∈ Metric.ball (0 : ℂ) R →
      ∀ r, 0 < r → r ≤ cap →
        ∃ μ f, Packet8AtomicAnchored (packet7C3SelectedChart P.hRun.selection.P i) g r μ f

/-- The four-source shell and plane premises on a single selected member.
Both use the quartic bound on that run. -/
theorem packet8_atomicShellAndPlane_of_vacuumCap_and_memberAnchoredLimitsOn
    {F : Family} {hF : Admissible F}
    (P : Packet10SectorLawStoppedProducerInputsForP8On F hF)
    (hPrinted : GMT17Proposition10Input) (hQuartic : Packet8AtomicQuarticOn P)
    (hVacCap : P.hRun.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
      P.hRun.support.val P.hRun.support.property hPrinted).choose)
    (hSignedVolumeLimits : Packet8AtomicMemberAnchoredLimitsOn P) :
    Packet8AtomicRadius (Packet8AtomicShellOn P) ∧ Packet8AtomicRadius (Packet8AtomicPlaneOn P) :=
  ⟨packet8_atomicShell_of_quartic_and_vacuumCapOn P hPrinted hQuartic hVacCap,
    packet8_atomicPlane_of_quartic_and_memberAnchoredLimitsOn P hQuartic hSignedVolumeLimits⟩

end TiltedIsing.Impl.RG.Weak51
