-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgTheoremFromTracedProducersRemergedAtomicOn
public import TiltedIsing.Impl.RG.AtomicMemberAnchoredLimitsOn
import TiltedIsing.Impl.RG.AtomicFourSourceSupply

/-! # Family-level shell regularity and plane limits on the compact stopped law -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.GMT17Printed TiltedIsing.Impl.Reference.Packet7R1

/-- The quartic estimate and the selected receiving cap supply the 
four-source shell premise on the same family of stopped runs. -/
theorem packet8_atomicShellSupply_of_quartic_and_vacuumCapOn
    {hPrinted : GMT17Proposition10Input}
    {I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val}
    (hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P))
    (hVacCap : ∀ F hF, let A := (I F hF).hRun
      A.selection.s.val ≤ (selectedNativeReceivingVacua_of_proposition10
        A.support.val A.support.property hPrinted).choose) :
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicShellOn P)) := by
  intro F hF
  dsimp only
  intro hR1 hW4
  exact packet8_atomicShell_of_quartic_and_vacuumCapOn (I F hF) hPrinted
    (hQuartic F hF hR1 hW4) (hVacCap F hF)

/-- Supply the plane premise in the family binder from the signed
selected-member limits on a common coupling disc and test ball. -/
theorem packet8_atomicPlaneSupply_of_quartic_and_memberAnchoredLimitsOn
    {hPrinted : GMT17Proposition10Input}
    {I : ∀ F : Family, ∀ hF : Admissible F, Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {hCaps : ∀ F hF, (I F hF).hRun.selection.s.val ≤
      (packet10StoppedP188RemergeScaleCap (I F hF).hRun.support hPrinted).val}
    (hQuartic : Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicQuarticOn P))
    (hSignedVolumeLimits : ∀ F hF, Packet8AtomicMemberAnchoredLimitsOn (I F hF)) :
    Packet8AtomicSupplyOn I hCaps (fun P => Packet8AtomicRadius (Packet8AtomicPlaneOn P)) := by
  intro F hF
  dsimp only
  intro hR1 hW4
  exact packet8_atomicPlane_of_quartic_and_memberAnchoredLimitsOn (I F hF)
    (hQuartic F hF hR1 hW4) (hSignedVolumeLimits F hF)

end TiltedIsing.Impl.RG.Weak51
