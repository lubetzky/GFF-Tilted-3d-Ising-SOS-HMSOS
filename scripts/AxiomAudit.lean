-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
import TiltedIsing

/-!
# Axiom audit of the headline theorems

Run from the repository root, after `lake build`:

    lake env lean scripts/AxiomAudit.lean

Each of the four lines below prints `[propext, Classical.choice, Quot.sound]`. The three
theorems with the suffix `_of_GMT17Proposition10Input` take Proposition 10 of
Giuliani–Mastropietro–Toninelli (2017) as the explicit hypothesis
`GMT17Proposition10Input`; it is a hypothesis of the theorem, not an axiom.
-/

#print axioms TiltedIsing.V2.sobolevPackageV2_2
#print axioms TiltedIsing.V2.gffLimitsV2_2_of_GMT17Proposition10Input
#print axioms TiltedIsing.V2.rgTypicalV2_2_of_GMT17Proposition10Input
#print axioms TiltedIsing.V2.coefficientRgTheoremV2_2_of_GMT17Proposition10Input
