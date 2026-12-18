-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelPairingEquivalence
import Mathlib.Tactic

/-! # The source readout on actual low-form classes

§5.4.1 [`sec:infrared-scales`]. The form equivalence of `JetKernelPairingEquivalence.lean` connects the original
form relation to the existing physical-symbol readout. The readout
is unchanged; the local embedding continues to use white coefficient +i v.
-/

public section
namespace TiltedIsing.Impl.RG

/-- The source's masses, slopes and quartic coefficient are invariant
under the actual form relation, not just the symbol relation. -/
theorem JetKernel.LowEquivalent.localReadout_eq_of_finiteAt
    (W : RenormalizedQuasiparticleInteraction) (hsmall : W.radius < Real.pi / 2)
    {K L : JetKernel W.fermiPoint} {κ ρ s : ℝ}
    (h : K.LowEquivalent W.radius L)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (t : ℝ) :
    K.localReadout t = L.localReadout t :=
  (h.symbolEquivalent_of_finiteAt W hsmall hK hL hκ hρ hs).localReadout_eq W.radius_pos t

/-- Localizing the readout depends only on the actual low-form class.
This is an equality of full local kernels, including all exterior signs. -/
theorem JetKernel.LowEquivalent.localize_readout_eq_of_finiteAt
    (W : RenormalizedQuasiparticleInteraction) (hsmall : W.radius < Real.pi / 2)
    {K L : JetKernel W.fermiPoint} {κ ρ s : ℝ}
    (h : K.LowEquivalent W.radius L)
    (hK : K.FiniteAt κ ρ s) (hL : L.FiniteAt κ ρ s)
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (t : ℝ) :
    JetKernel.localize W.fermiPoint t (K.localReadout t) =
      JetKernel.localize W.fermiPoint t (L.localReadout t) := by
  rw [h.localReadout_eq_of_finiteAt W hsmall hK hL hκ hρ hs t]

end TiltedIsing.Impl.RG
