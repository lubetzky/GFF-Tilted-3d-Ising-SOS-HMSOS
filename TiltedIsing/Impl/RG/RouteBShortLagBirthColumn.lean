-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.AtomicCovarianceOn
public import TiltedIsing.Impl.RG.RouteBReferenceOrdinarySeedRestore
public import TiltedIsing.Impl.Reference.NativeLagRows

/-! # Signed reference birth columns for the ShortLag density comparison -/

public section

open Filter
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- On a trace of the supplied stopped selection. The compact family
and its source amplitudes are fixed before the edge, shells and slots. -/
@[expose] def Packet8RouteBShortLagBirthColumnAt
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx)
    (J : Packet8StoppedReferenceAt A.trajectory.native
      (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).σ)
    (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders)
    (hfin : let T := A.trajectory
      let g := J.inverse T.quarticLimit
      let Aₓ := movingNativeChart T.outer
      ∀ f m hf χ α, (∑' n, (((g : ℂ) /
        (packet7C3Parameters (physicalNativeShellChart Aₓ)).discriminant)^n •
        V f m hf χ α n).variation Set.univ) ≠ ⊤) : Prop :=
  let T := A.trajectory
  let g := J.inverse T.quarticLimit
  let D := T.native
  let Aₓ := movingNativeChart T.outer
  let X := routeBRestoreInitialOrdinaryQuartic Aₓ g
    (routeBOrientedTaylorRun Aₓ bWide g c V hfin)
  ∀ (r : Fin 3) (j k : ℕ), k ≤ j → 4 * (j - k) < j →
    ∀ (flavor : Fin 2) (slot : Fin 2 × Fin 2),
      let w := packet7C3Chirality (referenceLatticeOrientedFlavor D flavor)
      Tendsto
        (fun L : ℝ => if slot = (flavor, flavor) then nativeBirthColumn D g w L j k else 0)
        atTop (𝓝 (X.toPrimitive.unitMatrix j k (0, r) (flavor, flavor) slot))

end TiltedIsing.Impl.RG.Weak51
