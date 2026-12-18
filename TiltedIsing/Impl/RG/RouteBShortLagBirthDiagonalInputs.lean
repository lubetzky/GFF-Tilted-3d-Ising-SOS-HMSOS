-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagBirthColumn
import TiltedIsing.Impl.RG.RouteBReferenceMixedBirth

/-! # Reduction of the limit to the two diagonal input slots -/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG.Weak51

open Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- The column follows from the two diagonal input slots on the
same restored trace. The mixed slots are controlled by flavor charge. -/
theorem packet8RouteBShortLagBirthColumnAt_of_diagonalInputs
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx)
    (J : Packet8StoppedReferenceAt A.trajectory.native
      (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).σ)
    (bWide : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (hSupport : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ i, if (α i).1 = ω then (if (α i).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ r, V f m hf χ α r = 0) :
    let T := A.trajectory
    let g := J.inverse T.quarticLimit
    let Aₓ := movingNativeChart T.outer
    let B := (routeBRestoreInitialOrdinaryQuartic Aₓ g
      (routeBOrientedTaylorRun Aₓ bWide g c V hfin)).toPrimitive
    (∀ t, 1 + routeBReferenceIncoming T.native g t ≠ 0) →
    (∀ (r : Fin 3) (j k : ℕ), k ≤ j → 4 * (j - k) < j →
      ∀ i u : Fin 2,
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor T.native i)
        Tendsto (fun L : ℝ => if u = i then nativeBirthColumn T.native g w L j k else 0)
          atTop (𝓝 (B.unitMatrix j k (0,r) (i,i) (u,u)))) →
    Packet8RouteBShortLagBirthColumnAt A J bWide c V hfin := by
  intro T g Aₓ B hGuard hDiag
  change ∀ (r : Fin 3) (j k : ℕ), k ≤ j → 4 * (j - k) < j →
    ∀ (i : Fin 2) (slot : Fin 2 × Fin 2),
      Tendsto (fun L : ℝ => if slot = (i,i) then nativeBirthColumn T.native g
        (packet7C3Chirality (referenceLatticeOrientedFlavor T.native i)) L j k else 0)
        atTop (𝓝 (B.unitMatrix j k (0,r) (i,i) slot))
  rintro r j k hk hlag i ⟨u,v⟩
  by_cases h : u = v
  · subst v
    simpa only [Prod.mk.injEq, and_self] using hDiag r j k hk hlag i u
  · exact routeBRestoredUnit_mixedInput_tendsto Aₓ bWide g c V hfin hSupport hGuard r j k hk i u v h

end TiltedIsing.Impl.RG.Weak51
