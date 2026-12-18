-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBShortLagBirthDiagonalInputs
import Mathlib.Tactic

/-! # Positive birth reads in the stopped short-lag column -/

public section

namespace TiltedIsing.Impl.RG.Weak51

open Filter Packet3 FiniteWindow.TwoRun
open TiltedIsing.Impl.Reference Packet7R1
open scoped Topology

/-- The receiving track is indexed by its input flavor and elapsed depth.
Use the same input flavor in the short-lag read, with the passive contact
giving the opposite diagonal and the existing charge argument giving the
mixed slots. -/
theorem packet8_shortLagBirthColumnAt_of_diagonalTrack
    {F : Family} {hF : Admissible F} {P : Packet10SectorLawStoppedProducerInputsForP8On F hF}
    {β x y : ℝ} {hb : β ∈ (F.D.slice β).betaRange} {hx : (x, y) ∈ F.K}
    (A : Packet10SectorLawTraceAtOn P.toPacket10SectorLawStoppedProducerInputsOn hb hx)
    (J : Packet8StoppedReferenceAt A.trajectory.native
      (packet8_stoppedReference_of_packet5On P).ρ (packet8_stoppedReference_of_packet5On P).σ)
    (b : ℝ) (c : Fin 3 → Fin 2 → ℂ) (V : RouteBReferenceOrders) (hfin)
    (hSupport : ∀ f m hf χ (α : Fin f → Bool × Bool) ω,
      (∑ l, if (α l).1 = ω then (if (α l).2 then (1 : ℤ) else -1) else 0) ≠ 0 →
      ∀ q, V f m hf χ α q = 0) :
    let T := A.trajectory
    let g := J.inverse T.quarticLimit
    let D := T.native
    let B := (routeBRestoreInitialOrdinaryQuartic (movingNativeChart T.outer) g
      (routeBOrientedTaylorRun (movingNativeChart T.outer) b g c V hfin)).toPrimitive
    (∀ t, 1 + routeBReferenceIncoming D g t ≠ 0) →
    (∀ (r : Fin 3) (v : Fin 2) (k : ℕ), 0 < k →
      ∀ (n : ℕ) (u : Fin 2),
        let w := packet7C3Chirality (referenceLatticeOrientedFlavor D v)
        Tendsto (fun L : ℝ => if u = v then nativeBirthColumn D g w L (k+n) k else 0)
          atTop (𝓝 (B.unitMatrix (k+n) k (0,r) (u,u) (v,v)))) →
    Packet8RouteBShortLagBirthColumnAt A J b c V hfin := by
  intro T g D B hGuard hTrack
  apply packet8RouteBShortLagBirthColumnAt_of_diagonalInputs A J b c V hfin hSupport hGuard
  intro r j k hk hLag i u
  have hk₀ : 0 < k := by omega
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  by_cases hu : u = i
  · subst u
    exact hTrack r i k hk₀ n i
  · have hi : i ≠ u := Ne.symm hu
    simpa only [ite_eq_right hu, ite_eq_right hi] using hTrack r u k hk₀ n i

end TiltedIsing.Impl.RG.Weak51
