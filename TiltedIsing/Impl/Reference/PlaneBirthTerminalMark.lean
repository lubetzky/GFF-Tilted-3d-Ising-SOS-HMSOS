-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneMarkedContactRows
import Mathlib.Tactic

/-! # The positive-lag terminal replacement of a chronological mark -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The last chronological replacement at positive lag acts on fixed
incoming words. Both the ordinary and the centered source tracks have
used only shell entries strictly before the terminal shell, and the
birth amplitude has already been replaced. -/
theorem nativePositionPlaneBirthTrackOn_chronological_terminal_eq
    (base : Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (seed : NativePositionWords base.2)
    (entry entry' : ℕ → ℂ × ℂ × (∀ m, NativePositionLocalLabel m → ℂ))
    (a a' : ℂ) (hn : 0 < n) :
    let L := nativePositionTrackLabels base
    let j := t+n
    let E (h k : ℕ) := if k < h then entry' k else entry k
    let U (h : ℕ) := nativePositionPlanePrescribedTrack base D 0 seed (E h)
    let Y (h : ℕ) := nativePositionPlaneBirthTrackOn L D χ t
      (U h) (fun k => (E h k).1) (if t < h then a' else a) n
    Y (j+1) = Y j := by
  intro L j E U Y
  have ht : t < j := by dsimp [j]; omega
  have hEntry (k : ℕ) (hk : k < j) : E (j+1) k = E j k := by
    simp only [E, if_pos hk, if_pos (hk.trans (Nat.lt_succ_self j))]
  dsimp only [Y]
  rw [if_pos ht, if_pos (ht.trans (Nat.lt_succ_self j))]
  apply nativePositionPlaneBirthTrackOn_congr_prefix
  · intro k hk
    apply congrArg (fun W : NativePositionWords (L (t+k)).2 => W 0)
    apply nativePositionPlanePrescribedTrack_congr_prefix
    intro q hq
    exact hEntry q (by dsimp [j]; omega)
  · intro k hk
    exact congrArg Prod.fst (hEntry (t+k) (by dsimp [j]; omega))

end TiltedIsing.Impl.Reference.Packet7R1
