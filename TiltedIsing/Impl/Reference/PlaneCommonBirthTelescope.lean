-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.PlaneBirthTrackOn
import Mathlib.Tactic

/-! # Chronological replacement on the shared graded birth track -/

public section

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- The column at lag `n` uses ordinary words only through that lag and
incoming ratios only through the preceding shell. -/
theorem nativePositionPlaneBirthTrackOn_congr_prefix
    (labels : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t : ℕ)
    (U V : ∀ j, NativePositionWords (labels j).2) (z z' : ℕ → ℂ) (a : ℂ) (n : ℕ)
    (hUV : ∀ k ≤ n, U (t+k) 0 = V (t+k) 0)
    (hz : ∀ k < n, z (t+k) = z' (t+k)) :
    nativePositionPlaneBirthTrackOn labels D χ t U z a n =
      nativePositionPlaneBirthTrackOn labels D χ t V z' a n := by
  induction n with
  | zero =>
    have h := hUV 0 le_rfl
    simp only [Nat.add_zero] at h
    simp only [nativePositionPlaneBirthTrackOn, h]
    rfl
  | succ n ih =>
    rw [nativePositionPlaneBirthTrackOn, nativePositionPlaneBirthTrackOn,
      hUV (n+1) le_rfl, hz n (Nat.lt_succ_self n),
      ih (fun k hk => hUV k (hk.trans (Nat.le_succ n)))
        (fun k hk => hz k (hk.trans (Nat.lt_succ_self n)))]

/-- Replace the birth amplitude and then the shell entries in chronological
order on the shared label set. The terminal observation takes its own
incoming ratio together with the outgoing divisor and carry data. -/
theorem nativePositionPlaneBirthTrackOn_sub_eq_telescope
    (labels : ℕ → Σ I : Fin 2 → Type, NativePositionWordLabels I)
    (D : AdaptedInfraredCutoffData) (χ : Bool) (t n : ℕ)
    (U V : ∀ j, NativePositionWords (labels j).2) (z z' : ℕ → ℂ)
    (a a' : ℂ) {Terminal : Type*} (terminal terminal' : Terminal)
    (observe : Terminal → NativePositionWords (nativePositionPlaneBirthLabelsOn labels χ t n).2 → ℂ) :
    let old := observe terminal (nativePositionPlaneBirthTrackOn labels D χ t U z a n)
    let new := observe terminal' (nativePositionPlaneBirthTrackOn labels D χ t V z' a' n)
    let mixed (h : ℕ) := observe (if n < h then terminal' else terminal)
      (nativePositionPlaneBirthTrackOn labels D χ t
        (fun k => if k-t < h then V k else U k)
        (fun k => if k-t < h then z' k else z k) a' n)
    new - old = (mixed 0 - old) + ∑ h ∈ Finset.range (n+1), (mixed (h+1) - mixed h) := by
  intro old new mixed
  have hEnd : mixed (n+1) = new := by
    dsimp only [mixed, new]
    rw [ite_eq_left (Nat.lt_succ_self n)]
    apply congrArg (observe terminal')
    apply nativePositionPlaneBirthTrackOn_congr_prefix
    · intro k hk
      rw [Nat.add_sub_cancel_left, ite_eq_left (Nat.lt_succ_of_le hk)]
    · intro k hk
      rw [Nat.add_sub_cancel_left, ite_eq_left (hk.trans (Nat.lt_succ_self n))]
  rw [Finset.sum_range_sub mixed, hEnd]
  ring

end TiltedIsing.Impl.Reference.Packet7R1
