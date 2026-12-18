-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryStarts
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondMixedPlacement
import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentAnchoredMass
import Mathlib.Tactic

/-! # Mixed quadratic translation cancellation on every positive shell -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

private theorem positiveAllowedModes_succ_subset (j : ℕ) (hj : 1 ≤ j) :
    allowedModes (j + 1) ⊆ allowedModes j := by
  rcases j with _ | j
  · omega
  · intro p hp hzero
    change GMT17NativeShell.cutoff (j + 1) p = 0 at hzero
    change GMT17NativeShell.cutoff (j + 1 + 1) p ≠ 0 at hp
    have hh := GMT17NativeShell.cutoff_mul_next (j + 1) p
    rw [hzero, zero_mul] at hh
    exact hp hh.symm

private theorem positiveAllowedModes_subset {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    allowedModes n ⊆ allowedModes m := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction r with
  | zero => rw [Nat.add_zero]
  | succ r ih =>
    exact (positiveAllowedModes_succ_subset (m + r) (by omega)).trans ih

private noncomputable def positiveLineAsFirstPacket
    (j : ℕ) (hj : 1 ≤ j) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (γ : Fin 4) : Packet 1 :=
  let b := printedPreparedFastPacket j hj z hz γ
  ⟨b.density, b.smooth, fun _ hp => positiveAllowedModes_subset le_rfl hj (b.supported hp)⟩

private theorem positiveLineAsFirstPacket_at
    (j : ℕ) (hj : 1 ≤ j) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (γ : Fin 4) (x y : Position) :
    packetAt (positiveLineAsFirstPacket j hj z hz γ) (x - y) =
      dressedLine j z (x, γ) (y, γ) :=
  printedPreparedFastPacket_at j hj z hz γ x y

/-- The two actual fast lines incident to a translated mixed Majorana
bilinear have zero signed sum on every guarded positive shell. The
two stencil offsets and the two other endpoints are arbitrary. -/
theorem printedMixedTwoFastLines_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (j : ℕ) (hj : 1 ≤ j) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1) (u v U V : Position) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) *
        (dressedLine j z (x + u, γ) (U, γ) * dressedLine j z (x + v, δ) (V, δ))) 0 := by
  have h := secondMixedShiftedPacket_hasSum_zero hγδ
    (positiveLineAsFirstPacket j hj z hz γ) (positiveLineAsFirstPacket j hj z hz δ) (u - U) (v - V)
  exact h.congr_fun fun x => by
    rw [← add_sub_assoc, ← add_sub_assoc, positiveLineAsFirstPacket_at, positiveLineAsFirstPacket_at]

/-- The mixed bilinear also cancels when one slot goes to the actual
fast line and the other is a retained active Fourier leg. This is the
one-fast case needed to permute the integrated quadratic preparation
on positive shells. -/
theorem printedMixedFastWave_hasSum_zero {γ δ : Fin 4} (hγδ : γ ≠ δ)
    (j : ℕ) (hj : 1 ≤ j) (z : ℝ) (hz : ‖(z : ℂ)‖ < 1)
    (u U : Position) {k : Momentum} (hk : k ∈ allowedModes (j + 1)) :
    HasSum (fun x : Position =>
      (fermiPhase γ x * fermiPhase δ x) *
        (dressedLine j z (x + u, γ) (U, γ) * positionCharacter (-k) x)) 0 := by
  let b := positiveLineAsFirstPacket j hj z hz γ
  let b' := translatedInnerPacket b (u - U)
  have hk' : k ∈ allowedModes 2 := positiveAllowedModes_subset (by decide) (by omega) hk
  have hs : Summable (packetAt b') := (packetAt_summable_norm b').of_norm
  exact (secondMixedWave_hasSum_zero_of_summable hγδ b' hs hk').congr_fun fun x => by
    rw [show packetAt b' x = packetAt b (x + (u - U)) from packetAt_translatedInnerPacket b _ _,
      ← add_sub_assoc, positiveLineAsFirstPacket_at]

end TiltedIsing.Impl.Reference.GMT17Printed
