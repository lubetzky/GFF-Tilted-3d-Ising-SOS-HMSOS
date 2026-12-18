-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryMatching
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryStarts
import all TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentReceivingFreshBinaryCrossed
import Mathlib.Tactic

/-! # The surviving printed matching lines as directed packets -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native GMT17NativeShell TiltedIsing.Impl.RG

private theorem freshBinary_blackLabel_eq (α : Fin 4) (h : α.val % 2 = 0) :
    jetBlackLabel (infraredLabelFlavor α) = α := by
  exact (by decide : ∀ a : Fin 4, a.val % 2 = 0 → jetBlackLabel (infraredLabelFlavor a) = a) α h

private theorem freshBinary_whiteLabel_eq (α : Fin 4) (h : α.val % 2 = 1) :
    jetWhiteLabel (infraredLabelFlavor α) = α := by
  exact (by decide : ∀ a : Fin 4, a.val % 2 = 1 → jetWhiteLabel (infraredLabelFlavor a) = a) α h

/-- Orient the packet for the original selected fast line from the
first physical anchor to the second. A line originally directed the
other way uses reflection of the same incoming multiplier. -/
@[expose] noncomputable def printedPreparedFreshBinaryDirectedPacket
    (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1) (b : PrintedFreshBinarySlot) : Packet j :=
  let p := printedPreparedFastPacket j hj z hz (chartFirstMajorana (infraredLabelFlavor b.2))
  if b.1 = 0 then p else reflectedPacket hj p

/-- At fixed original quartic starts, a matching with a wrong-flavour
entry or an entry within one child vanishes. Every surviving fast
entry is the same directed incoming packet used to restore both
checkerboard starts in the spatial sum. -/
theorem printedPreparedFreshBinary_fastProduct_eq_directed
    (j : ℕ) (hj : 1 ≤ j) (z : ℂ) (hz : ‖z‖ < 1) (x : Fin 2 → Position)
    {m : ℕ} (b w : Fin m → PrintedFreshBinarySlot)
    (hb : ∀ k, (b k).2.val % 2 = 0) (hw : ∀ k, (w k).2.val % 2 = 1) :
    (∏ k, chartChargeFourierLine j z (b k).2 (w k).2 (x (b k).1) (x (w k).1)) =
      if ∀ k, infraredLabelFlavor (b k).2 = infraredLabelFlavor (w k).2 ∧ (b k).1 ≠ (w k).1 then
        (2 : ℂ) ^ m * ∏ k, packetAt (printedPreparedFreshBinaryDirectedPacket j hj z hz (b k))
          (x 0 - x 1)
      else 0 := by
  let G (k : Fin m) := chartChargeFourierLine j z (b k).2 (w k).2 (x (b k).1) (x (w k).1)
  let P (k : Fin m) := printedPreparedFastPacket j hj z hz (chartFirstMajorana (infraredLabelFlavor (b k).2))
  have hG (k : Fin m) (hf : infraredLabelFlavor (b k).2 = infraredLabelFlavor (w k).2) :
      G k = 2 * packetAt (P k) (x (b k).1 - x (w k).1) := by
    have hBl := freshBinary_blackLabel_eq (b k).2 (hb k)
    have hWh := freshBinary_whiteLabel_eq (w k).2 (hw k)
    rw [← hf] at hWh
    have hLine := chartChargeFourierLine_blackWhite_packet hj z hz
      (infraredLabelFlavor (b k).2) (x (b k).1) (x (w k).1)
    change _ = 2 * packetAt (P k) (x (b k).1 - x (w k).1) at hLine
    rwa [hBl, hWh] at hLine
  split_ifs with hgood
  · have hp : (∏ _ : Fin m, (2 : ℂ)) = (2 : ℂ) ^ m := by simp
    rw [← hp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    obtain ⟨hf, hc⟩ := hgood k
    rw [show chartChargeFourierLine j z (b k).2 (w k).2 (x (b k).1) (x (w k).1) = _ from hG k hf]
    congr 1
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    have hb' := hcases (b k).1
    have hw' := hcases (w k).1
    rcases hb' with h₀ | h₁
    · have gh : (w k).1 = 1 := hw'.resolve_left (fun he => hc (h₀.trans he.symm))
      simp only [printedPreparedFreshBinaryDirectedPacket, h₀, gh, ite_true, P]
    · have gh : (w k).1 = 0 := hw'.resolve_right (fun he => hc (h₁.trans he.symm))
      simp only [printedPreparedFreshBinaryDirectedPacket, h₁, gh, one_ne_zero, ite_false,
        reflectedPacket_at, neg_sub, P]
  · obtain ⟨k, hbad⟩ := not_forall.mp hgood
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    change G k = 0
    by_cases hf : infraredLabelFlavor (b k).2 = infraredLabelFlavor (w k).2
    · have he : (b k).1 = (w k).1 := by
        by_contra hne
        exact hbad ⟨hf, hne⟩
      rw [hG k hf, he, printedPreparedFastPacket_at]
      have hskew := planeCovariance_skew_of_norm_lt_one j hz
        (x (w k).1, chartFirstMajorana (infraredLabelFlavor (b k).2))
        (x (w k).1, chartFirstMajorana (infraredLabelFlavor (b k).2))
      linear_combination hskew
    · simp [G, chartChargeFourierLine, hf]

end TiltedIsing.Impl.Reference.GMT17Printed
