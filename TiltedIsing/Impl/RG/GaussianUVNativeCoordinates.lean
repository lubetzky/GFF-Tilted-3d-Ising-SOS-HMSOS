-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.GaussianUVInputRevised
import Mathlib.Tactic

/-! # Relative coordinates for native pinned UV measures -/

@[expose] public section

namespace TiltedIsing.Impl.RG.Weak51

/-- The native slot corresponding to relative coordinate `i`; the pinned
slot at absolute index zero is omitted. -/
def packet8UVNativeRelativeSlot {f m : ℕ} (i : Fin (f + m - 1)) : Fin f ⊕ Fin m :=
  (finSumFinEquiv (m := f) (n := m)).symm ⟨i.val + 1, by omega⟩

/-- Convert full native positions to the coordinates after the first
slot has been pinned at the origin. -/
def packet8UVNativeRelativeCoordinates {f m : ℕ}
    (x : (Fin f ⊕ Fin m) → ℝ × ℝ) : RelV2 (f + m) :=
  fun i => x (packet8UVNativeRelativeSlot i)

/-- The canonical translation anchor in the native disjoint-sum slots. -/
def packet8UVNativeAnchor {f m : ℕ} (h : 0 < f + m) : Fin f ⊕ Fin m :=
  (finSumFinEquiv (m := f) (n := m)).symm ⟨0, h⟩

/-- Reconstructing an absolute native position through `posV2` gives the
same coordinate when the native measure is pinned at slot zero. -/
theorem packet8UVNativeRelativeCoordinates_posV2 {f m : ℕ}
    (h : 0 < f + m) (x : (Fin f ⊕ Fin m) → ℝ × ℝ)
    (hanchor : x (packet8UVNativeAnchor h) = 0) (i : Fin (f + m)) :
    posV2 (packet8UVNativeRelativeCoordinates x) i =
      x ((finSumFinEquiv (m := f) (n := m)).symm i) := by
  let e := finSumFinEquiv (m := f) (n := m)
  by_cases hi : i.val = 0
  · have hi' : i = ⟨0, h⟩ := Fin.ext hi
    simp only [posV2, dif_pos hi]
    rw [hi']
    simpa [packet8UVNativeAnchor, e] using hanchor.symm
  · let k : Fin (f + m - 1) := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hk : packet8UVNativeRelativeSlot k = e.symm i := by
      change e.symm ⟨k.val + 1, by omega⟩ = e.symm i
      apply congrArg e.symm
      apply Fin.ext
      change (i.val - 1) + 1 = i.val
      exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hi)
    have hpos : posV2 (packet8UVNativeRelativeCoordinates x) i =
        packet8UVNativeRelativeCoordinates x k := by
      simp [posV2, hi, k]
    rw [hpos, packet8UVNativeRelativeCoordinates, hk]

end TiltedIsing.Impl.RG.Weak51

end
