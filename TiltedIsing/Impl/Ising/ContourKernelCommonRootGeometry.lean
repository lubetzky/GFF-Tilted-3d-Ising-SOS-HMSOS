-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Ising.ContourKernelCarrier

import Mathlib.Tactic

/-! # Separation under common physical rerooting

Physical translations of a rooted interface are horizontal translations followed by a common
vertical rerooting.  The vertical correction may depend on the interface, but it is shared by
both windows; horizontal escape still forces their cube distance to infinity
(Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

@[expose] public section
namespace TiltedIsing.Impl.Ising

open TiltedIsing.Impl.Tetris

/-- A coordinate bound for the horizontal projection of a finite cube window. -/
def contourKernelHorizontalWindowRadius (A : Finset Cube) : ℕ :=
  max (A.sup fun a => a.1.natAbs) (A.sup fun a => a.2.1.natAbs)

/-- Every horizontal coordinate of a point in a finite window is bounded by its radius. -/
theorem contourKernelHorizontalWindowRadius_bound (A : Finset Cube) {a : Cube}
    (ha : a ∈ A) :
    max a.1.natAbs a.2.1.natAbs ≤ contourKernelHorizontalWindowRadius A := by
  unfold contourKernelHorizontalWindowRadius
  exact max_le_max
    (Finset.le_sup (f := fun x => x.1.natAbs) ha)
    (Finset.le_sup (f := fun x => x.2.1.natAbs) ha)

/-- Horizontal translations leaving every finite subset of `ℤ × ℤ` separate any two fixed
finite cube windows, even after an arbitrary shared vertical rerooting. The vertical component
may vary with the reference configuration. -/
theorem contourKernelCommonRootTranslation_eventually_separated
    (A B : Finset Cube) (R : ℕ) :
    ∃ N : ℕ, ∀ g : ℤ × ℤ, N ≤ max g.1.natAbs g.2.natAbs →
      ∀ k : ℤ, ∀ a ∈ A, ∀ b ∈ B,
        R < contourKernelCubeDistance a (b + (g.1, g.2, k)) := by
  let W := max (contourKernelHorizontalWindowRadius A)
    (contourKernelHorizontalWindowRadius B)
  refine ⟨2 * W + R + 1, ?_⟩
  intro g hg k a ha b hb
  by_contra hdist
  have hdist' : contourKernelCubeDistance a (b + (g.1, g.2, k)) ≤ R := by omega
  have hradA := contourKernelHorizontalWindowRadius_bound A ha
  have hradB := contourKernelHorizontalWindowRadius_bound B hb
  have hA1Nat : a.1.natAbs ≤ W :=
    (le_max_left _ _).trans (hradA.trans (le_max_left _ _))
  have hA2Nat : a.2.1.natAbs ≤ W :=
    (le_max_right _ _).trans (hradA.trans (le_max_left _ _))
  have hB1Nat : b.1.natAbs ≤ W :=
    (le_max_left _ _).trans (hradB.trans (le_max_right _ _))
  have hB2Nat : b.2.1.natAbs ≤ W :=
    (le_max_right _ _).trans (hradB.trans (le_max_right _ _))
  have ha1 : |a.1| ≤ (W : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hA1Nat
  have ha2 : |a.2.1| ≤ (W : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hA2Nat
  have hb1 : |b.1| ≤ (W : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hB1Nat
  have hb2 : |b.2.1| ≤ (W : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hB2Nat
  have hd1nat : (a.1 - (b.1 + g.1)).natAbs ≤
      contourKernelCubeDistance a (b + (g.1, g.2, k)) := by
    unfold contourKernelCubeDistance
    exact le_max_left _ _
  have hd2nat : (a.2.1 - (b.2.1 + g.2)).natAbs ≤
      contourKernelCubeDistance a (b + (g.1, g.2, k)) := by
    unfold contourKernelCubeDistance
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hd1 : |a.1 - (b.1 + g.1)| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hd1nat.trans hdist')
  have hd2 : |a.2.1 - (b.2.1 + g.2)| ≤ (R : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (hd2nat.trans hdist')
  have hg1 : |g.1| ≤ (2 * W + R : ℕ) := by
    have hid : g.1 = (a.1 - b.1) - (a.1 - (b.1 + g.1)) := by ring
    have hab : |a.1 - b.1| ≤ (2 * W : ℤ) := by
      calc
        |a.1 - b.1| ≤ |a.1| + |b.1| := abs_sub _ _
        _ ≤ (W : ℤ) + (W : ℤ) := add_le_add ha1 hb1
        _ = (2 * W : ℕ) := by push_cast; ring
    have htri : |(a.1 - b.1) - (a.1 - (b.1 + g.1))| ≤
        |a.1 - b.1| + |a.1 - (b.1 + g.1)| := by
      simpa [abs_sub_comm] using abs_sub_le (a.1 - b.1) 0 (a.1 - (b.1 + g.1))
    have hsum := add_le_add hab hd1
    calc
      |g.1| = |(a.1 - b.1) - (a.1 - (b.1 + g.1))| := congrArg abs hid
      _ ≤ |a.1 - b.1| + |a.1 - (b.1 + g.1)| := htri
      _ ≤ (2 * W + R : ℕ) := by simpa [Nat.cast_add, Nat.cast_mul] using hsum
  have hg2 : |g.2| ≤ (2 * W + R : ℕ) := by
    have hid : g.2 = (a.2.1 - b.2.1) - (a.2.1 - (b.2.1 + g.2)) := by ring
    have hab : |a.2.1 - b.2.1| ≤ (2 * W : ℤ) := by
      calc
        |a.2.1 - b.2.1| ≤ |a.2.1| + |b.2.1| := abs_sub _ _
        _ ≤ (W : ℤ) + (W : ℤ) := add_le_add ha2 hb2
        _ = (2 * W : ℕ) := by push_cast; ring
    have htri : |(a.2.1 - b.2.1) - (a.2.1 - (b.2.1 + g.2))| ≤
        |a.2.1 - b.2.1| + |a.2.1 - (b.2.1 + g.2)| := by
      simpa [abs_sub_comm] using abs_sub_le (a.2.1 - b.2.1) 0 (a.2.1 - (b.2.1 + g.2))
    have hsum := add_le_add hab hd2
    calc
      |g.2| = |(a.2.1 - b.2.1) - (a.2.1 - (b.2.1 + g.2))| := congrArg abs hid
      _ ≤ |a.2.1 - b.2.1| + |a.2.1 - (b.2.1 + g.2)| := htri
      _ ≤ (2 * W + R : ℕ) := by simpa [Nat.cast_add, Nat.cast_mul] using hsum
  have hgnat : max g.1.natAbs g.2.natAbs ≤ 2 * W + R := by
    rw [← Int.natCast_natAbs] at hg1 hg2
    exact_mod_cast max_le hg1 hg2
  omega

/- Statement — `contourKernelCommonRootTranslation_eventually_separated`
(Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]).

Verbatim Lean statement:

```lean
theorem contourKernelCommonRootTranslation_eventually_separated
    (A B : Finset Cube) (R : ℕ) :
    ∃ N : ℕ, ∀ g : ℤ × ℤ, N ≤ max g.1.natAbs g.2.natAbs →
      ∀ k : ℤ, ∀ a ∈ A, ∀ b ∈ B,
        R < contourKernelCubeDistance a (b + (g.1, g.2, k))
```

- `A`, `B` are the two finite observation windows; they appear as the first binders.
- `R` is an arbitrary distance threshold; it appears as the third binder and in the conclusion.
- The rooted-law group is the transverse horizontal group `ℤ × ℤ`: `g` translates the first two
  cube coordinates. This is the physical translation action with common rerooting in
  Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.19 [`prop:physical-interface-law`].
- The reference-dependent common vertical reroot is the arbitrary `k : ℤ`; the same `k` acts on
  both windows in the translated second window.
- Leaving finite subsets of `ℤ × ℤ` forces the distance between the windows to infinity because
  one of the horizontal coordinates escapes their fixed finite coordinate ranges.
- The source's rooted-law mixing hypothesis is under horizontal physical translations followed
  by common rerooting, not under pure vertical translations (Proposition 6.19 [`prop:physical-interface-law`]; the proof of Proposition 6.25 [`prop:ising-contour-kernel`]). -/

end TiltedIsing.Impl.Ising
end
