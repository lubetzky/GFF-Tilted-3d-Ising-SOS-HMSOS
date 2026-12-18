-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopOrders
import Mathlib.Tactic

/-! # The signed fast Pfaffians at the leading bare orders

For the one-insertion sectors there is one fast pair. For the
two-plaquette sector there are three pairings of the four ordered
fast slots, with the disconnected block contribution subtracted.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem planePfaffian_pair {α : Type*} (C : α → α → ℂ) (k : ℕ) (a b : α) :
    planePfaffian C (k + 2) [a, b] = C a b := by
  rw [planePfaffian]
  change (∑ i : Fin 1, (-1 : ℂ) ^ i.val * C a ([b].get i) *
    planePfaffian C (k + 1) ([b].eraseIdx i.val)) = _
  rw [Fin.sum_univ_one]
  simp [planePfaffian]

private theorem planePfaffian_four {α : Type*} (C : α → α → ℂ) (a b c d : α) :
    planePfaffian C 4 [a, b, c, d] =
      C a b * C c d - C a c * C b d + C a d * C b c := by
  rw [planePfaffian]
  change (∑ i : Fin 3, (-1 : ℂ) ^ i.val * C a ([b, c, d].get i) *
    planePfaffian C 3 ([b, c, d].eraseIdx i.val)) = _
  rw [Fin.sum_univ_three]
  change (-1 : ℂ) ^ (0 : ℕ) * C a b * planePfaffian C (1 + 2) [c, d] +
      (-1 : ℂ) ^ (1 : ℕ) * C a c * planePfaffian C (1 + 2) [b, d] +
      (-1 : ℂ) ^ (2 : ℕ) * C a d * planePfaffian C (1 + 2) [b, c] = _
  rw [planePfaffian_pair, planePfaffian_pair, planePfaffian_pair]
  ring

/-- The single-insertion cumulant at two fast fields is the one
contraction in the order of its two fast occurrences. -/
theorem planeConnectedPfaffian_one_eq_pair {m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum 1 m) (w : Fin (2 * (m + 1)) → Leg)
    (a b : PlaneSlot D.degree) (h : planeInternalSlots D = [a, b]) :
    planeConnectedPfaffian C D w = C (planeDatumLeg D w a) (planeDatumLeg D w b) := by
  rw [planeConnectedPfaffian_one, h]
  exact planePfaffian_pair _ 0 _ _

private theorem planeQuarticPair_mask_sub {α V : Type*} [DecidableEq V]
    (C : α → α → ℂ) (owner : α → V) (a b c d : α) :
    C a b * C c d -
        (if owner a = owner b then C a b else 0) * (if owner c = owner d then C c d else 0) =
      if owner a = owner b ∧ owner c = owner d then 0 else C a b * C c d := by
  by_cases hab : owner a = owner b <;> by_cases hcd : owner c = owner d <;> simp [hab, hcd]

/-- The two-insertion connected quartic keeps each signed pairing
with at least one line crossing between the two insertions. -/
theorem planeConnectedPfaffian_two_eq_crossPairings {m : ℕ} (C : Leg → Leg → ℂ)
    (D : PlaneWickDatum 2 m) (w : Fin (2 * (m + 1)) → Leg)
    (a b c d : PlaneSlot D.degree) (h : planeInternalSlots D = [a, b, c, d]) :
    let K x y := C (planeDatumLeg D w x) (planeDatumLeg D w y)
    let P (x y u v : PlaneSlot D.degree) :=
      if x.1 = y.1 ∧ u.1 = v.1 then 0 else K x y * K u v
    planeConnectedPfaffian C D w = P a b c d - P a c b d + P a d b c := by
  intro K P
  rw [planeConnectedPfaffian_two, h]
  change planePfaffian K 4 [a, b, c, d] -
    planePfaffian (fun x y => if x.1 = y.1 then K x y else 0) 4 [a, b, c, d] = _
  rw [planePfaffian_four, planePfaffian_four]
  calc
    _ = (K a b * K c d -
            (if a.1 = b.1 then K a b else 0) * (if c.1 = d.1 then K c d else 0)) -
        (K a c * K b d -
            (if a.1 = c.1 then K a c else 0) * (if b.1 = d.1 then K b d else 0)) +
        (K a d * K b c -
            (if a.1 = d.1 then K a d else 0) * (if b.1 = c.1 then K b c else 0)) := by ring
    _ = _ := by
      have hab := planeQuarticPair_mask_sub K Sigma.fst a b c d
      have hac := planeQuarticPair_mask_sub K Sigma.fst a c b d
      have had := planeQuarticPair_mask_sub K Sigma.fst a d b c
      rw [hab, hac, had]

end TiltedIsing.Impl.Reference.GMT17Native
