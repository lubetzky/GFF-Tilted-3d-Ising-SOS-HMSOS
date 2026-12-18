-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeTopWindowContourSupport
import TiltedIsing.Impl.Reference.GMT17NativeBareContourMoment
import Mathlib.Tactic

/-! # Consistent lifts of all sites of a clipped contour

Short adjacent moves inside the common box lift with the prescribed
orientation. This confines the length of the surviving contours,
including the case where the regulator originally allowed full cycles.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

private theorem reduceSite_add_window (n : ℕ) (x y : Position) :
    reduceSite n (x + y) = reduceSite n x + reduceSite n y := by
  apply Prod.ext <;> simp [reduceSite]

private theorem centeredSiteLift_step {n N : ℕ} (hN : N + 1 < n + 2) (x u : Position)
    (hu₁ : |u.1| ≤ 1) (hu₂ : |u.2| ≤ 1)
    (hx : |(centeredSiteLift (reduceSite n x)).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n x)).2| ≤ (N : ℤ))
    (hy : |(centeredSiteLift (reduceSite n (x + u))).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n (x + u))).2| ≤ (N : ℤ)) :
    centeredSiteLift (reduceSite n (x + u)) = centeredSiteLift (reduceSite n x) + u := by
  refine reduceSite_injOn_box n (N + 1) hN ?_ ?_ ?_
  · exact ⟨by exact_mod_cast hy.1.trans (by omega : (N : ℤ) ≤ N + 1),
      by exact_mod_cast hy.2.trans (by omega : (N : ℤ) ≤ N + 1)⟩
  · constructor
    · change |(centeredSiteLift (reduceSite n x)).1 + u.1| ≤ _
      exact (abs_add_le _ _).trans (by push_cast; omega)
    · change |(centeredSiteLift (reduceSite n x)).2 + u.2| ≤ _
      exact (abs_add_le _ _).trans (by push_cast; omega)
  · simp only [reduceSite_add_window, reduceSite_centeredSiteLift]

private theorem centeredSiteLift_segment {n N k : ℕ} (hN : N + 1 < n + 2)
    (x u : Position) (hu₁ : |u.1| ≤ 1) (hu₂ : |u.2| ≤ 1)
    (hbox : ∀ j < k, |(centeredSiteLift (reduceSite n (x + (j : ℤ) • u))).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n (x + (j : ℤ) • u))).2| ≤ (N : ℤ)) :
    ∀ j < k, centeredSiteLift (reduceSite n (x + (j : ℤ) • u)) =
      centeredSiteLift (reduceSite n x) + (j : ℤ) • u := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    have he : x + ((j + 1 : ℕ) : ℤ) • u = (x + (j : ℤ) • u) + u := by
      rw [Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]
    have hh := hbox (j + 1) hj
    rw [he] at hh
    rw [he, centeredSiteLift_step hN _ _ hu₁ hu₂ (hbox j (by omega)) hh,
      ih (by omega), Nat.cast_succ, add_zsmul, one_zsmul, add_assoc]

/-- Every site of a finite contour fitting in a centered box lifts
consistently from its first site with the original offsets. -/
theorem centeredSiteLift_contourOffset {n N k : ℕ} (hN : N + 1 < n + 2) (b : Bool)
    (x : Position)
    (hbox : ∀ i : Fin (2 * k),
      |(centeredSiteLift (reduceSite n (x + contourOffset b k i))).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n (x + contourOffset b k i))).2| ≤ (N : ℤ)) :
    ∀ i : Fin (2 * k), centeredSiteLift (reduceSite n (x + contourOffset b k i)) =
      centeredSiteLift (reduceSite n x) + contourOffset b k i := by
  let u := transverseDirection b
  let v := bondDirection b
  have hu₁ : |u.1| ≤ 1 := by cases b <;> decide
  have hu₂ : |u.2| ≤ 1 := by cases b <;> decide
  have hv₁ : |v.1| ≤ 1 := by cases b <;> decide
  have hv₂ : |v.2| ≤ 1 := by cases b <;> decide
  have h0 (j : ℕ) (hj : j < k) :
      contourOffset b k ⟨2 * j, by omega⟩ = (j : ℤ) • u := by
    simp [contourOffset, u]
  have h1 (j : ℕ) (hj : j < k) :
      contourOffset b k ⟨2 * j + 1, by omega⟩ = (j : ℤ) • u + v := by
    have hdiv : (2 * j + 1) / 2 = j := by omega
    have hmod : (2 * j + 1) % 2 = 1 := by omega
    simp [contourOffset, u, v, hdiv, hmod]
  have hb0 (j : ℕ) (hj : j < k) :
      |(centeredSiteLift (reduceSite n (x + (j : ℤ) • u))).1| ≤ (N : ℤ) ∧
        |(centeredSiteLift (reduceSite n (x + (j : ℤ) • u))).2| ≤ (N : ℤ) := by
    simpa only [h0 j hj] using hbox ⟨2 * j, by omega⟩
  have hseg := centeredSiteLift_segment hN x u hu₁ hu₂ hb0
  intro i
  let j := i.val / 2
  have hj : j < k := by have := i.isLt; dsimp [j]; omega
  by_cases hp : i.val % 2 = 0
  · have he : i = (⟨2 * j, by omega⟩ : Fin (2 * k)) :=
      Fin.ext (by dsimp [j]; omega)
    rw [he, h0 j hj]
    exact hseg j hj
  · have he : i = (⟨2 * j + 1, by omega⟩ : Fin (2 * k)) :=
      Fin.ext (by dsimp [j]; omega)
    have hb1 := hbox ⟨2 * j + 1, by omega⟩
    rw [h1 j hj, ← add_assoc] at hb1
    rw [he, h1 j hj, ← add_assoc, centeredSiteLift_step hN _ _ hv₁ hv₂ (hb0 j hj) hb1,
      hseg j hj, add_assoc]

/-- The diameter box bounds the length of a consistently lifted
proper or winding contour by the number of sites on one axis. -/
theorem contourLength_le_of_centeredSites_mem_box {n N k : ℕ}
    (hN : N + 1 < n + 2) (b : Bool) (x : Position)
    (hbox : ∀ i : Fin (2 * k),
      |(centeredSiteLift (reduceSite n (x + contourOffset b k i))).1| ≤ (N : ℤ) ∧
      |(centeredSiteLift (reduceSite n (x + contourOffset b k i))).2| ≤ (N : ℤ)) :
    k ≤ 2 * N + 1 := by
  by_cases hk : k = 0
  · omega
  let l : Fin (2 * k) := ⟨0, by omega⟩
  let r : Fin (2 * k) := ⟨2 * (k - 1), by omega⟩
  have hleft := hbox l
  have hright := hbox r
  rw [centeredSiteLift_contourOffset hN b x hbox l] at hleft
  rw [centeredSiteLift_contourOffset hN b x hbox r] at hright
  have hdiv : (2 * (k - 1)) / 2 = k - 1 := by omega
  have hmod : (2 * (k - 1)) % 2 = 0 := by omega
  cases b
  · have hl := (abs_le.mp hleft.1).1
    have hr := (abs_le.mp hright.1).2
    simp [l, r, contourOffset, transverseDirection, bondDirection, e₁, e₂, hdiv, hmod] at hl hr
    omega
  · have hl := (abs_le.mp hleft.2).1
    have hr := (abs_le.mp hright.2).2
    simp [l, r, contourOffset, transverseDirection, bondDirection, e₁, e₂, hdiv, hmod] at hl hr
    omega

end TiltedIsing.Impl.Reference.GMT17Native
