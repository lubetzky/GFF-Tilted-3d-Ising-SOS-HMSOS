-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Impl.HoneycombParity.Moved

/-!
# Height drops along the lines `s = const` (honeycomb-parity input)

Along the diagonal line `s(x, y) = x - y = c`, the points are `(c + j, j)`, and a diagonal step
lowers the height `matchingHeight` by one exactly at a moved coordinate
(`matchingHeight_diagonal`). If the period `(k, k)` lowers the height by `r > 0`, then every
integer occurs exactly once as the height immediately before a drop. Hence `(s, H)` is a
bijection from the lifted moved coordinates onto `ℤ²`.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge

/-- Pure integer lemma: an antitone, one-Lipschitz function with `g (j + k) = g j - r`, `r > 0`,
drops by one exactly once at every height. -/
theorem exists_unique_drop (g : ℤ → ℤ) (hanti : ∀ j, g (j + 1) ≤ g j)
    (hlip : ∀ j, g j ≤ g (j + 1) + 1) (k : ℕ) (hk : 0 < k) (r : ℤ) (hr : 0 < r)
    (hper : ∀ j, g (j + k) = g j - r) (h : ℤ) :
    ∃! j : ℤ, g j = h ∧ g (j + 1) = h - 1 := by
  have hA : Antitone g := antitone_int_of_succ_le hanti
  have hup : ∀ (n : ℕ) (j : ℤ), g (j + n * k) = g j - n * r := by
    intro n
    induction n with
    | zero => intro j; simp
    | succ n ih =>
      intro j
      have h1 := hper (j + n * k)
      have h2 := ih j
      have h3 : j + ((n + 1 : ℕ) : ℤ) * k = j + n * k + k := by push_cast; ring
      rw [h3, h1, h2]; push_cast; ring
  have hdown : ∀ (n : ℕ) (j : ℤ), g (j - n * k) = g j + n * r := by
    intro n j
    have := hup n (j - n * k)
    rw [sub_add_cancel] at this
    linarith
  have hkz : (1 : ℤ) ≤ k := by exact_mod_cast hk
  -- the set `A = {j | g j ≤ h - 1}` is nonempty and bounded below
  have hne : ∃ j, g j ≤ h - 1 := by
    refine ⟨((g 0 - h + 1).toNat : ℕ) * k, ?_⟩
    have := hup (g 0 - h + 1).toNat 0
    rw [zero_add] at this
    rw [this]
    have h1 : g 0 - h + 1 ≤ ((g 0 - h + 1).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (0 : ℤ) ≤ ((g 0 - h + 1).toNat : ℤ) := by positivity
    nlinarith
  have hbdd : ∃ b : ℤ, ∀ j, g j ≤ h - 1 → b ≤ j := by
    refine ⟨-(((h - g 0).toNat : ℕ) * k : ℤ), fun j hj => ?_⟩
    by_contra hlt
    have hlt := not_le.mp hlt
    have hjle : j ≤ 0 - ((h - g 0).toNat : ℕ) * (k : ℤ) := by linarith
    have h1 := hA hjle
    have h2 := hdown (h - g 0).toNat 0
    have h3 : h - g 0 ≤ ((h - g 0).toNat : ℤ) := Int.self_le_toNat _
    have h4 : (0 : ℤ) ≤ ((h - g 0).toNat : ℤ) := by positivity
    nlinarith
  classical
  obtain ⟨j1, hj1, hmin⟩ := Int.exists_least_of_bdd hbdd hne
  refine ⟨j1 - 1, ⟨?_, ?_⟩, ?_⟩
  · have hnot : ¬ g (j1 - 1) ≤ h - 1 := fun hh => by have := hmin _ hh; omega
    have := hlip (j1 - 1)
    simp only [sub_add_cancel] at this
    omega
  · have hnot : ¬ g (j1 - 1) ≤ h - 1 := fun hh => by have := hmin _ hh; omega
    have := hlip (j1 - 1)
    simp only [sub_add_cancel] at this
    simp only [sub_add_cancel]
    omega
  · rintro j ⟨hj, hj'⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- `j < j1 - 1`
      have : g (j1 - 1) ≤ g (j + 1) := hA (by omega)
      have hh : g (j1 - 1) ≤ h - 1 := by omega
      have := hmin _ hh
      omega
    · -- `j > j1 - 1`, so `j1 ≤ j` and `g j ≤ g j1 ≤ h - 1`
      have h1 : g j ≤ g j1 := hA (by omega)
      have h2 := hlip (j1 - 1)
      have hnot : ¬ g (j1 - 1) ≤ h - 1 := fun hh => by have := hmin _ hh; omega
      simp only [sub_add_cancel] at h2
      omega

/-- The height drop of the period `(k, k)`. -/
def diagDrop {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (k : ℕ) : ℤ :=
  -matchingHeight M ((k : ℤ), (k : ℤ))

/-- Diagonal step: the height drops by one at a moved coordinate and otherwise stays. -/
theorem matchingHeight_diag_step {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    (p : HexCoord) :
    matchingHeight M (p + (1, 1)) = matchingHeight M p - if IsMoved M p then 1 else 0 := by
  rw [matchingHeight_diagonal]
  unfold IsMoved blackType
  split_ifs <;> omega

/-- The point of the line `s = c` with parameter `j`. -/
def linePt (c j : ℤ) : HexCoord := (c + j, j)

theorem linePt_succ (c j : ℤ) : linePt c (j + 1) = linePt c j + (1, 1) := by
  ext <;> simp [linePt] <;> ring

@[simp] theorem skew_linePt (c j : ℤ) : skew (linePt c j) = c := by
  simp [linePt]

/-- Period translation by `(k, k)` lowers the height by `diagDrop`. -/
theorem matchingHeight_linePt_add {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    {k : ℕ} (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L) (c j : ℤ) :
    matchingHeight M (linePt c (j + k)) = matchingHeight M (linePt c j) - diagDrop M k := by
  have h := matchingHeight_translate M _ hkL (linePt c j)
  have hp : linePt c j + ((k : ℤ), (k : ℤ)) = linePt c (j + k) := by
    ext <;> simp [linePt] <;> ring
  rw [hp] at h
  rw [h, diagDrop]; ring

/-- On every line `s = c`, every height occurs at exactly one moved coordinate, provided the
period `(k, k)` lowers the height. -/
theorem exists_unique_moved_on_line {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    {k : ℕ} (hk : 0 < k) (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L)
    (hr : 0 < diagDrop M k) (c h : ℤ) :
    ∃! j : ℤ, IsMoved M (linePt c j) ∧ matchingHeight M (linePt c j) = h := by
  have hstep : ∀ j, matchingHeight M (linePt c (j + 1)) =
      matchingHeight M (linePt c j) - if IsMoved M (linePt c j) then 1 else 0 := fun j => by
    rw [linePt_succ]; exact matchingHeight_diag_step M _
  have key := exists_unique_drop (fun j => matchingHeight M (linePt c j))
    (fun j => by simp only [hstep j]; split_ifs <;> omega)
    (fun j => by simp only [hstep j]; split_ifs <;> omega) k hk _ hr
    (fun j => matchingHeight_linePt_add M hkL c j) h
  have hiff : ∀ j, (IsMoved M (linePt c j) ∧ matchingHeight M (linePt c j) = h) ↔
      (matchingHeight M (linePt c j) = h ∧ matchingHeight M (linePt c (j + 1)) = h - 1) := by
    intro j
    rw [hstep j]
    split_ifs with hm <;> simp [hm] <;> omega
  simpa only [hiff] using key

/-- The label `(s, H)` of a lifted coordinate. -/
def label {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) (p : HexCoord) : ℤ × ℤ :=
  (skew p, matchingHeight M p)

/-- The label is a bijection from the lifted moved coordinates onto `ℤ²`
when the period `(k, k)` lowers the height. -/
theorem label_bijective_on_moved {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L)
    {k : ℕ} (hk : 0 < k) (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L)
    (hr : 0 < diagDrop M k) :
    Function.Bijective (fun p : {p : HexCoord // IsMoved M p} => label M p.1) := by
  have hpt : ∀ p : HexCoord, linePt (skew p) p.2 = p := fun p => by
    ext <;> simp [linePt]
  constructor
  · rintro ⟨p, hp⟩ ⟨q, hq⟩ hpq
    simp only [label, Prod.mk.injEq] at hpq
    obtain ⟨hs, hh⟩ := hpq
    have hu := (exists_unique_moved_on_line M hk hkL hr (skew p) (matchingHeight M p)).unique
      (y₁ := p.2) (y₂ := q.2)
      ⟨by rw [hpt]; exact hp, by rw [hpt]⟩
      ⟨by rw [hs, hpt]; exact hq, by rw [hs, hpt]; exact hh.symm⟩
    apply Subtype.ext
    calc p = linePt (skew p) p.2 := (hpt p).symm
      _ = linePt (skew q) q.2 := by rw [hs, hu]
      _ = q := hpt q
  · rintro ⟨c, h⟩
    obtain ⟨j, ⟨hm, hh⟩, -⟩ := exists_unique_moved_on_line M hk hkL hr c h
    exact ⟨⟨linePt c j, hm⟩, by simp only [label, skew_linePt, hh]⟩

/-- Labels are translated by the period label `(s(t), H(t))`. -/
theorem label_add {L : AddSubgroup HexCoord} (M : PeriodicHoneycombMatching L) {t : HexCoord}
    (ht : t ∈ L) (p : HexCoord) :
    label M (p + t) = label M p + (skew t, matchingHeight M t) := by
  simp only [label, map_add, matchingHeight_translate M t ht p, Prod.mk_add_mk]

end TiltedIsing.Impl.HoneycombParity

end
