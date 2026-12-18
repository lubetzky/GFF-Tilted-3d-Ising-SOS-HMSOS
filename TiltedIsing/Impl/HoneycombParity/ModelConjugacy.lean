-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib
public import TiltedIsing.Impl.HoneycombParity.ThetaMap

/-!
# Conjugacy of the torus permutation to the model permutation (honeycomb-parity input)

For `r = diagDrop > 0` and `b = H(u)`, the moved classes of the black-to-white permutation of a
torus matching are in bijection, through `thetaMap ∘ label`, with `Fin (n + 1) × ZMod r`, and the
permutation corresponds to `modelPerm n r b`.
-/

@[expose] public section

namespace TiltedIsing.Impl.HoneycombParity

open TiltedIsing.Impl.Lozenge TiltedIsing.Impl.Dimers

variable {L : AddSubgroup HexCoord}

/-- The class of a lifted coordinate in the model space: `thetaMap` of its label. -/
def labelClass (M : PeriodicHoneycombMatching L) (n r : ℕ) (b : ℤ) (p : HexCoord) :
    Fin (n + 1) × ZMod r :=
  thetaMap n r b (label M p)

/-- The class of a lifted coordinate is invariant under period translations. -/
theorem labelClass_add (M : PeriodicHoneycombMatching L) {n k : ℕ} {u : HexCoord}
    (hb : IsSkewBasis L (n + 1) k u) {r : ℕ} (hr : diagDrop M k = r) {b : ℤ}
    (hbH : matchingHeight M u = b) {t : HexCoord} (ht : t ∈ L) (p : HexCoord) :
    labelClass M n r b (p + t) = labelClass M n r b p := by
  obtain ⟨-, -, hu, hkL, hud, hgen⟩ := hb
  obtain ⟨j, m, hjm⟩ := hgen t ht
  obtain ⟨h1, h2⟩ := period_label_eq M hu hkL hud ht hjm
  rw [hr, hbH] at h2
  unfold labelClass
  rw [label_add M ht]
  have : label M p + (skew t, matchingHeight M t) =
      ((label M p).1 + j * ((n : ℤ) + 1), (label M p).2 + (j * b - m * r)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, h1]; push_cast; ring
    · simp only [Prod.snd_add, h2]
  rw [this]
  exact thetaMap_shift n r b _ _ j m

/-- Moved coordinates with the same class differ by a period vector. -/
theorem exists_period_of_labelClass_eq (M : PeriodicHoneycombMatching L) {n k : ℕ} {u : HexCoord}
    (hb : IsSkewBasis L (n + 1) k u) {r : ℕ} (hr : diagDrop M k = r) (hr0 : 0 < r) {b : ℤ}
    (hbH : matchingHeight M u = b) {p p' : HexCoord} (hp : IsMoved M p) (hp' : IsMoved M p')
    (heq : labelClass M n r b p = labelClass M n r b p') : ∃ t ∈ L, p' = p + t := by
  obtain ⟨hd, hk, hu, hkL, hud, hgen⟩ := hb
  obtain ⟨j, m, hc, hh⟩ := exists_shift_of_thetaMap_eq n r b heq
  have hkr : 0 < diagDrop M k := by omega
  set t : HexCoord := j • u + m • (((k : ℤ), (k : ℤ)) : HexCoord) with ht
  have htL : t ∈ L := L.add_mem (L.zsmul_mem hu j) (L.zsmul_mem hkL m)
  obtain ⟨h1, h2⟩ := period_label_eq M hu hkL hud htL ht
  rw [hr, hbH] at h2
  have hmv : IsMoved M (p + t) := by
    unfold IsMoved at hp ⊢
    rwa [blackType_add M htL]
  have hlab : label M (p + t) = label M p' := by
    rw [label_add M htL]
    refine Prod.ext ?_ ?_
    · simp only [label, Prod.fst_add, h1, hc]; push_cast; ring
    · simp only [label, Prod.snd_add, h2, hh]
  have hinj := (label_bijective_on_moved M hk hkL hkr).1
    (a₁ := ⟨p', hp'⟩) (a₂ := ⟨p + t, hmv⟩) hlab.symm
  exact ⟨t, htL, congrArg Subtype.val hinj⟩

/-- The label class of a moved coordinate takes every value. -/
theorem exists_moved_labelClass_eq (M : PeriodicHoneycombMatching L) {k : ℕ} (hk : 0 < k)
    (hkL : (((k : ℤ), (k : ℤ)) : HexCoord) ∈ L) {r : ℕ} (hr : diagDrop M k = r) (hr0 : 0 < r)
    (n : ℕ) (b : ℤ) (x : Fin (n + 1) × ZMod r) : ∃ p, IsMoved M p ∧ labelClass M n r b p = x := by
  have : NeZero r := ⟨by omega⟩
  obtain ⟨y, hy⟩ := thetaMap_surjective n r b x
  obtain ⟨⟨p, hp⟩, hpy⟩ := (label_bijective_on_moved M hk hkL (by omega)).2 y
  exact ⟨p, hp, by simp only [labelClass]; rw [show label M p = y from hpy]; exact hy⟩

/-- The class of the successor coordinate is the model permutation of the class. -/
theorem labelClass_liftStep (M : PeriodicHoneycombMatching L) (n r : ℕ) (b : ℤ) {p : HexCoord}
    (hp : IsMoved M p) :
    labelClass M n r b (liftStep M p) = modelPerm n r b (labelClass M n r b p) := by
  have hlab : label M (liftStep M p) = (skew p + 1, matchingHeight M p) := by
    simp only [label, skew_liftStep, matchingHeight_liftStep]
    unfold IsMoved at hp
    simp [hp]
  unfold labelClass
  rw [hlab]
  exact thetaMap_succ n r b (skew p) (matchingHeight M p)

/-- A class in the torus is moved exactly when a (any) lift is a moved coordinate. -/
theorem torusMatchingPerm_ne_iff {L : AddSubgroup HexCoord}
    (hL : ∀ v, Function.Injective (quotientNeighbor L v)) (Mt : HoneycombTorusMatching L)
    (p : HexCoord) :
    torusMatchingPerm Mt (QuotientAddGroup.mk p) ≠ QuotientAddGroup.mk p ↔
      IsMoved (Mt.lift_of_injective hL) p := by
  rw [Ne, torusMatchingPerm_mk_eq_self_iff hL Mt p, not_not]

/-- The black-to-white permutation, on the moved classes, is conjugate to the model
permutation. -/
theorem modelConjugacyStatement : ModelConjugacyStatement := by
  intro L hL Mt n k u hb r hr hr0 b hbH
  set M := Mt.lift_of_injective hL with hM
  let rep : HexCoord ⧸ L → HexCoord := Function.surjInv QuotientAddGroup.mk_surjective
  have hrep : ∀ q, (QuotientAddGroup.mk (rep q) : HexCoord ⧸ L) = q := Function.surjInv_eq _
  have hmoved : ∀ q : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q}, IsMoved M (rep q.1) := by
    intro q
    rw [← torusMatchingPerm_ne_iff hL Mt, hrep]
    exact q.2
  let f : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q} → Fin (n + 1) × ZMod r :=
    fun q => labelClass M n r b (rep q.1)
  have hf : ∀ (q : {q : HexCoord ⧸ L // torusMatchingPerm Mt q ≠ q}) (p : HexCoord),
      QuotientAddGroup.mk p = q.1 → f q = labelClass M n r b p := by
    intro q p hp
    have h1 : (QuotientAddGroup.mk p : HexCoord ⧸ L) = QuotientAddGroup.mk (rep q.1) := by
      rw [hrep]; exact hp
    obtain ht := QuotientAddGroup.eq.mp h1
    have h2 : rep q.1 = p + (-p + rep q.1) := by abel
    show labelClass M n r b (rep q.1) = _
    rw [h2]
    exact labelClass_add M hb hr hbH ht p
  have hinj : Function.Injective f := by
    intro q q' hqq
    have h1 := exists_period_of_labelClass_eq M hb hr hr0 hbH (hmoved q) (hmoved q') hqq
    obtain ⟨t, ht, hp⟩ := h1
    apply Subtype.ext
    rw [← hrep q.1, ← hrep q'.1, hp]
    exact (QuotientAddGroup.eq.mpr (by simpa using L.neg_mem ht)).symm
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨hd, hk, hu, hkL, hud, hgen⟩ := hb
    obtain ⟨p, hp, hpx⟩ := exists_moved_labelClass_eq M hk hkL hr hr0 n b x
    refine ⟨⟨QuotientAddGroup.mk p, (torusMatchingPerm_ne_iff hL Mt p).mpr hp⟩, ?_⟩
    rw [hf _ p rfl, hpx]
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun q => ?_⟩
  have hne : torusMatchingPerm Mt (torusMatchingPerm Mt q.1) ≠ torusMatchingPerm Mt q.1 :=
    fun h => q.2 ((torusMatchingPerm Mt).injective h)
  refine ⟨⟨torusMatchingPerm Mt q.1, hne⟩, rfl, ?_⟩
  have hp := hmoved q
  have hq : torusMatchingPerm Mt q.1 = QuotientAddGroup.mk (liftStep M (rep q.1)) := by
    conv_lhs => rw [← hrep q.1]
    exact torusMatchingPerm_mk hL Mt _
  show f ⟨torusMatchingPerm Mt q.1, hne⟩ = modelPerm n r b (f q)
  rw [hf ⟨torusMatchingPerm Mt q.1, hne⟩ (liftStep M (rep q.1)) hq.symm]
  exact labelClass_liftStep M n r b hp

end TiltedIsing.Impl.HoneycombParity

end
