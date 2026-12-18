-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Sector.FreeCentralSectorCycleGeometry

import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # Lattice lifts of cycles of a honeycomb matching permutation -/

@[expose] public section

namespace TiltedIsing.Impl.RG

open TiltedIsing.Impl.Lozenge Equiv Equiv.Perm
open scoped BigOperators Classical

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

private def walkSum (d : ℤ → ℤ) : ℤ → ℤ
  | .ofNat n => ∑ i ∈ Finset.range n, d i
  | .negSucc n => -(∑ i ∈ Finset.range (n + 1), d (-(i : ℤ) - 1))

private theorem walkSum_zero (d : ℤ → ℤ) : walkSum d 0 = 0 := by
  simp [walkSum]

private theorem walkSum_succ (d : ℤ → ℤ) (t : ℤ) : walkSum d (t + 1) = walkSum d t + d t := by
  cases t with
  | ofNat n =>
    change (∑ i ∈ Finset.range (n + 1), d i) = (∑ i ∈ Finset.range n, d i) + d n
    exact Finset.sum_range_succ _ _
  | negSucc n =>
    cases n with
    | zero => simp [walkSum]
    | succ n =>
      change -(∑ i ∈ Finset.range (n + 1), d (-(i : ℤ) - 1)) =
        -(∑ i ∈ Finset.range (n + 1 + 1), d (-(i : ℤ) - 1)) + d (-(↑(n + 1) : ℤ) - 1)
      rw [Finset.sum_range_succ (fun i => d (-(i : ℤ) - 1)) (n + 1)]
      abel

private theorem isCycle_zpow_eq_one_of_fixed {c : Perm A} (hc : c.IsCycle) {v : A}
    (hv : v ∈ c.support) {n : ℤ} (h : (c ^ n) v = v) : c ^ n = 1 := by
  ext x
  change (c ^ n) x = x
  by_cases hx : x ∈ c.support
  · obtain ⟨k, rfl⟩ := hc.exists_pow_eq (mem_support.mp hv) (mem_support.mp hx)
    rw [← Perm.mul_apply, ← zpow_natCast c k, ← zpow_add, add_comm, zpow_add, Perm.mul_apply, h]
  · exact zpow_apply_eq_self_of_apply_eq_self (notMem_support.mp hx) _

private theorem cycle_pow_injOn {c : Perm A} (hc : c.IsCycle) {v : A}
    (hv : v ∈ c.support) :
    Set.InjOn (fun n : ℕ => (c ^ n) v) (Finset.range (orderOf c)) := by
  intro n hn m hm h
  change (c ^ n) v = (c ^ m) v at h
  have h' : (c ^ ((n : ℤ) - (m : ℤ))) v = v := by
    rw [zpow_sub, zpow_natCast, zpow_natCast]
    rw [← (Commute.pow_pow_self c m n).inv_left.eq, Perm.mul_apply, h]
    exact (c ^ m).symm_apply_apply v
  have he := (orderOf_dvd_sub_iff_zpow_eq_zpow).mp
    (orderOf_dvd_iff_zpow_eq_one.mpr (isCycle_zpow_eq_one_of_fixed hc hv h'))
  rw [zpow_natCast, zpow_natCast] at he
  exact (Nat.mod_eq_of_lt (Finset.mem_range.mp hn)).symm.trans
    ((pow_inj_mod.mp he).trans (Nat.mod_eq_of_lt (Finset.mem_range.mp hm)))

private theorem cycle_support_image {c : Perm A} (hc : c.IsCycle) {v : A}
    (hv : v ∈ c.support) :
    (Finset.range (orderOf c)).image (fun n => (c ^ n) v) = c.support := by
  ext a
  constructor
  · rintro ha
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp ha
    exact pow_apply_mem_support.mpr hv
  · intro ha
    obtain ⟨n, hn⟩ := hc.exists_pow_eq (mem_support.mp hv) (mem_support.mp ha)
    exact Finset.mem_image.mpr ⟨n % orderOf c,
      Finset.mem_range.mpr (Nat.mod_lt _ (orderOf_pos c)), by rwa [pow_mod_orderOf]⟩

variable [AddCommGroup A]

/-- A nontrivial cycle of a finite quotient permutation, whose offsets
are east or south steps, has a simple lift indexed by absolute time. The
lift projects into the cycle support and its period is the sum of the
specified offsets over that support. -/
theorem freeSector_exists_liftedCycle (q : HexCoord →+ A) (hq : Function.Surjective q)
    (c : Perm A) (hc : c.IsCycle) (δ : A → HexCoord)
    (hδ : ∀ a ∈ c.support,
      (δ a = (1, 0) ∨ δ a = (0, -1)) ∧ c a = a + q (δ a)) :
    ∃ f : FreeSectorLiftedCycle q,
      f.period = ∑ a ∈ c.support, δ a ∧ q f.period = 0 ∧
      (∀ t, q (freeSectorWalkPosition (f.column t) t) ∈ c.support) := by
  obtain ⟨v, hv⟩ := hc.nonempty_support
  obtain ⟨a, ha⟩ := hq v
  let L := orderOf c
  have hL : 0 < L := orderOf_pos c
  let t₀ := freeSectorCycleTime a
  let d (k : ℤ) := (δ ((c ^ k) v)).1
  let f (t : ℤ) := a.1 + walkSum d (t - t₀)
  have hfv : ∀ t, (c ^ (t - t₀)) v ∈ c.support :=
    fun _ => zpow_apply_mem_support.mpr hv
  have hstep (t : ℤ) : f (t + 1) = f t + d (t - t₀) := by
    dsimp [f]
    rw [show t + 1 - t₀ = t - t₀ + 1 by ring, walkSum_succ]
    ring
  have hcol (t : ℤ) : 0 ≤ f (t + 1) - f t ∧ f (t + 1) - f t ≤ 1 := by
    rw [hstep, add_sub_cancel_left]
    rcases (hδ _ (hfv t)).1 with h | h <;> simp [d, h]
  have hproj (t : ℤ) : q (freeSectorWalkPosition (f t) t) = (c ^ (t - t₀)) v := by
    have hinit : q (freeSectorWalkPosition (f t₀) t₀) = (c ^ (t₀ - t₀)) v := by
      rw [sub_self, zpow_zero, Perm.one_apply, ← ha]
      congr 1
      apply Prod.ext
      · simp [freeSectorWalkPosition, f, walkSum_zero]
      · change a.1 + walkSum d (t₀ - t₀) - (a.1 - a.2) = a.2
        rw [sub_self, walkSum_zero]
        omega
    refine freeSector_int_induction_at
      (fun k => q (freeSectorWalkPosition (f k) k) = (c ^ (k - t₀)) v) t₀ hinit ?_ t
    intro k
    let u := (c ^ (k - t₀)) v
    have hdtime : freeSectorCycleTime (δ u) = 1 := by
      rcases (hδ u (hfv k)).1 with h | h <;> rw [h] <;> rfl
    have he : freeSectorWalkPosition (f (k + 1)) (k + 1) =
        freeSectorWalkPosition (f k) k + δ u := by
      rw [← freeSectorWalkPosition_add, hdtime, hstep]
    rw [he, show k + 1 - t₀ = 1 + (k - t₀) by ring, zpow_add, zpow_one, Perm.mul_apply]
    change q (freeSectorWalkPosition (f k) k) = u ↔
      q (freeSectorWalkPosition (f k) k + δ u) = c u
    rw [map_add, (hδ u (hfv k)).2, add_left_inj]
  have hdperiod (k : ℤ) : d (k + (L : ℤ)) = d k := by
    simp only [d, zpow_add, zpow_natCast, pow_orderOf_eq_one, mul_one, L]
  let p : HexCoord := ∑ m ∈ Finset.range L, δ ((c ^ m) v)
  have hptime : freeSectorCycleTime p = (L : ℤ) := by
    rw [map_sum]
    calc
      _ = ∑ _m ∈ Finset.range L, (1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro m _
        rcases (hδ _ (pow_apply_mem_support.mpr hv : (c ^ m) v ∈ c.support)).1 with h | h <;>
          rw [h] <;> rfl
      _ = _ := by simp
  have hshift (t : ℤ) : f (t + (L : ℤ)) = f t + p.1 := by
    have hinit : f (t₀ + (L : ℤ)) = f t₀ + p.1 := by
      simp only [f, add_sub_cancel_left, sub_self, walkSum, Finset.range_zero, Finset.sum_empty,
        add_zero, p, Prod.fst_sum, d, zpow_natCast]
    refine freeSector_int_induction_at (fun k => f (k + (L : ℤ)) = f k + p.1) t₀ hinit ?_ t
    intro k
    rw [add_right_comm k 1 (L : ℤ), hstep, hstep, show k + (L : ℤ) - t₀ = k - t₀ + L by ring,
      hdperiod, add_right_comm (f k) (d (k - t₀)) p.1, add_left_inj]
  have hminimal (t k : ℤ)
      (h : q (freeSectorWalkPosition (f (t + k)) (t + k)) =
        q (freeSectorWalkPosition (f t) t)) : (L : ℤ) ∣ k := by
    rw [hproj, hproj, show t + k - t₀ = k + (t - t₀) by ring, zpow_add, Perm.mul_apply] at h
    exact orderOf_dvd_iff_zpow_eq_one.mpr (isCycle_zpow_eq_one_of_fixed hc (hfv t) h)
  refine ⟨⟨f, L, by exact_mod_cast hL, p, hptime, hcol, hshift, hminimal⟩, ?_, ?_, ?_⟩
  · change p = _
    dsimp [p]
    rw [← cycle_support_image hc hv]
    exact (Finset.sum_image (f := δ) (cycle_pow_injOn hc hv)).symm
  · change q p = 0
    have h := hproj (t₀ + (L : ℤ))
    rw [hshift, ← hptime, freeSectorWalkPosition_add, map_add, hproj] at h
    have h' : (c ^ (t₀ - t₀)) v + q p = (c ^ (L : ℤ)) v := by
      simpa only [hptime, add_sub_cancel_left] using h
    simpa [L, pow_orderOf_eq_one] using h'
  · intro t
    rw [hproj]
    exact hfv t

end

end TiltedIsing.Impl.RG

end
