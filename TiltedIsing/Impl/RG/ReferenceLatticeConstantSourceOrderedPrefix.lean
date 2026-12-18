-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceRadialOrder
import Mathlib.Tactic

/-! # Uniform estimates for ordered radial prefixes -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- Prefixes of a radially ordered enumeration of the retained modes have
uniformly bounded uncut quadratic trace, even when a prefix splits a tie. -/
theorem referenceLattice_compact_ordered_prefix_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (l : List (ℤ × ℤ)), l.toFinset = referenceLatticeRetainedModeSet χ B N →
      l.Pairwise (fun k j => momentumNorm (referenceLatticeModeMomentum B k) ≤
        momentumNorm (referenceLatticeModeMomentum B j)) →
      ∀ j, j ≤ l.length →
        ‖∑ k ∈ (l.take j).toFinset, referenceLatticeUncutMultiplier B ω k ^ 2‖ ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_sharp_prefix_bound_all χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω l hl hs j hj
  by_cases hz : j = 0
  · subst j
    simpa using hC
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hz
    have hidx : j - 1 < l.length := by omega
    let R := momentumNorm (referenceLatticeModeMomentum B l[j - 1])
    apply hc B hBK hB ω R (l.take j).toFinset
    · intro k hk
      have hk' : k ∈ l.take j := List.mem_toFinset.mp hk
      obtain ⟨i, hi, rfl⟩ := List.mem_take_iff_getElem.mp hk'
      have hil : i < l.length := lt_of_lt_of_le hi (min_le_right _ _)
      have hij : i ≤ j - 1 := by omega
      rcases lt_or_eq_of_le hij with hij | rfl
      · exact List.pairwise_iff_getElem.mp hs i (j - 1) hil hidx hij
      · exact le_rfl
    · intro k hk
      have hlast : l[j - 1] ∈ referenceLatticeRetainedModeSet χ B N := by
        rw [← hl]
        exact List.mem_toFinset.mpr (List.getElem_mem hidx)
      have hret : k ∈ referenceLatticeRetainedModeSet χ B N :=
        referenceLatticeRetainedModeSet_downward_radius χ B N k l[j - 1] hk.le hlast
      have hmem : k ∈ l := by
        have : k ∈ l.toFinset := by
          change k ∈ (↑l.toFinset : Set (ℤ × ℤ))
          rw [hl]
          exact hret
        exact List.mem_toFinset.mp this
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hij : i < j := by
        by_contra hh
        have hle : j - 1 < i := by omega
        have hr := List.pairwise_iff_getElem.mp hs (j - 1) i hidx hi hle
        exact (not_le_of_gt hk) hr
      apply List.mem_toFinset.mpr
      apply List.mem_take_iff_getElem.mpr
      exact ⟨i, by omega, rfl⟩

/-- The same bound expressed as an indexed sum, for use in Abel summation. -/
theorem referenceLattice_compact_indexed_prefix_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (l : List (ℤ × ℤ)), l.Nodup →
      l.toFinset = referenceLatticeRetainedModeSet χ B N →
      l.Pairwise (fun k j => momentumNorm (referenceLatticeModeMomentum B k) ≤
        momentumNorm (referenceLatticeModeMomentum B j)) →
      ∀ (d : ℤ × ℤ) j, j ≤ l.length →
        ‖∑ i ∈ Finset.range j, referenceLatticeUncutMultiplier B ω (l.getD i d) ^ 2‖ ≤ C := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_ordered_prefix_bound χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω l hn hl hs d j hj
  have heq : (∑ i ∈ Finset.range j, referenceLatticeUncutMultiplier B ω (l.getD i d) ^ 2) =
      ∑ k ∈ (l.take j).toFinset, referenceLatticeUncutMultiplier B ω k ^ 2 := by
    apply Finset.sum_bij (fun i _ => l.getD i d)
    · intro i hi
      have hi' : i < j := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem l d (by omega)]
      apply List.mem_toFinset.mpr
      exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩
    · intro i hi k hk he
      have hi' : i < l.length := by have := Finset.mem_range.mp hi; omega
      have hk' : k < l.length := by have := Finset.mem_range.mp hk; omega
      rw [List.getD_eq_getElem l d hi', List.getD_eq_getElem l d hk'] at he
      exact hn.getElem_inj_iff.mp he
    · intro k hk
      obtain ⟨i, hi, he⟩ := List.mem_take_iff_getElem.mp (List.mem_toFinset.mp hk)
      refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
      rw [List.getD_eq_getElem l d (by omega)]
      exact he
    · intros
      rfl
  rw [heq]
  exact hc B hBK hB N ω l hl hs j hj

/-- Abel's signed-trace estimate needs monotonicity only on the finite range
being summed. -/
theorem referenceLattice_signed_trace_bound_of_finite_ordered_prefixes
    (a : ℕ → ℂ) (w : ℕ → ℝ) (n : ℕ) (C : ℝ) (p : ℕ → Prop)
    [DecidablePred p] (hC : 0 ≤ C)
    (hw : ∀ i j, i ≤ j → j ≤ n → w j ≤ w i)
    (hw0 : ∀ i ≤ n, 0 ≤ w i) (hw1 : w 0 ≤ 1)
    (hp : ∀ i j, i ≤ j → j ≤ n → p i → p j)
    (ha : ∀ j ≤ n, ‖∑ i ∈ Finset.range j, a i‖ ≤ C) (z : ℂ) :
    (∑ i ∈ (Finset.range n).filter p, -2 * (z ^ 2 * ((w i : ℂ) * a i)).re) ≤
      4 * C * ‖z‖ ^ 2 := by
  classical
  let w' : ℕ → ℝ := fun i => w (min i n)
  let p' : ℕ → Prop := fun i => p (min i n)
  have hw' : Antitone w' := by
    intro i j hij
    exact hw (min i n) (min j n) (min_le_min_right n hij) (min_le_right _ _)
  have hp' : ∀ i j, i ≤ j → p' i → p' j := by
    intro i j hij
    exact hp (min i n) (min j n) (min_le_min_right n hij) (min_le_right _ _)
  have hb := referenceLattice_signed_trace_bound_of_ordered_prefixes a w' n C p' hC hw'
    (fun i => hw0 _ (min_le_right _ _)) (by simpa [w'] using hw1) hp' ha z
  have hf : (Finset.range n).filter p' = (Finset.range n).filter p := by
    apply Finset.filter_congr
    intro i hi
    simp [p', min_eq_left (le_of_lt (Finset.mem_range.mp hi))]
  rw [hf] at hb
  have heq : (∑ i ∈ (Finset.range n).filter p, -2 * (z ^ 2 * ((w' i : ℂ) * a i)).re) =
      ∑ i ∈ (Finset.range n).filter p, -2 * (z ^ 2 * ((w i : ℂ) * a i)).re := by
    apply Finset.sum_congr rfl
    intro i hi
    have hir : i < n := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    simp [w', min_eq_left hir.le]
  rw [heq] at hb
  exact hb

/-- Uniform control of any decreasing weighted, upward-filtered quadratic
trace over a radially ordered retained-mode enumeration. -/
theorem referenceLattice_compact_ordered_weighted_trace_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
      (l : List (ℤ × ℤ)), l.Nodup →
      l.toFinset = referenceLatticeRetainedModeSet χ B N →
      l.Pairwise (fun k j => momentumNorm (referenceLatticeModeMomentum B k) ≤
        momentumNorm (referenceLatticeModeMomentum B j)) →
      ∀ (d : ℤ × ℤ) (w : ℕ → ℝ) (p : ℕ → Prop) [DecidablePred p],
      (∀ i j, i ≤ j → j ≤ l.length → w j ≤ w i) →
      (∀ i ≤ l.length, 0 ≤ w i) → w 0 ≤ 1 →
      (∀ i j, i ≤ j → j ≤ l.length → p i → p j) → ∀ z : ℂ,
      (∑ i ∈ (Finset.range l.length).filter p,
        -2 * (z ^ 2 * ((w i : ℂ) * referenceLatticeUncutMultiplier B ω (l.getD i d) ^ 2)).re) ≤
          C * ‖z‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_indexed_prefix_bound χ K hK hdet hvol
  refine ⟨4 * C, by positivity, ?_⟩
  intro B hBK hB N ω l hn hl hs d w p _ hw hw0 hw1 hp z
  exact referenceLattice_signed_trace_bound_of_finite_ordered_prefixes
    (fun i => referenceLatticeUncutMultiplier B ω (l.getD i d) ^ 2)
    w l.length C p hC hw hw0 hw1 hp (hc B hBK hB N ω l hn hl hs d) z

end TiltedIsing.Impl.RG
