-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceOrderedPrefix
public import TiltedIsing.Impl.RG.ReferenceLatticeConstantSourceProductAssembly
import Mathlib.Tactic

/-! # Compact-shape estimates for the small-multiplier trace -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- A radially ordered list remains ordered after its index is clamped to its
last element. -/
theorem referenceLattice_clamped_radial_order
    (B : Matrix (Fin 2) (Fin 2) ℝ) (l : List (ℤ × ℤ)) (d : ℤ × ℤ)
    (hne : 0 < l.length)
    (hs : l.Pairwise (fun k j => momentumNorm (referenceLatticeModeMomentum B k) ≤
      momentumNorm (referenceLatticeModeMomentum B j)))
    {i j : ℕ} (hij : i ≤ j) :
    momentumNorm (referenceLatticeModeMomentum B (l.getD (min i (l.length - 1)) d)) ≤
      momentumNorm (referenceLatticeModeMomentum B (l.getD (min j (l.length - 1)) d)) := by
  have hi : min i (l.length - 1) < l.length := by omega
  have hj : min j (l.length - 1) < l.length := by omega
  have hm := min_le_min_right (l.length - 1) hij
  rcases lt_or_eq_of_le hm with h | h
  · rw [List.getD_eq_getElem l d hi, List.getD_eq_getElem l d hj]
    exact List.pairwise_iff_getElem.mp hs _ _ hi hj h
  · rw [h]

/-- The signed quadratic contribution of all small multipliers is uniformly
bounded over a compact unit-volume family of shapes. -/
theorem referenceLattice_compact_smallMultiplier_trace_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        -2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re) ≤
          C * ‖z‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hc⟩ := referenceLattice_compact_ordered_weighted_trace_bound χ K hK hdet hvol
  refine ⟨C, hC, ?_⟩
  intro B hBK hB N ω z
  obtain ⟨l, hn, hl, hs⟩ := referenceLattice_modes_exist_radial_enumeration B
    (referenceLatticeRetainedModeSet_finite χ B hB N).toFinset
  have hl' : l.toFinset = referenceLatticeRetainedModeSet χ B N := by
    ext x
    change x ∈ l.toFinset ↔ x ∈ referenceLatticeRetainedModeSet χ B N
    rw [hl]
    exact Set.Finite.mem_toFinset _
  by_cases he : l.length = 0
  · have hempty : IsEmpty (ReferenceLatticeRetainedMode χ B hB N) := by
      refine ⟨fun k => ?_⟩
      have hk : k.1 ∈ l.toFinset := by
        change k.1 ∈ (↑l.toFinset : Set (ℤ × ℤ))
        rw [hl']
        exact k.2
      have : l = [] := by simpa using he
      simp [this] at hk
    letI := hempty
    simpa using mul_nonneg hC (sq_nonneg ‖z‖)
  have hne : 0 < l.length := Nat.pos_of_ne_zero he
  let d : ℤ × ℤ := (0, 0)
  let m : ℕ → ℤ × ℤ := fun i => l.getD (min i (l.length - 1)) d
  have hm (i : ℕ) : m i ∈ referenceLatticeRetainedModeSet χ B N := by
    rw [← hl']
    apply List.mem_toFinset.mpr
    dsimp [m]
    rw [List.getD_eq_getElem l d (by omega)]
    exact List.getElem_mem _
  let k : ℕ → ReferenceLatticeRetainedMode χ B hB N := fun i => ⟨m i, hm i⟩
  let w : ℕ → ℝ := fun i => referenceLatticeCutoffMultiplier χ B N (m i) ^ 2
  let p : ℕ → Prop := fun i => ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω (k i)‖ ≤ 1
  have hr {i j : ℕ} (hij : i ≤ j) :
      momentumNorm (referenceLatticeModeMomentum B (m i)) ≤
        momentumNorm (referenceLatticeModeMomentum B (m j)) :=
    referenceLattice_clamped_radial_order B l d hne hs hij
  have hw : ∀ i j, i ≤ j → j ≤ l.length → w j ≤ w i := by
    intro i j hij _
    exact referenceLatticeCutoffMultiplier_sq_antitone_radius χ B N _ _ (hr hij)
  have hw0 : ∀ i ≤ l.length, 0 ≤ w i := by intro i _; exact sq_nonneg _
  have hw1 : w 0 ≤ 1 := by
    dsimp [w, referenceLatticeCutoffMultiplier]
    nlinarith [χ.chi_nonneg ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B (m 0)),
      χ.chi_le_one ((referenceDensityPhysicalCutoffScale N)⁻¹ • referenceLatticeModeMomentum B (m 0))]
  have hp : ∀ i j, i ≤ j → j ≤ l.length → p i → p j := by
    intro i j hij _ hi
    exact referenceLattice_smallMultiplier_upward_radius χ B hB N ω z (k i) (k j) (hr hij) hi
  have hb := hc B hBK hB N ω l hn hl' hs d w p hw hw0 hw1 hp z
  have hmi (i : ℕ) (hi : i < l.length) : m i = l.getD i d := by
    simp [m, min_eq_left (by omega : i ≤ l.length - 1)]
  have hsum : (∑ k ∈ Finset.univ.filter (fun k : ReferenceLatticeRetainedMode χ B hB N =>
        ‖z‖ * ‖referenceLatticePropagatorMultiplier χ B hB N ω k‖ ≤ 1),
        -2 * ((z * referenceLatticePropagatorMultiplier χ B hB N ω k) ^ 2).re) =
      ∑ i ∈ (Finset.range l.length).filter p,
        -2 * (z ^ 2 * ((w i : ℂ) * referenceLatticeUncutMultiplier B ω (l.getD i d) ^ 2)).re := by
    symm
    apply Finset.sum_bij (fun i _ => k i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      simpa [p] using hi.2
    · intro i hi j hj hij
      have hi' := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hj' := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hv := congrArg Subtype.val hij
      change m i = m j at hv
      rw [hmi i hi', hmi j hj', List.getD_eq_getElem l d hi', List.getD_eq_getElem l d hj'] at hv
      exact hn.getElem_inj_iff.mp hv
    · intro x hx
      have hx' : x.1 ∈ l := by
        apply List.mem_toFinset.mp
        change x.1 ∈ (↑l.toFinset : Set (ℤ × ℤ))
        rw [hl']
        exact x.2
      obtain ⟨i, hi, hv⟩ := List.getElem_of_mem hx'
      have hk : k i = x := by
        apply Subtype.ext
        change m i = x.1
        rw [hmi i hi, List.getD_eq_getElem l d hi]
        exact hv
      refine ⟨i, ?_, hk⟩
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hx ⊢
      exact ⟨hi, by simpa [p, hk] using hx⟩
    · intro i hi
      have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hprop : referenceLatticePropagatorMultiplier χ B hB N ω (k i) =
          (referenceLatticeCutoffMultiplier χ B N (m i) : ℂ) *
            referenceLatticeUncutMultiplier B ω (m i) := by
        simp [referenceLatticePropagatorMultiplier, referenceLatticeUncutMultiplier, k, div_eq_mul_inv]
      rw [hprop, ← hmi i hi']
      simp only [w, Complex.ofReal_pow]
      congr 1
      congr 1
      ring
  rw [hsum]
  exact hb

/-- Constant-source factors have a common quadratic exponential bound on
any compact family of invertible unit-volume shapes. -/
theorem referenceLatticeConstantSourceFactor_compact_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ^ 4 ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨T, hT, ht⟩ := referenceLattice_compact_smallMultiplier_trace_bound χ K hK hdet hvol
  exact referenceLatticeConstantSourceFactor_compact_bound_of_smallTrace χ K hK hdet T hT ht

/-- The constant-source determinant itself has Gaussian growth, with a
constant common to the compact unit-volume shape family and all cutoffs. -/
theorem referenceLatticeConstantSourceFactor_compact_gaussian_bound
    (χ : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ B ∈ K, ∀ (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (z : ℂ),
      ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ ≤
        Real.exp (C * ‖z‖ ^ 2) := by
  obtain ⟨C, hC, hc⟩ := referenceLatticeConstantSourceFactor_compact_bound χ K hK hdet hvol
  refine ⟨C / 4, by positivity, ?_⟩
  intro B hBK hB N ω z
  have hb := hc B hBK hB N ω z
  have hp : 0 ≤ ‖referenceLatticeConstantSourceFactor (referenceLatticeDatum χ B hB N) ω z‖ := norm_nonneg _
  have he : 0 < Real.exp (C / 4 * ‖z‖ ^ 2) := Real.exp_pos _
  have heq : Real.exp (C / 4 * ‖z‖ ^ 2) ^ 4 = Real.exp (C * ‖z‖ ^ 2) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [← heq] at hb
  exact (pow_le_pow_iff_left₀ hp he.le (by norm_num : 4 ≠ 0)).mp hb

end TiltedIsing.Impl.RG
