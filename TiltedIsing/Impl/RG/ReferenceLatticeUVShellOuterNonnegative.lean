-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellOuterNegative
public import TiltedIsing.Impl.RG.ReferenceLatticeUVShellSelectedTail
import Mathlib.Tactic

/-! # Nonnegative shell rectangles -/

public section
namespace TiltedIsing.Impl.RG
open MeasureTheory
open scoped ENNReal

/-- A rectangle with a high first index is contained in the two triangles
whose larger index is high. -/
theorem referenceLattice_high_rectangle_le_triangles
    (H N : ℕ) (hHN : H ≤ N) (f : ℕ → ℕ → ℝ≥0∞) :
    (∑ h ∈ Finset.Icc (H+1) N, ∑ j ∈ Finset.range (N+1), f h j) ≤
      (∑ h ∈ Finset.Icc (H+1) N, ∑ j ∈ Finset.range (h+1), f h j) +
      (∑ j ∈ Finset.Icc (H+1) N, ∑ h ∈ Finset.range (j+1), f h j) := by
  classical
  let a := Finset.Icc (H+1) N
  let b := Finset.range (N+1)
  have ha : a ⊆ b := by
    intro x hx
    have := Finset.mem_Icc.mp hx
    exact Finset.mem_range.mpr (by omega)
  have hsplit : (∑ h ∈ a, ∑ j ∈ b, f h j) =
      (∑ h ∈ a, ∑ j ∈ b, if j ≤ h then f h j else 0) +
      (∑ h ∈ a, ∑ j ∈ b, if h < j then f h j else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro h hh
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hjh : j ≤ h <;> simp [hjh, Nat.not_lt.mpr, Nat.lt_of_not_ge]
  rw [hsplit]
  apply add_le_add
  · apply Finset.sum_le_sum
    intro h hh
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      omega
    · intros; positivity
  · rw [Finset.sum_comm]
    have heq : (∑ j ∈ b, ∑ h ∈ a, if h < j then f h j else 0) =
        ∑ j ∈ a, ∑ h ∈ a, if h < j then f h j else 0 := by
      symm
      apply Finset.sum_subset ha
      intro j hj hjnot
      apply Finset.sum_eq_zero
      intro h hh
      have hjb := Finset.mem_range.mp hj
      have hha := Finset.mem_Icc.mp hh
      have hjnot' := hjnot
      simp only [a, Finset.mem_Icc, not_and_or, not_le] at hjnot'
      have : ¬ h < j := by omega
      simp [this]
    rw [heq]
    apply Finset.sum_le_sum
    intro j hj
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_range] at hh ⊢
      omega
    · intros; positivity

/-- Natural-number form of the high-shell interval enumeration. -/
theorem referenceLattice_nat_high_shell_sum_reindex
    {A : Type*} [AddCommMonoid A] (H N : ℕ) (hHN : H ≤ N) (f : ℕ → A) :
    (∑ j ∈ Finset.Icc (H+1) N, f j) =
      ∑ n ∈ Finset.range (N-H), f (n+H+1) := by
  classical
  apply Finset.sum_bij (fun j _ => j-H-1)
  · intro j hj
    have := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · intro j hj k hk h
    have := Finset.mem_Icc.mp hj
    have := Finset.mem_Icc.mp hk
    omega
  · intro n hn
    have := Finset.mem_range.mp hn
    refine ⟨n+H+1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    omega
  · intro j hj
    have := Finset.mem_Icc.mp hj
    congr 1
    omega

/-- The nonnegative part of a high-shell rectangle has uniformly small
centered Gaussian mass over compact unit-determinant shape families. -/
theorem referenceLatticeTorusShellPair_outer_nonnegative_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ ω ν : Bool,
      (∑ h ∈ Finset.Icc (H+1) N, ∑ j ∈ Finset.range (N+1),
        ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
          referenceLatticeCenteredGaussianWeight (t • B) x *
            ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
              (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨H₀, htail⟩ :=
    referenceLatticeTorusShellPair_centeredGaussian_selected_scales_tail_small χ K hK hdet ε hε
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB ω ν
  let f : ℕ → ℕ → ℝ≥0∞ := fun h j =>
    ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
      referenceLatticeCenteredGaussianWeight (t • B) x *
        ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν (QuotientAddGroup.mk x)‖ₑ
  change (∑ h ∈ Finset.Icc (H+1) N, ∑ j ∈ Finset.range (N+1), f h j) ≤ _
  apply (referenceLattice_high_rectangle_le_triangles H N hHN f).trans
  simp_rw [referenceLattice_nat_high_shell_sum_reindex H N hHN]
  let u : Bool → Bool → Finset ℕ := fun a b =>
    if a = ω ∧ b = ν then Finset.range (N-H) else ∅
  let s : Bool → Bool → ℕ → Finset ℕ := fun _ _ n => Finset.range (n+(H+1)+1)
  have hu : ∀ a b, u a b ⊆ Finset.range (N-H+1) := by
    intro a b
    dsimp [u]
    split_ifs
    · exact Finset.range_mono (by omega)
    · exact Finset.empty_subset _
  have hs : ∀ a b n, s a b n ⊆ Finset.range (n+(H+1)+1) := by
    intros; exact Finset.Subset.rfl
  have ht' := htail (H+1) (by omega) B hBK t ht hB (N-H) u u hu hu s s hs hs
  cases ω <;> cases ν <;> simpa [u, s, f, Nat.cast_add, Nat.cast_one, add_assoc] using ht'

/-- The full outer rectangle has uniformly small centered Gaussian mass. -/
theorem referenceLatticeTorusShellPair_outer_centeredGaussian_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 → ∀ ω ν : Bool,
      (∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
                (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal ε := by
  obtain ⟨H₁, hneg⟩ := referenceLatticeTorusShellPair_outer_negative_tail_small χ K hK hdet (ε/2) (by positivity)
  obtain ⟨H₂, hpos⟩ := referenceLatticeTorusShellPair_outer_nonnegative_tail_small χ K hK hdet (ε/2) (by positivity)
  refine ⟨max H₁ H₂, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM ω ν
  have hn := hneg H N (le_trans (le_max_left _ _) hH) hHN B hBK t ht hB M hM.le ω ν
  have hp := hpos H N (le_trans (le_max_right _ _) hH) hHN B hBK t ht hB ω ν
  have hn' : (∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (-1),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν
                (QuotientAddGroup.mk x)‖ₑ) ≤ ENNReal.ofReal (ε/2) := by
    exact (le_self_add : _ ≤ _ + _).trans hn
  rw [referenceLattice_outer_shell_interval M H N hM.le hHN] at hn' ⊢
  simp_rw [referenceLattice_shell_sum_split_zero M hM N, Finset.sum_add_distrib]
  apply (add_le_add hn' ?_).trans
    (show ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal ε by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      convert le_rfl using 1 <;> congr 1 <;> ring)
  rw [referenceLattice_high_shell_sum_reindex H N hHN]
  simp_rw [referenceLattice_nonnegative_shell_sum_reindex N]
  rw [referenceLattice_nat_high_shell_sum_reindex H N hHN] at hp
  simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using hp

/-- Both disjoint pieces of the outer shell rectangle have uniformly small
centered Gaussian mass. -/
theorem referenceLatticeTorusShellPair_outer_twoRectangles_tail_small
    (χ : ReferenceLatticeProfile) (K : Set (Matrix (Fin 2) (Fin 2) ℝ))
    (hK : IsCompact K) (hdet : ∀ B ∈ K, |B.det| = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H N : ℕ, H₀ ≤ H → H ≤ N →
      ∀ B ∈ K, ∀ t : ℝ, 1 ≤ t → ∀ hB : (t • B).det ≠ 0,
      ∀ M : ℤ, M < 0 → ∀ ω ν : Bool,
      (∑ h ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν (QuotientAddGroup.mk x)‖ₑ) +
      (∑ h ∈ Finset.Icc (M+1) (H : ℤ),
        ∑ j ∈ Finset.Icc (M+1) (N : ℤ) \ Finset.Icc (M+1) (H : ℤ),
          ∫⁻ x in ZSpan.fundamentalDomain (referenceLatticePeriodBasis (t • B) hB),
            referenceLatticeCenteredGaussianWeight (t • B) x *
              ‖referenceLatticeTorusShellPair χ (t • B) h j ω ν (QuotientAddGroup.mk x)‖ₑ)
        ≤ ENNReal.ofReal ε := by
  obtain ⟨H₀, htail⟩ := referenceLatticeTorusShellPair_outer_centeredGaussian_tail_small χ K hK hdet (ε/2) (by positivity)
  refine ⟨H₀, ?_⟩
  intro H N hH hHN B hBK t ht hB M hM ω ν
  have h₁ := htail H N hH hHN B hBK t ht hB M hM ω ν
  have h₂ := htail H N hH hHN B hBK t ht hB M hM ν ω
  have hsub : Finset.Icc (M+1) (H : ℤ) ⊆ Finset.Icc (M+1) (N : ℤ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    constructor <;> omega
  apply (add_le_add h₁ ?_).trans
    (show ENNReal.ofReal (ε/2) + ENNReal.ofReal (ε/2) ≤ ENNReal.ofReal ε by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      convert le_rfl using 1 <;> congr 1 <;> ring)
  rw [Finset.sum_comm]
  apply le_trans ?_ h₂
  apply Finset.sum_le_sum
  intro j hj
  apply le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro h hh
  exact referenceLatticeTorusShellPair_centeredGaussian_integral_swap χ (t • B) hB h j ω ν

end TiltedIsing.Impl.RG
