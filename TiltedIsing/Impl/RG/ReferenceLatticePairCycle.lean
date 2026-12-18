-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticeShortCycle
public import TiltedIsing.Impl.RG.ReferenceLatticeBubble
import Mathlib.Tactic

/-! # Two-current carrier cycles -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- The Fourier weight of a free two-current cycle, with the minus sign from
the transposition and one inverse area per density. -/
theorem referenceLatticeTorusPairWeight_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    -(∑ k : ReferenceLatticeRetainedMode χ B hB N,
      ((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeRawPropagatorMultiplier χ B N ω (k.val + p)) *
      ((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeRawPropagatorMultiplier χ B N ω k.val)) =
      -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeTorusBubble χ B hB N ω p) := by
  unfold referenceLatticeTorusBubble
  rw [Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Summing the two retained labels constrained by transfer conservation
leaves the one free loop sum of the bubble. When the translated label
is outside the carrier its cutoff multiplier vanishes. -/
theorem referenceLatticeTorusPairedLabels_eq_neg_bubble
    (χ : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool) (p : ℤ × ℤ) :
    -(∑ k : ReferenceLatticeRetainedMode χ B hB N,
      ∑ j : ReferenceLatticeRetainedMode χ B hB N,
        if j.val - k.val = p then
          ((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticePropagatorMultiplier χ B hB N ω j) *
          ((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticePropagatorMultiplier χ B hB N ω k)
        else 0) =
      -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeTorusBubble χ B hB N ω p) := by
  classical
  rw [← referenceLatticeTorusPairWeight_eq_neg_bubble χ B hB N ω p]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k.val + p ∈ referenceLatticeRetainedModeSet χ B N
  · let j : ReferenceLatticeRetainedMode χ B hB N := ⟨k.val + p, hk⟩
    rw [Finset.sum_eq_single j]
    · have hj : j.val - k.val = p := by dsimp [j]; abel
      simp only [hj, if_true]
      rfl
    · intro j' _ hne
      have h : j'.val - k.val ≠ p := by
        intro he
        apply hne
        apply Subtype.ext
        exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)
      simp [h]
    · simp
  · have hz : referenceLatticeCutoffMultiplier χ B N (k.val + p) = 0 := by
      simpa only [referenceLatticeRetainedModeSet, Set.mem_setOf_eq, not_not] using hk
    have hraw : referenceLatticeRawPropagatorMultiplier χ B N ω (k.val + p) = 0 := by
      simp [referenceLatticeRawPropagatorMultiplier, hz]
    simp only [hraw, mul_zero, zero_mul]
    apply Finset.sum_eq_zero
    intro j _
    have h : j.val - k.val ≠ p := by
      intro h
      have he : j.val = k.val + p := (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
      exact hk (he ▸ j.property)
    simp [h]

/-- A monochiral pair at opposite transfers is the negative torus bubble,
with the inverse area left by its two current insertions. -/
theorem referenceLatticeGroupedCycleWeight_eq_pairBubble
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0) (N : ℕ) (ω : Bool)
    (hcard : Fintype.card A = 2) (i j : A) (hij : i ≠ j) (q : ℤ × ℤ) :
    let a := referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N)
    let p := fun k => if k = i then q else -q
    referenceDensityGroupedCycleWeight
      (fun k => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) ω (p k))
      (fun k => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier (a k).1 (a k).2) =
      -((referenceLatticeDatum profile B hB N).volume⁻¹ * referenceLatticeTorusBubble profile B hB N ω q) := by
  intro a p
  have hfin : ({i, j} : Finset A) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard]
    simp [hij]
  have hall (k : A) : k = i ∨ k = j := by
    have hk : k ∈ ({i, j} : Finset A) := hfin.symm ▸ Finset.mem_univ k
    simpa using hk
  let S := {τ : Equiv.Perm A // ∀ i j, τ.SameCycle i j}
  let σ : S := ⟨Equiv.swap i j, by
    intro x y
    have h : (Equiv.swap i j).SameCycle i j := by
      simpa only [Equiv.swap_apply_left] using (Equiv.Perm.SameCycle.refl (Equiv.swap i j) i).apply_right
    rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
    · exact Equiv.Perm.SameCycle.refl _ _
    · exact h
    · exact h.symm
    · exact Equiv.Perm.SameCycle.refl _ _⟩
  letI : Unique S := ⟨⟨σ⟩, fun τ => by
    apply Subtype.ext
    have hnotfixed (x : A) : τ.val x ≠ x := by
      letI : Nontrivial A := ⟨⟨i, j, hij⟩⟩
      exact (show τ.val.IsCycleOn Set.univ from
        ⟨τ.val.bijOn (fun _ => Iff.rfl), fun x _ y _ => τ.property x y⟩).apply_ne
          Set.nontrivial_univ (Set.mem_univ x)
    apply Equiv.ext
    intro x
    change τ.val x = Equiv.swap i j x
    rcases hall x with hx | hx
    · rw [hx, Equiv.swap_apply_left]
      exact (hall _).resolve_left (hnotfixed i)
    · rw [hx, Equiv.swap_apply_right]
      exact (hall _).resolve_right (hnotfixed j)⟩
  unfold referenceDensityGroupedCycleWeight
  simp_rw [Fintype.sum_unique]
  change (∑ b : A → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N))),
    ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) * ∏ k,
    referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) ω (p k) (b k) (b (Equiv.swap i j k)) *
      ((referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier (a (b k)).1 (a (b k)).2)) = _
  rw [Equiv.Perm.sign_swap hij, ← Finset.mul_sum,
    referenceLatticeCarrierCycleOrderWeight_eq_retained (referenceLatticeDatum profile B hB N) ω (Equiv.swap i j) p, hcard]
  change (((-1 : ℤ) : ℂ)) * ((referenceLatticeVolume B : ℂ)⁻¹ ^ 2 *
    ∑ b : A → ReferenceLatticeRetainedMode profile B hB N,
      if ∀ k, (b k).val - (b (Equiv.swap i j k)).val = p k then
        ∏ k, referenceLatticePropagatorMultiplier profile B hB N ω (b k) else 0) =
    -((referenceLatticeVolume B : ℂ)⁻¹ * referenceLatticeTorusBubble profile B hB N ω q)
  rw [← referenceLatticeTorusPairedLabels_eq_neg_bubble profile B hB N ω q]
  let R := ReferenceLatticeRetainedMode profile B hB N
  let e : (A → R) ≃ R × R :=
    { toFun := fun b => (b j, b i)
      invFun := fun t k => if k = i then t.2 else t.1
      left_inv := by
        intro b
        funext k
        rcases hall k with rfl | rfl <;> simp [hij.symm]
      right_inv := by intro t; simp [hij.symm] }
  let G := referenceLatticePropagatorMultiplier profile B hB N ω
  let f (t : R × R) : ℂ := if t.2.val - t.1.val = q then G t.2 * G t.1 else 0
  have hp (b : A → R) :
      (∀ k, (b k).val - (b (Equiv.swap i j k)).val = p k) ↔ (b i).val - (b j).val = q := by
    constructor
    · intro h
      simpa [p] using h i
    · intro h k
      rcases hall k with rfl | rfl
      · simpa [p] using h
      · simpa [p, hij.symm, neg_sub] using congrArg Neg.neg h
  have hprod (b : A → R) : (∏ k, G (b k)) = G (b i) * G (b j) := by
    rw [← hfin, Finset.prod_insert (by simp [hij]), Finset.prod_singleton]
  have he : (∑ b : A → R, if ∀ k, (b k).val - (b (Equiv.swap i j k)).val = p k then
      ∏ k, G (b k) else 0) = ∑ t, f t := by
    apply Fintype.sum_equiv e
    intro b
    simp only [hp, hprod, f, e, Equiv.coe_fn_mk]
  rw [he, Fintype.sum_prod_type]
  norm_num
  congr 1
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  by_cases h : l.val - k.val = q
  · simp only [f, h, ite_true, G]
    ring
  · simp [f, h]

end TiltedIsing.Impl.RG
