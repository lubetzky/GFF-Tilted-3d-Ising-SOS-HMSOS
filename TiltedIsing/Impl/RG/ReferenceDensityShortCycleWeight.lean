-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityCycleTraceChirality
public import TiltedIsing.Impl.RG.ReferenceDensityTorusChainWeights
public import TiltedIsing.Impl.RG.ReferenceDensityZeroTransferTraceLimits
import Mathlib.Tactic

/-! # Transfer constraints and short cycles -/

public section

open Classical
open scoped BigOperators

namespace TiltedIsing.Impl.RG

/-- At every cutoff, a free-current block with nonzero total transfer
has zero weight. -/
theorem referenceDensityGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ)
    (hp : (∑ i, p i) ≠ 0) :
    let a := referenceDensityTorusDecode L hL N
    referenceDensityGroupedCycleWeight
      (fun i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i))
      (fun j => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a j).1 (a j).2) = 0 := by
  intro a
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro σ _
  have hprod : (∏ i, referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
        (b i) (b (σ.val i)) *
      ((L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a (b i)).1 (a (b i)).2)) = 0 := by
    by_contra hn
    apply hp
    apply referenceDensityCycleTrace_totalTransfer_eq_zero σ.val p (fun i => (a (b i)).2.val)
    intro i
    by_contra hbad
    have hz : referenceDensityTorusDensityMatrix L hL N (χ i) (p i) (b i) (b (σ.val i)) = 0 := by
      simp only [referenceDensityTorusDensityMatrix]
      exact ite_eq_right (fun h => hbad h.2.2)
    exact (Finset.prod_ne_zero_iff.mp hn i (Finset.mem_univ i)) (by simp [hz])
  rw [hprod, mul_zero]

/-- The one-current cutoff coefficient vanishes by transfer conservation
and the quarter-turn symmetry of the zero-transfer trace. -/
theorem referenceDensityGroupedCycleWeight_eq_zero_of_card_eq_one
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ)
    (hcard : Fintype.card A = 1) (i : A) :
    let a := referenceDensityTorusDecode L hL N
    referenceDensityGroupedCycleWeight
      (fun i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i))
      (fun j => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a j).1 (a j).2) = 0 := by
  intro a
  letI : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
  letI : Unique A := ⟨⟨i⟩, fun x => Subsingleton.elim x i⟩
  by_cases hp : p i = 0
  · have hχ : χ = fun _ => χ i := funext fun j => congrArg χ (Subsingleton.elim j i)
    have hp' : p = 0 := funext fun j => (congrArg p (Subsingleton.elim j i)).trans hp
    rw [hχ, hp']
    let σ : {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j} :=
      ⟨1, fun i j => Equiv.Perm.sameCycle_one.mpr (Subsingleton.elim i j)⟩
    letI : Unique {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j} :=
      ⟨⟨σ⟩, fun _ => Subsingleton.elim _ _⟩
    have hsum (b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N))) :
        (∑ τ : {τ : Equiv.Perm A // ∀ i j, τ.SameCycle i j},
          ((Equiv.Perm.sign τ.val : ℤ) : ℂ) * ∏ j,
            referenceDensityTorusDensityMatrix L hL N (χ i) 0 (b j) (b (τ.val j)) *
             ((L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a (b j)).1 (a (b j)).2)) =
          ∏ j, referenceDensityTorusDensityMatrix L hL N (χ i) 0 (b j) (b j) *
             ((L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a (b j)).1 (a (b j)).2) := by
      rw [Fintype.sum_unique]
      have hd : (default : {τ : Equiv.Perm A // ∀ i j, τ.SameCycle i j}) = σ :=
        Subsingleton.elim _ _
      rw [hd]
      simp [σ]
    unfold referenceDensityGroupedCycleWeight
    simp_rw [Pi.zero_apply, hsum]
    have he := referenceDensityCycleOrderWeight_eq_retained L hL N (χ i)
      (1 : Equiv.Perm A) (fun _ => 0)
    simp only [Equiv.Perm.one_apply] at he
    rw [he, hcard, pow_one]
    simp only [sub_self, forall_const, ite_true]
    have hprod (b : A → ReferenceDensityRetainedMode L hL N) :
        (∏ j, referenceDensityPropagatorMultiplier L hL N (χ i) (b j)) =
          referenceDensityPropagatorMultiplier L hL N (χ i) (b i) := by
      rw [Fintype.prod_unique]
      rfl
    simp_rw [hprod]
    let e : (A → ReferenceDensityRetainedMode L hL N) ≃ ReferenceDensityRetainedMode L hL N :=
      { toFun := fun b => b i
        invFun := fun k _ => k
        left_inv := fun b => funext fun j => congrArg b (Subsingleton.elim i j)
        right_inv := fun _ => rfl }
    have he' := Fintype.sum_equiv e
      (fun b => referenceDensityPropagatorMultiplier L hL N (χ i) (b i))
      (referenceDensityPropagatorMultiplier L hL N (χ i)) (fun _ => rfl)
    rw [he']
    rw [Finset.mul_sum]
    suffices h : referenceDensityZeroTransferTrace L hL N (χ i) 1 = 0 by
      simpa only [referenceDensityZeroTransferTrace, pow_one] using h
    apply referenceDensityZeroTransferTrace_eq_zero_of_phase_ne_one
    simp only [pow_one]
    intro h
    have he := congrArg Complex.re h
    cases hχi : χ i <;> simp [hχi] at he
  · exact referenceDensityGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero L hL N χ p
      (by rwa [Fintype.sum_unique])

/-- A monochiral pair at opposite transfers is the negative torus bubble,
with the inverse area left by its two current insertions. -/
theorem referenceDensityGroupedCycleWeight_eq_pairBubble
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (N : ℕ) (ω : Bool)
    (hcard : Fintype.card A = 2) (i j : A) (hij : i ≠ j) (q : ℤ × ℤ) :
    let a := referenceDensityTorusDecode L hL N
    let p := fun k => if k = i then q else -q
    referenceDensityGroupedCycleWeight
      (fun k => referenceDensityTorusDensityMatrix L hL N ω (p k))
      (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a k).1 (a k).2) =
      -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N ω q) := by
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
  change (∑ b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
    ((Equiv.Perm.sign (Equiv.swap i j) : ℤ) : ℂ) * ∏ k,
    referenceDensityTorusDensityMatrix L hL N ω (p k) (b k) (b (Equiv.swap i j k)) *
      ((L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N (a (b k)).1 (a (b k)).2)) = _
  rw [Equiv.Perm.sign_swap hij, ← Finset.mul_sum,
    referenceDensityCycleOrderWeight_eq_retained L hL N ω (Equiv.swap i j) p, hcard,
    ← referenceDensityTorusPairedLabels_eq_neg_bubble]
  let R := ReferenceDensityRetainedMode L hL N
  let e : (A → R) ≃ R × R :=
    { toFun := fun b => (b j, b i)
      invFun := fun t k => if k = i then t.2 else t.1
      left_inv := by
        intro b
        funext k
        rcases hall k with rfl | rfl <;> simp [hij.symm]
      right_inv := by intro t; simp [hij.symm] }
  let G := referenceDensityPropagatorMultiplier L hL N ω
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
