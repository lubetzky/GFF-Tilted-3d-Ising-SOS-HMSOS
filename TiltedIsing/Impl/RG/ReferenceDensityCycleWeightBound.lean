-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceDensityShortCycleWeight
public import TiltedIsing.Impl.RG.ReferenceDensityOrderedTraceWeight
import TiltedIsing.Impl.RG.ReferenceDensityFullBubbleBound
import Mathlib.Tactic

/-! # Transfer-uniform free-cycle majorants at fixed volume -/

public section

open Classical
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- At fixed volume and block size every normalized free-cycle weight
has a bound uniform in the cutoff and the transfers. The two-current
block uses the uniform bubble estimate. Larger blocks use absolute
summability in the single shifted loop variable. -/
theorem referenceDensityGroupedCycleWeight_uniformBound
    {A : Type*} [Fintype A] [DecidableEq A]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ),
      let D := fun i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i)
      let G := fun i => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
        (referenceDensityTorusDecode L hL N i).1 (referenceDensityTorusDecode L hL N i).2
      ‖referenceDensityGroupedCycleWeight D G‖ ≤ C := by
  let S := {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}
  let d := Fintype.card A
  let Q := ‖(((L : ℂ)^2)⁻¹)‖
  obtain ⟨B, hB, hbubble⟩ := referenceDensityTorusBubble_uniformBound
  let B₃ (ω : Bool) := d * ∑' k : ℤ × ℤ, ‖referenceDensityUncutMultiplier L ω k‖ ^ d
  have hB₃ (ω : Bool) : 0 ≤ B₃ ω := by
    dsimp [B₃]
    exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
  let B' := ∑ s : S, ‖((Equiv.Perm.sign s.val : ℤ) : ℂ)‖ *
    (Q^d * (B₃ true + B₃ false))
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (add_nonneg (hB₃ _) (hB₃ _)))
  refine ⟨Q * B + B', add_nonneg (mul_nonneg (norm_nonneg _) hB.le) hB', ?_⟩
  intro N χ p D G
  have hnonneg : 0 ≤ Q * B + B' := add_nonneg (mul_nonneg (norm_nonneg _) hB.le) hB'
  by_cases htotal : (∑ i, p i) = 0
  swap
  · rw [referenceDensityGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero L hL N χ p htotal,
      norm_zero]
    exact hnonneg
  by_cases hχ : ∀ i, χ i = χ a
  swap
  · have hz : referenceDensityGroupedCycleWeight D G = 0 := by
      obtain ⟨b, hb⟩ := not_forall.mp hχ
      unfold referenceDensityGroupedCycleWeight
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro σ _
      have he := referenceDensityCycleOrderWeight_eq_zero_of_mixedChirality
        L hL N χ σ.val σ.property p ⟨b, a, hb⟩
      dsimp only at he
      rw [he, mul_zero]
    rwa [hz, norm_zero]
  by_cases hd₁ : d = 1
  · rw [referenceDensityGroupedCycleWeight_eq_zero_of_card_eq_one L hL N χ p hd₁ a, norm_zero]
    exact hnonneg
  have hχ' : χ = fun _ => χ a := funext hχ
  by_cases hd₂ : d = 2
  · letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < d; omega)
    obtain ⟨b, hba⟩ := exists_ne a
    have hab := hba.symm
    have hfin : ({a, b} : Finset A) = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, show Fintype.card A = 2 from hd₂]
      simp [hab]
    have hb : p b = -p a := by
      rw [← hfin, Finset.sum_insert (by simp [hab]), Finset.sum_singleton] at htotal
      exact eq_neg_of_add_eq_zero_right htotal
    have hp : p = fun i => if i = a then p a else -p a := by
      funext i
      have hi : i ∈ ({a, b} : Finset A) := hfin.symm ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp
      · have hi' : i = b := Finset.mem_singleton.mp hi
        subst i
        simp [hba, hb]
    have hz : referenceDensityGroupedCycleWeight D G =
        -(((L : ℂ)^2)⁻¹ * referenceDensityTorusBubble L hL N (χ a) (p a)) := by
      dsimp only [D, G]
      conv_lhs => rw [hχ', hp]
      exact referenceDensityGroupedCycleWeight_eq_pairBubble L hL N (χ a) hd₂ a b hab (p a)
    rw [hz, norm_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbubble L hL hL₁ N (χ a) (p a)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right hB')
  have hlen : 3 ≤ d := by
    haveI : Nonempty A := ⟨a⟩
    have hpos : 0 < d := Fintype.card_pos
    omega
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < d; omega)
  let e := referenceDensityAnchoredCycleEquiv a
  let ω := χ a
  have hone (σ : S) :
      ‖∑ b : A → Fin (Fintype.card (ReferenceDensityTorusFieldMode L hL N)),
        ∏ i, D i (b i) (b (σ.val i)) * G (b i)‖ ≤ Q^d * (B₃ true + B₃ false) := by
    let l := a :: (e σ).val
    have hn : l.Nodup := (e σ).property.1
    have hall : ∀ i, i ∈ l := (e σ).property.2
    have hU : l.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall fun i => List.mem_toFinset.mpr (hall i)
    have hsum : (l.map p).sum = 0 := by
      rw [← List.sum_toFinset p hn, hU, htotal]
    have hform : l.formPerm = σ.val := by
      dsimp only [l]
      rw [← referenceDensityAnchoredCycleEquiv_symm_val, e.symm_apply_apply]
    have hl : l.length = d := by
      change l.length = Fintype.card A
      rw [← Finset.card_univ (α := A), ← hU, List.toFinset_card_of_nodup hn]
    let shifts := referenceDensityCycleOffsets 0 (l.map fun i => -p i)
    have hslen : shifts.length = d := by simp [shifts, hl]
    have hterm := referenceDensityCycleOrderWeight_eq_orderedTrace L hL N ω l hn hall a p hsum
    dsimp only at hterm
    rw [hform] at hterm
    dsimp only [D, G]
    rw [hχ', hterm, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hshift : 2 < shifts.length := by omega
    have hcut := referenceDensityCutoffCycleProduct_tsum_norm_le L hL N ω shifts hshift
    change ‖∑' k : ℤ × ℤ, _‖ ≤ _
    exact ((norm_tsum_le_tsum_norm
      (referenceDensityCutoffCycleProduct_norm_summable L hL N ω shifts hshift)).trans
      (by
        rw [hslen] at hcut
        apply hcut.trans
        change B₃ ω ≤ _
        cases hω : ω
        · simpa only [hω] using le_add_of_nonneg_left (hB₃ true)
        · simpa only [hω] using le_add_of_nonneg_right (hB₃ false)))
  unfold referenceDensityGroupedCycleWeight
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun σ _ => (norm_mul _ _).le.trans
    (mul_le_mul_of_nonneg_left (hone σ) (norm_nonneg _)))).trans
  exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hB.le)

/-- At fixed complete-vertex degrees, finitely many cycle partitions
and the transfer-uniform bounds of their blocks give one majorant for
the actual normalized connected Wick weight. -/
theorem referenceDensityTorusGroupedWickWeight_uniformBound
    {V : Type*} [Fintype V] [LinearOrder V]
    (L : ℝ) (hL : 0 < L) (hL₁ : 1 ≤ L) (degree : V → ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ) (χ : (v : V) → Fin (degree v) → Bool)
        (p : (v : V) → Fin (degree v) → ℤ × ℤ),
        ‖referenceDensityTorusGroupedWickWeight L hL N degree χ p‖ ≤ C := by
  let q := Fintype.card (Σ v, Fin (degree v))
  let e : (Σ v, Fin (degree v)) ≃ Fin q := Fintype.equivFin _
  let owner (i : Fin q) := (e.symm i).1
  let P : Equiv.Perm (Fin q) → Setoid (Fin q) := Equiv.Perm.SameCycle.setoid
  let I := (Finset.univ : Finset (Equiv.Perm (Fin q))).image P
  let B (S : Setoid (Fin q)) (j : Quotient S) := {i : Fin q // Quotient.mk S i = j}
  have hB (S : Setoid (Fin q)) (j : Quotient S) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : B S j → Bool) (p : B S j → ℤ × ℤ),
        ‖referenceDensityGroupedCycleWeight
          (fun i => referenceDensityTorusDensityMatrix L hL N (χ i) (p i))
          (fun k => (L : ℂ)^2 * referenceDensityPropagatorMultiplier L hL N
            (referenceDensityTorusDecode L hL N k).1 (referenceDensityTorusDecode L hL N k).2)‖ ≤ C := by
    obtain ⟨i, hi⟩ := Quotient.exists_rep j
    exact referenceDensityGroupedCycleWeight_uniformBound L hL hL₁ (⟨i, hi⟩ : B S j)
  choose C hC using hB
  have hnonneg (S : Setoid (Fin q)) : 0 ≤ ∏ j, C S j :=
    Finset.prod_nonneg fun j _ => (hC S j).1
  let s := (referenceDensityPairedOccurrenceFamily owner).wickSign
  refine ⟨‖s‖ * ∑ S ∈ I, ∏ j, C S j,
    mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun S _ => hnonneg S), ?_⟩
  intro N χ p
  unfold referenceDensityTorusGroupedWickWeight
  dsimp only
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro S _
  split_ifs
  · rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun j _ => norm_nonneg _) (fun j _ =>
      (hC S j).2 N (fun i => χ (e.symm i.val).1 (e.symm i.val).2)
        (fun i => p (e.symm i.val).1 (e.symm i.val).2))
  · rw [norm_zero]
    exact hnonneg S

end TiltedIsing.Impl.RG
