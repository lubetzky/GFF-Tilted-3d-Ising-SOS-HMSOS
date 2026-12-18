-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelJoinedExterior
public import TiltedIsing.Impl.RG.JetKernelOneStepColorInputMass

import Mathlib.Data.Fintype.EquivFin

/-! # The common complete-colour partition for an ordinary child

Balance and exterior symmetry distribute a degree budget equally among
its balanced occurrence masks. This partition is independent of the
child kernel and applies after the joined spatial reweighting.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped ENNReal BigOperators

private def balancedColorMask {n : ℕ} (b : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i => b i = true).card =
    (Finset.univ.filter fun i => b i = false).card

private theorem balancedColorMask_blackCard {n : ℕ} (b : Fin n → Bool)
    (hb : balancedColorMask b) :
    Fintype.card {i // b i = true} = n / 2 := by
  rw [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (p := fun i => b i = true)
  simp only [Finset.card_univ, Fintype.card_fin, Bool.not_eq_true] at h
  unfold balancedColorMask at hb
  omega

private theorem balancedColorMask_permute {n : ℕ} (a b : Fin n → Bool)
    (ha : balancedColorMask a) (hb : balancedColorMask b) :
    ∃ π : Equiv.Perm (Fin n), b ∘ π = a := by
  let p i := a i = true
  let q i := b i = true
  have hpq : Fintype.card {i // p i} = Fintype.card {i // q i} :=
    (balancedColorMask_blackCard a ha).trans (balancedColorMask_blackCard b hb).symm
  let e : {i // p i} ≃ {i // q i} := Fintype.equivOfCardEq hpq
  let f : {i // ¬p i} ≃ {i // ¬q i} :=
    Fintype.equivOfCardEq (Fintype.card_compl_eq_card_compl p q hpq)
  refine ⟨Equiv.subtypeCongr e f, ?_⟩
  funext i
  change b ((Equiv.subtypeCongr e f) i) = a i
  by_cases hi : p i
  · simpa only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl, show a i = true from hi] using (e ⟨i, hi⟩).2
  · have h := (f ⟨i, hi⟩).2
    change ¬ b (f ⟨i, hi⟩).val = true at h
    have hai : a i = false := by simpa only [p, Bool.not_eq_true] using hi
    simpa only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi,
      Equiv.sumCongr_apply, Sum.map_inr, Equiv.sumCompl_apply_inr, hai, Bool.not_eq_true] using h

/-- The anchored sector norm is invariant under permutation of occurrences. -/
theorem item4_sectorNorm_comp {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) {n : ℕ} (a : Fin (n + 1) → JetLeg) (π : Equiv.Perm (Fin (n + 1))) :
    K.sectorNorm κ s n (a ∘ π) = K.sectorNorm κ s n a := by
  rw [K.sectorNorm_eq_at κ s n (a ∘ π) 0, K.sectorNorm_eq_at κ s n a 0]
  rw [← (jetRelativePermute π).tsum_eq]
  apply tsum_congr
  intro z
  simp only [add_zero]
  rw [jetRelativePermute_weight κ s a π z]
  congr 2
  change ‖K.value (n + 1) (a ∘ π) (fun i => (z.val ∘ π) i - z.val (π 0))‖ = _
  simp only [sub_eq_add_neg, JetKernel.norm_translate, K.antisymmetric, norm_mul]
  have hsign : ‖(Equiv.Perm.sign π : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  rw [hsign, one_mul]

private theorem item4_maskedDegreeNorm_comp {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) (π : Equiv.Perm (Fin (n + 2))) :
    K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask (b ∘ π)) =
      K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b) := by
  unfold JetKernel.maskedDegreeNorm
  congr 1
  rw [← (jetOccurrencePermute (A := JetLeg) π).tsum_eq]
  apply tsum_congr
  intro a
  change (if jetKernelOneStepWordColorMask (b ∘ π) (a ∘ π) then K.sectorNorm κ s (n + 1) (a ∘ π)
    else 0) = _
  have hmask : jetKernelOneStepWordColorMask (b ∘ π) (a ∘ π) ↔
      jetKernelOneStepWordColorMask b a := by
    unfold jetKernelOneStepWordColorMask
    constructor
    · intro h i
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h (π.symm i)
    · exact fun h i => h (π i)
  rw [hmask, item4_sectorNorm_comp]

private theorem balancedColorMask_of_balanced {n : ℕ} {a : Fin n → JetLeg}
    {b : Fin n → Bool} (hm : jetKernelOneStepWordColorMask b a)
    (ha : InfraredBalancedLabels (fun i => (a i).1)) : balancedColorMask b := by
  unfold balancedColorMask
  unfold InfraredBalancedLabels at ha
  have hblack : (Finset.univ.filter fun i => b i = true) =
      Finset.univ.filter fun i => (a i).1.val % 2 = 0 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm i]
  have hwhite : (Finset.univ.filter fun i => b i = false) =
      Finset.univ.filter fun i => (a i).1.val % 2 = 1 := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← Bool.not_eq_true, ← hm i]
    omega
  rwa [hblack, hwhite]

private theorem item4_maskedDegreeNorm_eq_zero {p : Fin 2 → ℝ × ℝ} (K : JetKernel p)
    (κ s : ℝ) (n : ℕ) (b : Fin (n + 2) → Bool) (hb : ¬ balancedColorMask b) :
    K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b) = 0 := by
  unfold JetKernel.maskedDegreeNorm
  suffices ∀ a, (if jetKernelOneStepWordColorMask b a then K.sectorNorm κ s (n + 1) a else 0) = 0 by
    simp only [this, tsum_zero, mul_zero]
  intro a
  split_ifs with hm
  · rw [K.sectorNorm_eq_at κ s (n + 1) a 0]
    have hK (x : Fin (n + 2) → ℤ × ℤ) : K.value (n + 2) a x = 0 :=
      K.support _ _ (fun h => hb (balancedColorMask_of_balanced hm h.2.2)) x
    simp only [hK, norm_zero, zero_mul, ENNReal.ofReal_zero, tsum_zero]
  · rfl

/-- There is one complete-colour partition of all ordinary child masses
at a fixed degree. Its weights work for every antisymmetric balanced
kernel, including each signed root as the base point varies. -/
theorem item4_exists_colorPartition (n : ℕ) :
    ∃ q : (Fin (n + 2) → Bool) → ENNReal, (∑ b, q b) ≤ 1 ∧
      ∀ (p : Fin 2 → ℝ × ℝ) (K : JetKernel p) (κ s : ℝ) (b : Fin (n + 2) → Bool),
        K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b) = q b * K.degreeNorm κ s n := by
  let B := (Finset.univ : Finset (Fin (n + 2) → Bool)).filter balancedColorMask
  let q (b : Fin (n + 2) → Bool) : ENNReal := if b ∈ B then (B.card : ENNReal)⁻¹ else 0
  have hq : (∑ b, q b) ≤ 1 := by
    have hsum : (∑ b, q b) = (B.card : ENNReal) * (B.card : ENNReal)⁻¹ := by
      simp only [q, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
    rw [hsum, mul_comm]
    exact ENNReal.inv_mul_le_one _
  refine ⟨q, hq, ?_⟩
  intro p K κ s b
  change K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b) = q b * K.degreeNorm κ s n
  have hmem (c : Fin (n + 2) → Bool) : c ∈ B ↔ balancedColorMask c := by simp [B]
  by_cases hb : b ∈ B
  · let m := K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask b)
    have he (c : Fin (n + 2) → Bool) :
        K.maskedDegreeNorm κ s n (jetKernelOneStepWordColorMask c) = if c ∈ B then m else 0 := by
      split_ifs with hc
      · obtain ⟨π, hπ⟩ := balancedColorMask_permute c b (hmem c |>.mp hc) (hmem b |>.mp hb)
        rw [← hπ, item4_maskedDegreeNorm_comp]
      · exact item4_maskedDegreeNorm_eq_zero K κ s n c (fun h => hc ((hmem c).mpr h))
    have hsum := K.sum_wordColorMask_degreeNorm κ s n
    simp only [he, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul] at hsum
    have hc₀ : (B.card : ENNReal) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨b, hb⟩).ne'
    dsimp only [q]
    rw [← hsum, if_pos hb, ← mul_assoc, ENNReal.inv_mul_cancel hc₀ (by simp), one_mul]
  · dsimp only [q]
    rw [if_neg hb, zero_mul]
    exact item4_maskedDegreeNorm_eq_zero K κ s n b (fun h => hb ((hmem b).mpr h))

end TiltedIsing.Impl.RG.Packet3
