-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.ReferenceLatticePairCycle
public import TiltedIsing.Impl.RG.ReferenceLatticeOrderedTrace
public import TiltedIsing.Impl.RG.ReferenceLatticeCycleChirality
import TiltedIsing.Impl.RG.ReferenceLatticeMixedBubbleDifference
import Mathlib.Tactic

/-! # Carrier cycle bounds -/

public section

open Classical
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

/-- At fixed volume and block size every normalized free-cycle weight
has a bound uniform in the cutoff and the transfers. The two-current
block uses the uniform bubble estimate. Larger blocks use absolute
summability in the single shifted loop variable. -/
theorem referenceLatticeGroupedCycleWeight_uniformBound_of_bubbleBound
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (a : A) (C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hbubble : ∀ (N : ℕ) (ω : Bool) (p : ℤ × ℤ),
      ‖referenceLatticeTorusBubble profile B hB N ω p‖ ≤ C₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ),
      let D := fun i => referenceLatticeCarrierDensityMatrix (referenceLatticeDatum profile B hB N) (χ i) (p i)
      let G := fun i => (referenceLatticeDatum profile B hB N).volume * (referenceLatticeDatum profile B hB N).multiplier
        (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) i).1 (referenceLatticeCarrierDecode (referenceLatticeDatum profile B hB N) i).2
      ‖referenceDensityGroupedCycleWeight D G‖ ≤ C := by
  let S := {σ : Equiv.Perm A // ∀ i j, σ.SameCycle i j}
  let d := Fintype.card A
  let Q := ‖(referenceLatticeVolume B : ℂ)⁻¹‖
  let B₃ (ω : Bool) := d * ∑' k : ℤ × ℤ, ‖referenceLatticeUncutMultiplier B ω k‖ ^ d
  have hB₃ (ω : Bool) : 0 ≤ B₃ ω := by
    dsimp [B₃]
    exact mul_nonneg (by positivity) (tsum_nonneg (fun _ => by positivity))
  let B' := ∑ s : S, ‖((Equiv.Perm.sign s.val : ℤ) : ℂ)‖ *
    (Q^d * (B₃ true + B₃ false))
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) (add_nonneg (hB₃ _) (hB₃ _)))
  refine ⟨Q * C₀ + B', add_nonneg (mul_nonneg (norm_nonneg _) hC₀) hB', ?_⟩
  intro N χ p D G
  have hnonneg : 0 ≤ Q * C₀ + B' := add_nonneg (mul_nonneg (norm_nonneg _) hC₀) hB'
  by_cases htotal : (∑ i, p i) = 0
  swap
  · rw [referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_totalTransfer_ne_zero (referenceLatticeDatum profile B hB N) χ p htotal,
      norm_zero]
    exact hnonneg
  by_cases hχ : ∀ i, χ i = χ a
  swap
  · obtain ⟨b, hb⟩ := not_forall.mp hχ
    have hz : referenceDensityGroupedCycleWeight D G = 0 :=
      referenceLatticeCarrierGroupedCycleWeight_eq_zero_of_mixedChirality
        (referenceLatticeDatum profile B hB N) χ p ⟨b, a, hb⟩
    rwa [hz, norm_zero]
  by_cases hd₁ : d = 1
  · rw [referenceLatticeGroupedCycleWeight_eq_zero_of_card_eq_one profile B hB N χ p hd₁ a, norm_zero]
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
        -((referenceLatticeDatum profile B hB N).volume⁻¹ * referenceLatticeTorusBubble profile B hB N (χ a) (p a)) := by
      dsimp only [D, G]
      conv_lhs => rw [hχ', hp]
      exact referenceLatticeGroupedCycleWeight_eq_pairBubble profile B hB N (χ a) hd₂ a b hab (p a)
    rw [hz, norm_neg, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hbubble N (χ a) (p a)) (norm_nonneg _)).trans
      (le_add_of_nonneg_right hB')
  have hlen : 3 ≤ d := by
    haveI : Nonempty A := ⟨a⟩
    have hpos : 0 < d := Fintype.card_pos
    omega
  letI : Nontrivial A := Fintype.one_lt_card_iff_nontrivial.mp (by change 1 < d; omega)
  let e := referenceDensityAnchoredCycleEquiv a
  let ω := χ a
  have hone (σ : S) :
      ‖∑ b : A → Fin (Fintype.card (ReferenceLatticeCarrierFieldMode (referenceLatticeDatum profile B hB N))),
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
    have hterm := referenceLatticeCycleOrderWeight_eq_orderedTrace profile B hB N ω l hn hall a p hsum
    dsimp only at hterm
    rw [hform] at hterm
    dsimp only [D, G]
    rw [hχ', hterm, norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hshift : 2 < shifts.length := by omega
    have hcut := referenceLatticeCutoffCycleProduct_tsum_norm_le profile B hB N ω shifts hshift
    change ‖∑' k : ℤ × ℤ, _‖ ≤ _
    exact ((norm_tsum_le_tsum_norm
      (referenceLatticeCutoffCycleProduct_norm_summable profile B hB N ω shifts hshift)).trans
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
  exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) hC₀)

/-- Every fixed lattice in a compact normalized shape family has a cutoff- and
transfer-independent free-cycle majorant. -/
theorem referenceLatticeGroupedCycleWeight_uniformBound_of_compactShape
    {A : Type*} [Fintype A] [DecidableEq A]
    (profile : ReferenceLatticeProfile)
    (K : Set (Matrix (Fin 2) (Fin 2) ℝ)) (hK : IsCompact K)
    (hdet : ∀ B ∈ K, B.det ≠ 0)
    (hvol : ∀ B ∈ K, referenceLatticeVolume B = 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S ∈ K)
    (t : ℝ) (ht : 0 < t) (hB : (t • S).det ≠ 0) (a : A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (χ : A → Bool) (p : A → ℤ × ℤ),
      let D := referenceLatticeDatum profile (t • S) hB N
      ‖referenceDensityGroupedCycleWeight
        (fun i => referenceLatticeCarrierDensityMatrix D (χ i) (p i))
        (fun i => D.volume * D.multiplier
          (referenceLatticeCarrierDecode D i).1 (referenceLatticeCarrierDecode D i).2)‖ ≤ C := by
  obtain ⟨C, hC, hbubble⟩ :=
    referenceLattice_compact_torusBubble_uniformBound profile K hK hdet hvol
  exact referenceLatticeGroupedCycleWeight_uniformBound_of_bubbleBound profile (t • S) hB a C hC
    (hbubble S hS t ht hB)

end TiltedIsing.Impl.RG
