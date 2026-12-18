-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusUVNativeGram
import TiltedIsing.Impl.RG.JetKernelFiniteVolumeShellGram
import Mathlib.Tactic

/-! # A common Gram factor for the two periodic cutoff rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Lozenge
open scoped InnerProductSpace

/-- All bounded multipliers on the same moving Fourier grid share the
normalized plane-wave factor. A column can choose its multiplier
independently. The modulus of the multiplier is charged only on the
other factor. -/
theorem vacuumFirstChange_periodic_commonGram
    {J : Type*} (T : RGTorusShape) (y : Fin 3 → ℂ)
    (m : J → ℝ × ℝ → ℂ) (c : J → ℂ) (B : J → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hc : ∀ j, ‖c j‖ ≤ 1) (hm : ∀ j k, ‖m j k‖ ≤ B j) :
    let Q := HexCoord ⧸ torusFirstStepModePeriodLattice T
    let H := EuclideanSpace ℂ (AddChar Q ℂ)
    ∃ W : Q → H, ∃ R : J → Q → H,
      (∀ j x z, c j * torusFirstStepMovingPeriodicRow T y (m j) (x - z) = ⟪W x, R j z⟫_ℂ) ∧
      (∀ x, ‖W x‖ ≤ 1) ∧ ∀ j z, ‖R j z‖ ≤ B j := by
  classical
  intro Q H
  let N := Fintype.card (HexCoord ⧸ rgPeriodLattice T.basis)
  let a (x : Q) (χ : AddChar Q ℂ) := χ (-x)
  let b (p : J × Q) (χ : AddChar Q ℂ) :=
    c p.1 * χ p.2 * m p.1 (torusFirstStepActualModeMomentum y χ)
  have hN : (0 : ℝ) < N := by
    exact_mod_cast Fintype.card_pos (α := HexCoord ⧸ rgPeriodLattice T.basis)
  have hcard : Fintype.card (AddChar Q ℂ) = N := by
    rw [AddChar.card_eq]
    exact Fintype.card_congr (torusFirstStepModeQuotientEquiv T).toEquiv.symm
  have hmass : (N : ℝ)⁻¹ * ∑ _χ : AddChar Q ℂ, ‖(1 : ℂ)‖ ≤ 1 := by
    rw [norm_one, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one,
      inv_mul_cancel₀ hN.ne']
  have hb (p : J × Q) (χ : AddChar Q ℂ) : ‖b p χ‖ ≤ B p.1 := by
    unfold b
    rw [norm_mul, norm_mul, χ.norm_apply, mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc _)).trans (hm _ _)
  obtain ⟨W, R, hWR, hW, hR⟩ := finiteSpectral_gram_of_mass
    (N : ℝ)⁻¹ 1 (inv_nonneg.mpr hN.le) zero_le_one (fun _ => (1 : ℂ)) a b
    (fun _ => 1) (fun p => B p.1) (fun _ => zero_le_one) (fun p => hB p.1)
    (fun x χ _ => (χ.norm_apply (-x)).le) (fun p χ _ => hb p χ) hmass
  refine ⟨W, fun j z => R (j,z), fun j x z => ?_, fun x => by simpa using hW x,
    fun j z => by simpa using hR (j,z)⟩
  rw [← hWR]
  change c j * ((N : ℂ)⁻¹ * ∑ χ : AddChar Q ℂ,
    m j (torusFirstStepActualModeMomentum y χ) * χ (-(x - z))) =
    (((N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ χ : AddChar Q ℂ, a x χ * b (j,z) χ * 1
  rw [Complex.ofReal_inv, Complex.ofReal_natCast, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro χ _
  rw [neg_sub, sub_eq_neg_add, AddChar.map_add_eq_mul]
  simp only [a, b]
  ring

/-- A column mask for the cutoff difference can be applied before the
patch multiplication. The patch combines only the small difference
vectors. This bound permits a mask that splits an endpoint in the middle
of its patch and keeps the full unmasked patch Gram cost. -/
theorem vacuumFirstChange_patchMix_gram
    {I H K : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (A C Δ : Matrix I I ℂ) (keep : I → Bool)
    (U V : I → H) (P Q : I → K)
    (hC : ∀ i j, (C * A) i j = ⟪U i,V j⟫_ℂ)
    (hΔ : ∀ i j, Δ i j = ⟪P i,Q j⟫_ℂ)
    (ε : ℝ) (hε : 0 ≤ ε) (hP : ∀ i, ‖P i‖ ≤ ε) (hQ : ∀ j, ‖Q j‖ ≤ ε) :
    let mixed : Matrix I I ℂ := fun i j => C i j + if keep j then Δ i j else 0
    ∃ L R : I → WithLp 2 (H × K),
      (∀ i j, (mixed * A) i j = ⟪L i,R j⟫_ℂ) ∧
      (∀ i, ‖L i‖ ^ 2 ≤ ‖U i‖ ^ 2 + ε ^ 2) ∧
      ∀ j, ‖R j‖ ^ 2 ≤ ‖V j‖ ^ 2 + (ε * ∑ k, ‖A k j‖) ^ 2 := by
  intro mixed
  let S (j : I) : K := ∑ k, if keep k then A k j • Q k else 0
  let L (i : I) : WithLp 2 (H × K) := WithLp.toLp 2 (U i,P i)
  let R (j : I) : WithLp 2 (H × K) := WithLp.toLp 2 (V j,S j)
  refine ⟨L,R,?_,?_,?_⟩
  · intro i j
    have hh : ⟪P i,S j⟫_ℂ =
        ∑ k, (if keep k then Δ i k else 0) * A k j := by
      rw [show S j = ∑ k, if keep k then A k j • Q k else 0 from rfl, inner_sum]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : keep k
      · simp only [hk, ite_true, inner_smul_right, hΔ, mul_comm]
      · simp [hk]
    rw [show ⟪L i,R j⟫_ℂ = ⟪U i,V j⟫_ℂ + ⟪P i,S j⟫_ℂ from rfl, ← hC, hh]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    change (∑ k, (C i k + if keep k then Δ i k else 0) * A k j) = _
    simp only [add_mul, Finset.sum_add_distrib]
  · intro i
    change ‖WithLp.toLp 2 (U i,P i)‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖U i‖ ^ 2 + ‖P i‖ ^ 2 ≤ ‖U i‖ ^ 2 + ε ^ 2
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) (hP i) 2) _
  · intro j
    have hS : ‖S j‖ ≤ ε * ∑ k, ‖A k j‖ := by
      calc
        _ ≤ ∑ k, ‖if keep k then A k j • Q k else (0 : K)‖ := norm_sum_le _ _
        _ ≤ ∑ k, ε * ‖A k j‖ := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hk : keep k
          · rw [ite_eq_left hk, norm_smul, mul_comm ε]
            exact mul_le_mul_of_nonneg_left (hQ k) (norm_nonneg _)
          · rw [ite_eq_right hk, norm_zero]
            exact mul_nonneg hε (norm_nonneg _)
        _ = _ := by rw [Finset.mul_sum]
    change ‖WithLp.toLp 2 (V j,S j)‖ ^ 2 ≤ _
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖V j‖ ^ 2 + ‖S j‖ ^ 2 ≤ ‖V j‖ ^ 2 + (ε * ∑ k, ‖A k j‖) ^ 2
    exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hS 2) _

end TiltedIsing.Impl.RG.Packet3

