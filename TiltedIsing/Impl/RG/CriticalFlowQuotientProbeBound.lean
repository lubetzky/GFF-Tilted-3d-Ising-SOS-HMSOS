-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeMarkedNorm
import Mathlib.Tactic

/-! # From quotient row errors to critical momentum probes

See the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The twisted character in the finite row is the
same character as in the bulk Fourier symbol. Bounding its modulus
costs no power of the volume. At a fixed scale the winding reserve
then pays for the inverse momentum spacing.
-/

public section
open Classical
open scoped ENNReal
namespace TiltedIsing.Impl.RG

/-- A finite spinor row and its periodized planar counterpart are read
against the same allowed external characters. The volume factor has
already been removed by pinning one external occurrence. -/
theorem finiteVolumeRelativePeriodization_probe_error_le
    {ι : Type*} [Fintype ι] (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (χ : ι → AddChar (ℤ × ℤ) ℂ) (hχ : ∀ i x, ‖χ i x‖ = 1)
    (f : (ι → ℤ × ℤ) → ℂ) (hf : Summable (fun x => ‖f x‖))
    (F : (ι → (ℤ × ℤ) ⧸ Γ) → ℂ) :
    let τ := fun i => (χ i).compAddMonoidHom Γ.subtype
    let test := fun q => ∏ i, χ i (infraredTorusImageEquiv Γ (q i, 0))
    ‖(∑ q, F q * test q) - ∑' x, f x * ∏ i, χ i (x i)‖ ≤
      ∑ q, ‖F q - finiteVolumeRelativePeriodization Γ τ f q‖ := by
  dsimp only
  rw [← finiteVolumeRelativePeriodization_pairing Γ χ hχ f hf, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum
  intro q _
  rw [← sub_mul, norm_mul, norm_prod]
  simp [hχ]

/-- The degree-two slice of the dimensionless quotient norm bounds a
quadratic probe with all its jet labels. Each test entry includes the
unit-modulus external phases and a product of momentum components of
modulus at most the shell scale. The factor 2 is the degree-two
factorial. -/
theorem finiteVolumeJetRowNorm_quadratic_probe_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype ((ℤ × ℤ) ⧸ Γ)]
    (K : (n : ℕ) → (Fin (n + 2) → JetLeg) → (Fin (n + 1) → (ℤ × ℤ) ⧸ Γ) → ℂ)
    (test : (Fin 2 → JetLeg) → (Fin 1 → (ℤ × ℤ) ⧸ Γ) → ℂ)
    {κ ρ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 < s)
    (htest : ∀ a q, ‖test a q‖ ≤ s ^ jetWordOrder a) :
    ENNReal.ofReal (ρ ^ 2 / (2 * s) * ‖∑ a, ∑ q, K 0 a q * test a q‖) ≤
      finiteVolumeJetRowNorm Γ K κ ρ s := by
  unfold finiteVolumeJetRowNorm
  refine le_trans ?_ (ENNReal.le_tsum 0)
  norm_num only [Nat.cast_zero, Nat.zero_add, Nat.factorial, Nat.cast_ofNat]
  have hnorm : ‖∑ a, ∑ q, K 0 a q * test a q‖ ≤ ∑ a, ∑ q,
      (s ^ jetWordOrder a *
        Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
          ‖K 0 a q‖ := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro a _
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro q _
    rw [norm_mul, mul_comm ‖K 0 a q‖]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    refine (htest a q).trans (le_mul_of_one_le_right (by positivity) ?_)
    exact Real.one_le_exp (by positivity)
  have hco : ENNReal.ofReal (ρ ^ 2 / (2 * s)) =
      ENNReal.ofReal (ρ ^ 2 * s ^ ((2 : ℝ) / 2 - 2)) * (2 : ENNReal)⁻¹ := by
    have hreal : ρ ^ 2 / (2 * s) = (ρ ^ 2 * s ^ ((2 : ℝ) / 2 - 2)) * (2 : ℝ)⁻¹ := by
      norm_num [Real.rpow_neg_one]
      ring
    rw [hreal, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  calc
    _ ≤ ENNReal.ofReal (ρ ^ 2 / (2 * s)) * ENNReal.ofReal (∑ a, ∑ q,
          (s ^ jetWordOrder a *
            Real.exp (κ * Real.sqrt (s * finiteVolumeJetDiameter Γ (Fin.cons 0 q)))) *
              ‖K 0 a q‖) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hnorm (by positivity))
    _ = _ := by
      rw [hco, mul_assoc, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), tsum_fintype]
      norm_num

/-- The charged Fourier momentum factors satisfy the test bound for
momenta within the scale in both coordinates. Unit boundary phases
therefore cost nothing in the quadratic quotient probe. -/
theorem finiteVolumeJetProbe_test_norm_le
    {n : ℕ} (a : Fin n → JetLeg) (p : Fin n → ℝ × ℝ)
    {s : ℝ} (hp : ∀ i j, |jetMomentumCoordinate (p i) j| ≤ s)
    (phase : ℂ) (hphase : ‖phase‖ ≤ 1) :
    ‖phase * jetWordMultiplier (fun i => (a i).1) (fun i => (a i).2) p‖ ≤ s ^ jetWordOrder a := by
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hphase).trans ?_
  unfold jetWordMultiplier jetWordOrder
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
  intro i _
  unfold jetLegMultiplier JetMultiIndex.order
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
  intro j _
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _) _
  have hsign : |jetLabelSign (a i).1| = 1 := by unfold jetLabelSign; split <;> norm_num
  simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, hsign] using hp i j

end TiltedIsing.Impl.RG
