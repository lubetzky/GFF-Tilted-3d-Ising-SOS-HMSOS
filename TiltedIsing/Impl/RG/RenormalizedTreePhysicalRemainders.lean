-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreePhysicalLocalization
import Mathlib.Tactic

/-! # Remainder estimates on the physical momentum carrier

§5.4.1 [`sec:infrared-scales`]. Momentum conservation is retained when reanchoring
physical Fourier kernels. Equal labels may then be exchanged before
absolute values, which is essential for repeated-flavor quartics.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Fourier phases multiply under addition of their momenta. -/
theorem infraredFourierPhase_add {k : ℕ}
    (p q : Fin (k + 1) → ℝ × ℝ) (x : RGAnchoredPositionTuple k) :
    rgOrderedKernelFourierPhase (p + q) x =
      rgOrderedKernelFourierPhase p x * rgOrderedKernelFourierPhase q x := by
  simp [rgOrderedKernelFourierPhase, sourceMomentumDot, Pi.add_apply,
    Prod.fst_add, Prod.snd_add, add_mul, Finset.sum_add_distrib,
    Complex.ofReal_sum, mul_add, Complex.exp_add]
  ring

/-- Conserving physical phases are unchanged by reanchoring, with
conservation modulo the reciprocal lattice rather than exact zero. -/
theorem infraredPhysicalPhase_permute {k : ℕ}
    (σ : Equiv.Perm (Fin (k + 1))) (q : Fin (k + 1) → ℝ × ℝ)
    (hq : InfraredReciprocalMomentum (∑ i, q i)) (x : RGAnchoredPositionTuple k) :
    rgOrderedKernelFourierPhase (q ∘ σ) (infraredAnchoredReindex σ x) =
      rgOrderedKernelFourierPhase q x := by
  have hsum : (∑ i, sourceMomentumDot (q (σ i))
      (rgIntegerDisplacement (x.1 (σ i) - x.1 (σ 0)))) =
      (∑ i, sourceMomentumDot (q i) (rgIntegerDisplacement (x.1 i))) -
        sourceMomentumDot (∑ i, q i) (rgIntegerDisplacement (x.1 (σ 0))) := by
    have hs := Equiv.sum_comp σ (fun i => sourceMomentumDot (q i)
      (rgIntegerDisplacement (x.1 i)))
    have hx := congrArg Prod.fst (Equiv.sum_comp σ q)
    have hy := congrArg Prod.snd (Equiv.sum_comp σ q)
    simp only [Prod.fst_sum, Prod.snd_sum] at hx hy
    simp only [sourceMomentumDot, rgIntegerDisplacement, Prod.fst_sub,
      Prod.snd_sub, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.sum_mul] at hs ⊢
    rw [hx, hy]
    simp only [Prod.fst_sum, Prod.snd_sum]
    linarith
  have he := congrArg (fun u : ℝ => Complex.exp (Complex.I * (u : ℂ))) hsum
  change Complex.exp (Complex.I * (∑ i, (sourceMomentumDot (q (σ i))
    (rgIntegerDisplacement (x.1 (σ i) - x.1 (σ 0))) : ℂ))) =
    Complex.exp (Complex.I * (∑ i, (sourceMomentumDot (q i)
      (rgIntegerDisplacement (x.1 i)) : ℂ)))
  simpa only [Complex.ofReal_sum, Complex.ofReal_sub, mul_sub, Complex.exp_sub,
    infraredReciprocal_character_eq_one hq, div_one] using he

/-- Physical Fourier coefficients alternate on the reciprocal conserving
carrier. This includes exchanges that move the anchored root. -/
theorem infraredPhysicalFourier_permute (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (σ : Equiv.Perm (Fin (k + 1)))
    (α : Fin (k + 1) → Fin 4) (q : Fin (k + 1) → ℝ × ℝ)
    (hq : InfraredReciprocalMomentum (∑ i, q i)) :
    rgOrderedKernelFourier W k (α ∘ σ) (q ∘ σ) =
      (Equiv.Perm.sign σ : ℤ) * rgOrderedKernelFourier W k α q := by
  unfold rgOrderedKernelFourier
  rw [← (infraredAnchoredReindex σ).tsum_eq]
  simp_rw [infraredKernel_reanchor_permute, infraredPhysicalPhase_permute σ q hq, mul_assoc]
  exact tsum_mul_left

/-- The Fourier transform is Lipschitz in external momenta around every
physical momentum, with the same first absolute spatial moment. -/
theorem infraredFourier_difference_bound (W : RGTranslationInvariantOrderedKernel)
    (k : ℕ) (α : Fin (k + 1) → Fin 4) (p q : Fin (k + 1) → ℝ × ℝ)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ i, momentumNorm (p i - q i) ≤ s) :
    ‖rgOrderedKernelFourier W k α p - rgOrderedKernelFourier W k α q‖ ≤
      rgOrderedKernelSpatialMoment W k 1 * s := by
  have heq : rgOrderedKernelFourier W k α p - rgOrderedKernelFourier W k α q =
      ∑' x : RGAnchoredPositionTuple k, W.coefficient (k + 1) α x.1 *
        (rgOrderedKernelFourierPhase p x - rgOrderedKernelFourierPhase q x) := by
    rw [rgOrderedKernelFourier, rgOrderedKernelFourier,
      ← (rgOrderedKernelFourier_summable W k α p).tsum_sub (rgOrderedKernelFourier_summable W k α q)]
    apply tsum_congr
    intro x
    ring
  have hp (x : RGAnchoredPositionTuple k) :
      ‖rgOrderedKernelFourierPhase p x - rgOrderedKernelFourierPhase q x‖ ≤
        s * rgAnchoredTupleLength x := by
    have he : p = q + (p - q) := by abel
    rw [he, infraredFourierPhase_add, ← mul_sub_one]
    have hn : ‖rgOrderedKernelFourierPhase q x‖ = 1 := by
      simp [rgOrderedKernelFourierPhase, Complex.norm_exp]
    rw [norm_mul, hn, one_mul]
    exact infraredOrderedPhase_sub_one_le x (p - q) h
  let b := fun x : RGAnchoredPositionTuple k =>
    ‖W.coefficient (k + 1) α x.1‖ * (1 + rgAnchoredTupleLength x) * s
  have hb : Summable b := by
    simpa only [b, pow_one] using (W.moment_summable k α 1).mul_right s
  have hbound (x : RGAnchoredPositionTuple k) :
      ‖W.coefficient (k + 1) α x.1 *
        (rgOrderedKernelFourierPhase p x - rgOrderedKernelFourierPhase q x)‖ ≤ b x := by
    rw [norm_mul]
    have hlen : 0 ≤ rgAnchoredTupleLength x :=
      Finset.sum_nonneg (fun _ _ => momentumNorm_nonneg _)
    calc
      _ ≤ ‖W.coefficient (k + 1) α x.1‖ * (s * rgAnchoredTupleLength x) :=
        mul_le_mul_of_nonneg_left (hp x) (norm_nonneg _)
      _ ≤ b x := by dsimp [b]; nlinarith [norm_nonneg (W.coefficient (k + 1) α x.1)]
  have hn := hb.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  rw [heq]
  apply ((norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hbound hb)).trans
  simp only [b, tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using
    infraredOrderedKernel_labelMoment_le W k 1 α) hs

end TiltedIsing.Impl.RG
