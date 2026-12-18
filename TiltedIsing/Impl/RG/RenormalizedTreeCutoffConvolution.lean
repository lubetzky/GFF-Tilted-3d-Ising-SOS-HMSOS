-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RenormalizedTreeCutoffKernel
public import TiltedIsing.Impl.RG.RenormalizedTreeCovariantKernels
import Mathlib.Tactic

/-!
# External convolution retains unpinned covariance

Eq. (5.13) [`eq:infrared-endpoint-norm`]. Position tuples remain unpinned in
the algebra. Reanchoring below is used exclusively in the norm proof.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- Independent displacements of the external occurrences. -/
@[expose] def RenormalizedCovariantKernel.shift {n : ℕ} {k : ℝ × ℝ}
    (K : RenormalizedCovariantKernel n k) (b : Fin n → ℤ × ℤ) :
    RenormalizedCovariantKernel n k where
  value x := K.value (fun i => x i - b i)
  translate x a := by
    have he : (fun i => (x i + a) - b i) = fun i => (x i - b i) + a := by
      funext i; abel
    rw [he, K.translate]

/-- Reanchoring a displaced tuple is a bijection of relative coordinates. -/
@[expose] def renormalizedRelativeShiftEquiv {n : ℕ} (b : Fin (n + 1) → ℤ × ℤ) :
    RGAnchoredPositionTuple n ≃ RGAnchoredPositionTuple n where
  toFun z := ⟨fun i => z.1 i - b i + b 0, by dsimp only; rw [z.2]; abel⟩
  invFun z := ⟨fun i => z.1 i + b i - b 0, by dsimp only; rw [z.2]; abel⟩
  left_inv z := by apply Subtype.ext; funext i; dsimp; abel
  right_inv z := by apply Subtype.ext; funext i; dsimp; abel

/-- Independent slot translations preserve the unweighted pinned norm.
This uses covariance of K; it does not pin K in its representation. -/
theorem RenormalizedCovariantKernel.shift_pinnedNorm {n : ℕ} {k : ℝ × ℝ}
    (K : RenormalizedCovariantKernel (n + 1) k) (b : Fin (n + 1) → ℤ × ℤ) :
    (K.shift b).pinnedNorm (fun _ => 1) = K.pinnedNorm (fun _ => 1) := by
  rw [(K.shift b).pinnedNorm_eq_anchorMass _ 0, K.pinnedNorm_eq_anchorMass _ 0]
  simp only [RenormalizedCovariantKernel.anchorMass, mul_one, add_zero,
    RenormalizedCovariantKernel.shift]
  let e := renormalizedRelativeShiftEquiv b
  have he (z : RGAnchoredPositionTuple n) :
      ‖K.value (fun i => z.1 i - b i)‖ = ‖K.value (e z).1‖ := by
    have ht := K.norm_translate (e z).1 (-b 0)
    have hv : (fun i => (e z).1 i + -b 0) = fun i => z.1 i - b i := by
      funext i; dsimp [e, renormalizedRelativeShiftEquiv]; abel
    rw [hv] at ht
    exact ht
  simp_rw [he]
  exact e.tsum_eq (fun z => ENNReal.ofReal ‖K.value z.1‖)

/-- Joint external convolution with arbitrary scalar displacement weights.
The actual cutoff is obtained by the product of one kernel per leg. -/
@[expose] noncomputable def RenormalizedCovariantKernel.convolveExternal
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel n k)
    (c : (Fin n → ℤ × ℤ) → ℂ) : RenormalizedCovariantKernel n k :=
  RenormalizedCovariantKernel.tsum (fun b => (K.shift b).const_mul (c b))

/-- Convolution on every external leg, flavor by flavor after removing
its phase. This is an unpinned position kernel with the same character. -/
@[expose] noncomputable def RenormalizedCovariantKernel.projectExternal
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel n k)
    (D : InfraredShellData) (j : ℕ) : RenormalizedCovariantKernel n k :=
  K.convolveExternal (fun b => ∏ i, renormalizedExternalCutoffKernel D j (b i))

/-- Triangle inequality for the full pinned norm before specializing
convolution coefficients. Extended values retain divergent spatial sums. -/
theorem RenormalizedCovariantKernel.tsum_pinnedNorm_le
    {I : Type*} {n : ℕ} {k : ℝ × ℝ}
    (K : I → RenormalizedCovariantKernel (n + 1) k) :
    (RenormalizedCovariantKernel.tsum K).pinnedNorm (fun _ => 1) ≤
      ∑' i, (K i).pinnedNorm (fun _ => 1) := by
  simp_rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  simp only [RenormalizedCovariantKernel.anchorMass, add_zero, mul_one,
    RenormalizedCovariantKernel.tsum]
  calc
    _ ≤ ∑' z : RGAnchoredPositionTuple n,
        ∑' i, ENNReal.ofReal ‖(K i).value z.1‖ := by
      apply ENNReal.tsum_le_tsum
      intro z
      simpa only [← ofReal_norm] using
        (enorm_tsum_le_tsum_enorm (f := fun i => (K i).value z.1))
    _ = _ := ENNReal.tsum_comm

/-- Scalar coefficients pay their absolute value in the pinned norm. -/
theorem RenormalizedCovariantKernel.const_mul_pinnedNorm
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k) (c : ℂ) :
    (K.const_mul c).pinnedNorm (fun _ => 1) =
      ENNReal.ofReal ‖c‖ * K.pinnedNorm (fun _ => 1) := by
  simp_rw [RenormalizedCovariantKernel.pinnedNorm_eq_anchorMass _ _ 0]
  simp only [RenormalizedCovariantKernel.anchorMass, add_zero, mul_one,
    RenormalizedCovariantKernel.const_mul, norm_mul, ENNReal.ofReal_mul (norm_nonneg c)]
  exact ENNReal.tsum_mul_left

/-- Joint convolution pays only the absolute mass of its displacement
weights. Covariance supplies exact reanchoring in this norm proof. -/
theorem RenormalizedCovariantKernel.convolveExternal_pinnedNorm_le
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (c : (Fin (n + 1) → ℤ × ℤ) → ℂ) :
    (K.convolveExternal c).pinnedNorm (fun _ => 1) ≤
      (∑' b, ENNReal.ofReal ‖c b‖) * K.pinnedNorm (fun _ => 1) := by
  apply (RenormalizedCovariantKernel.tsum_pinnedNorm_le _).trans
  simp_rw [RenormalizedCovariantKernel.const_mul_pinnedNorm,
    RenormalizedCovariantKernel.shift_pinnedNorm]
  exact le_of_eq ENNReal.tsum_mul_right

/-- Tonelli factorization of independent nonnegative leg masses. -/
theorem renormalizedExternalLegMass (c : (ℤ × ℤ) → ENNReal) (n : ℕ) :
    (∑' b : Fin n → ℤ × ℤ, ∏ i, c (b i)) = (∑' z, c z) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => ℤ × ℤ)
    rw [← e.tsum_eq (fun b => ∏ i, c (b i)), ENNReal.tsum_prod']
    simp only [e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_mul_right, ih, pow_succ]
    exact mul_comm _ _

/-- Unweighted cutoff convolution costs one L¹ mass per external leg,
including the leg carrying the pin in the norm. -/
theorem RenormalizedCovariantKernel.projectExternal_pinnedNorm_le
    {n : ℕ} {k : ℝ × ℝ} (K : RenormalizedCovariantKernel (n + 1) k)
    (D : InfraredShellData) (j : ℕ) :
    (K.projectExternal D j).pinnedNorm (fun _ => 1) ≤
      (∑' z, ENNReal.ofReal ‖renormalizedExternalCutoffKernel D j z‖) ^ (n + 1) *
        K.pinnedNorm (fun _ => 1) := by
  have hh := K.convolveExternal_pinnedNorm_le
    (fun b => ∏ i, renormalizedExternalCutoffKernel D j (b i))
  have he (b : Fin (n + 1) → ℤ × ℤ) :
      ENNReal.ofReal ‖∏ i, renormalizedExternalCutoffKernel D j (b i)‖ =
        ∏ i, ENNReal.ofReal ‖renormalizedExternalCutoffKernel D j (b i)‖ := by
    rw [norm_prod, ENNReal.ofReal_prod_of_nonneg]
    intro i _; exact norm_nonneg _
  simp_rw [he] at hh
  rw [renormalizedExternalLegMass (fun z => ENNReal.ofReal
    ‖renormalizedExternalCutoffKernel D j z‖) (n + 1)] at hh
  exact hh

/-- Absolute per-leg constant is independent of the degree and scale.
The degree reserve pays `C^(n+1)`; it must not be treated as one constant
independent of the number of legs. -/
theorem renormalizedProjectExternal_uniform_pinnedNorm :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : InfraredShellData) (j : ℕ),
      2 * infraredScale D j ≤ 1 → ∀ (n : ℕ) (k : ℝ × ℝ)
      (K : RenormalizedCovariantKernel (n + 1) k),
      (K.projectExternal D j).pinnedNorm (fun _ => 1) ≤
        ENNReal.ofReal C ^ (n + 1) * K.pinnedNorm (fun _ => 1) := by
  obtain ⟨C,c,hC,hc,hb⟩ := renormalizedExternalCutoffKernel_bounds
  refine ⟨C,hC,?_⟩
  intro D j hs n k K
  have ht := (hb D j hs 0 (by positivity)).2.2
  have hm : (∑' z, ENNReal.ofReal ‖renormalizedExternalCutoffKernel D j z‖) ≤
      ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => norm_nonneg _)
      (renormalizedExternalCutoffKernel_summable D j).norm]
    apply ENNReal.ofReal_le_ofReal
    simpa [firstIntegrationExternalWeightedL1, firstIntegrationSpatialWeight] using ht
  exact (K.projectExternal_pinnedNorm_le D j).trans
    (mul_le_mul' (pow_le_pow_left' hm _) le_rfl)

end TiltedIsing.Impl.RG
