-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceAllocationProfiles
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-! # Summable source-order majorants for the counted field step -/

public section

namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- After the half-scale engineering conversion, the self series is
summable jointly in complete degree and source order. The degree mass
may already include the radius power for that order. -/
theorem sourceRGOutgoing_countedSelf_summable_of_childMajorant
    (A : ℕ → ℕ → ℝ) (hA : ∀ d m, 0 ≤ A d m)
    (hAs : Summable fun u : ℕ × ℕ => A u.1 u.2)
    {a τ : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hreserve : a + τ ≤ 4 / 5) :
    Summable fun u : ℕ × ℕ => jetKernelOneStepCountedSelf u.1 a τ * A u.1 u.2 := by
  have hC (d : ℕ) : 0 ≤ jetKernelOneStepCountedSelf d a τ := by
    unfold jetKernelOneStepCountedSelf
    positivity
  let C := 4 * jetKernelOneStepSelfConstant * τ ^ 2
  have hK (d : ℕ) : jetKernelOneStepCountedSelf d a τ ≤ C := by
    unfold jetKernelOneStepCountedSelf C
    calc
      _ ≤ 4 * (jetKernelOneStepSelfConstant * τ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (jetKernelOneStep_self_contraction_constant_bound d a τ ha hτ hreserve) (by norm_num)
      _ = _ := by ring
  exact (hAs.mul_left C).of_nonneg_of_le
    (fun u => mul_nonneg (hC u.1) (hA u.1 u.2))
    (fun u => mul_le_mul_of_nonneg_right (hK u.1) (hA u.1 u.2))

private noncomputable def branchingOrderRow {s : ℕ} (A : ℕ → ℕ → ℝ)
    (a τ ratio : ℝ) (u : (Fin s → ℕ) × ℕ) : ℝ :=
  jetKernelOneStepCountedBranching (fun i => u.1 i + 2) a τ ratio *
    ∑ c ∈ (Finset.univ : Finset (Fin s)).piAntidiag u.2, ∏ i, A (u.1 i) (c i)

private theorem branchingOrderRow_nonneg {s : ℕ} {A : ℕ → ℕ → ℝ} (hA : ∀ d m, 0 ≤ A d m)
    {a τ ratio : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hratio : 0 ≤ ratio) :
    0 ≤ branchingOrderRow (s := s) A a τ ratio := by
  intro u
  unfold branchingOrderRow
  apply mul_nonneg
  · unfold jetKernelOneStepCountedBranching
    positivity
  · exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hA _ _

set_option backward.isDefEq.respectTransparency false in
private theorem branchingOrderRow_fixedArity {s : ℕ} (hs : 2 ≤ s)
    (A : ℕ → ℕ → ℝ) (hA : ∀ d m, 0 ≤ A d m)
    (hAs : ∀ d, Summable (A d)) (hAT : Summable fun d => ∑' m, A d m)
    {a τ ratio : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hratio : 0 ≤ ratio)
    (hreserve : a + 4 * τ ≤ 1) :
    Summable (branchingOrderRow (s := s) A a τ ratio) ∧
    (∑' u, branchingOrderRow (s := s) A a τ ratio u) ≤
      (4 / ((s : ℝ) * (s - 1 : ℕ)) * ratio ^ (s - 1) * (1 / 2 : ℝ) ^ s) *
        (∑' d, ∑' m, A d m) ^ s := by
  let M (d : ℕ) := ∑' m, A d m
  let S := ∑' d, M d
  let C := 4 / ((s : ℝ) * (s - 1 : ℕ)) * ratio ^ (s - 1) * (1 / 2 : ℝ) ^ s
  let K (d : Fin s → ℕ) := jetKernelOneStepCountedBranching (fun i => d i + 2) a τ ratio
  have hK (d : Fin s → ℕ) : 0 ≤ K d := by
    dsimp only [K, jetKernelOneStepCountedBranching]
    positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hProd := jetKernelOneStep_dependent_product_rows
    (fun _ : Fin s => M) (fun _ => S) (fun _ d => tsum_nonneg (hA d)) (fun _ => hAT)
    (fun _ => le_rfl)
  have hPoint (d : Fin s → ℕ) : K d * ∏ i, M (d i) ≤ C * ∏ i, M (d i) :=
    mul_le_mul_of_nonneg_right
      (jetKernelOneStep_counted_branching_reserve (fun i => d i + 2) hs a τ ratio ha hτ hratio hreserve)
      (Finset.prod_nonneg fun _ _ => tsum_nonneg (hA _))
  have hUp := hProd.1.mul_left C
  have hSum := hUp.of_nonneg_of_le (fun d => mul_nonneg (hK d)
    (Finset.prod_nonneg fun _ _ => tsum_nonneg (hA _))) hPoint
  have hProfile (d : Fin s → ℕ) :=
    sourceAllocation_profile_tsum_of_summable (fun i => A (d i))
      (fun i => hA (d i)) (fun i => hAs (d i))
  let row := branchingOrderRow (s := s) A a τ ratio
  have hOrders (d : Fin s → ℕ) : (∑' m, row (d, m)) = K d * ∏ i, M (d i) := by
    change (∑' m, K d * (∑ c ∈ (Finset.univ : Finset (Fin s)).piAntidiag m, ∏ i, A (d i) (c i))) = _
    rw [tsum_mul_left, (hProfile d).2]
  have hRow : Summable row := (summable_prod_of_nonneg
    (branchingOrderRow_nonneg (s := s) hA ha hτ hratio)).mpr
      ⟨fun d => (hProfile d).1.mul_left (K d), (funext hOrders).symm ▸ hSum⟩
  refine ⟨hRow, ?_⟩
  change (∑' u, row u) ≤ C * S ^ s
  rw [hRow.tsum_prod, tsum_congr hOrders]
  refine (hSum.tsum_le_tsum hPoint hUp).trans ?_
  rw [tsum_mul_left]
  have hprod := mul_le_mul_of_nonneg_left hProd.2 hC
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using hprod

private theorem branchingOrderRow_geometric_le (r : ℕ) {ratio S : ℝ}
    (hratio : 0 ≤ ratio) (hS : 0 ≤ S) :
    (4 / (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) * ratio ^ (r + 2 - 1) *
      (1 / 2 : ℝ) ^ (r + 2)) * S ^ (r + 2) ≤
      (4 * (S / 2)) * ((ratio * S / 2) ^ r * (ratio * S / 2)) := by
  have hh : (1 : ℝ) ≤ (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) := by
    exact_mod_cast (show 1 ≤ (r + 2) * (r + 2 - 1) by
      exact Nat.mul_pos (by omega) (by omega))
  have hden : 4 / (((r + 2 : ℕ) : ℝ) * (r + 2 - 1 : ℕ)) ≤ 4 := div_le_self (by norm_num) hh
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hden (pow_nonneg hratio _))
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) _)) (pow_nonneg hS _)).trans_eq ?_
  rw [show r + 2 - 1 = r + 1 by omega]
  simp only [pow_succ ratio r, pow_succ (1 / 2 : ℝ) (r + 1), pow_succ S (r + 1),
    pow_succ (1 / 2 : ℝ) r, pow_succ S r, mul_pow, div_pow, one_pow]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The branching Taylor majorant is jointly summable over arity,
incoming degrees and source order. The source allocations enter as
their exact positive convolution. The smallness test is on the sum
of the dimensionless child masses at the proposed disc radius. -/
theorem sourceRGOutgoing_countedBranching_summable_of_childMajorant
    (A : ℕ → ℕ → ℝ) (hA : ∀ d m, 0 ≤ A d m)
    (hAs : Summable fun u : ℕ × ℕ => A u.1 u.2)
    {a τ ratio : ℝ} (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hratio : 0 ≤ ratio)
    (hreserve : a + 4 * τ ≤ 1)
    (hSmall : ratio * (∑' d, ∑' m, A d m) / 2 < 1) :
    Summable fun u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ =>
      jetKernelOneStepCountedBranching (fun i => u.2.1 i + 2) a τ ratio *
        ∑ c ∈ (Finset.univ : Finset (Fin (u.1 + 2))).piAntidiag u.2.2,
          ∏ i, A (u.2.1 i) (c i) := by
  let row (u : Σ r : ℕ, (Fin (r + 2) → ℕ) × ℕ) :=
    branchingOrderRow A a τ ratio u.2
  change Summable row
  have hRow : 0 ≤ row := fun u => branchingOrderRow_nonneg hA ha hτ hratio u.2
  have hInput := (summable_prod_of_nonneg (fun u : ℕ × ℕ => hA u.1 u.2)).mp hAs
  have hFibre (r : ℕ) := branchingOrderRow_fixedArity (s := r + 2) (by omega)
    A hA hInput.1 hInput.2 ha hτ hratio hreserve
  refine (summable_sigma_of_nonneg hRow).mpr ⟨fun r => (hFibre r).1, ?_⟩
  let S := ∑' d, ∑' m, A d m
  have hS : 0 ≤ S := tsum_nonneg fun _ => tsum_nonneg (hA _)
  let t := ratio * S / 2
  have ht₀ : 0 ≤ t := by dsimp only [t]; positivity
  have ht₁ : t < 1 := hSmall
  have hGeo : Summable (fun r : ℕ => 4 * (S / 2) * (t ^ r * t)) :=
    ((summable_geometric_of_lt_one ht₀ ht₁).mul_right t).mul_left _
  apply hGeo.of_nonneg_of_le (fun r => tsum_nonneg fun u => hRow ⟨r, u⟩)
  intro r
  exact (hFibre r).2.trans (branchingOrderRow_geometric_le r hratio hS)

end TiltedIsing.Impl.RG

end
