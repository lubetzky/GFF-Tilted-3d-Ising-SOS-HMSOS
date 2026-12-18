-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelLowEquivalence
public import TiltedIsing.Impl.RG.JetKernelSeries
import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
import Mathlib.Tactic

/-!
# Normal kernel sums on low-form classes

The norm-summable datum series can be paired term by term with any
full low family. The coefficientwise definition of the kernel series
is compatible with the exact class relation by absolute convergence.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

private theorem joint_lowForm_sector_summable
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst)
    (a : Fin (n + 2) → JetLeg) :
    Summable (fun ix : I × (Fin (n + 2) → ℤ × ℤ) =>
      ‖(K ix.1).value (n + 2) a ix.2 * ∏ j, φ.jetValue j (a j) (ix.2 j)‖) := by
  let M (j : Fin (n + 1)) :=
    ∫ q, ‖((φ j.succ (a j.succ).1).jet (a j.succ).2).density q‖
      ∂((φ j.succ (a j.succ).1).jet (a j.succ).2).spectralMeasure
  have hM (x : Fin (n + 2) → ℤ × ℤ) :
      ‖∏ j : Fin (n + 1), φ.jetValue j.succ (a j.succ) (x j.succ)‖ ≤ ∏ j, M j := by
    rw [norm_prod]
    apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    intro j _
    exact JetLowFunction.norm_value_le _ _
  have hpin : Summable (fun iv : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K iv.1).value (n + 2) a iv.2.val‖) := by
    apply (jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n a).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro v
    exact le_mul_of_one_le_right (norm_nonneg _)
      (Real.one_le_exp (mul_nonneg hκ (Real.sqrt_nonneg _)))
  let e := jetPositionAnchorEquiv (n + 1)
  let E : (I × (Fin (n + 2) → ℤ × ℤ)) → ((ℤ × ℤ) × (I × RGAnchoredPositionTuple (n + 1))) :=
    fun v => ((e v.2).1, (v.1, (e v.2).2))
  have hE : Function.Injective E := by
    intro v w h
    apply Prod.ext
    · exact congrArg (fun z => z.2.1) h
    · apply e.injective
      exact Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.2) h)
  have H := ((hφ (a 0)).mul_of_nonneg hpin (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)).mul_right (∏ j, M j)
  apply (H.comp_injective hE).of_nonneg_of_le (fun _ => norm_nonneg _)
  rintro ⟨i, x⟩
  change ‖(K i).value (n + 2) a x * ∏ j, φ.jetValue j (a j) (x j)‖ ≤
    ‖φ.jetValue 0 (a 0) (x 0)‖ * ‖(K i).value (n + 2) a (fun j => x j - x 0)‖ *
      ∏ j, M j
  have hx : ‖(K i).value (n + 2) a x‖ = ‖(K i).value (n + 2) a
      (fun j => x j - x 0)‖ := by
    simpa only [sub_add_cancel] using (K i).norm_translate (n + 2) a (fun j => x j - x 0) (x 0)
  rw [Fin.prod_univ_succ, norm_mul, norm_mul, hx]
  let A := ‖(K i).value (n + 2) a (fun j => x j - x 0)‖
  let B := ‖φ.jetValue 0 (a 0) (x 0)‖
  let C := ‖∏ j : Fin (n + 1), φ.jetValue j.succ (a j.succ) (x j.succ)‖
  change A * (B * C) ≤ B * A * ∏ j, M j
  rw [← mul_assoc, mul_comm A B]
  exact mul_le_mul_of_nonneg_left (hM x) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Normal convergence in the jet norm permits evaluating the full
low form inside the signed datum sum. -/
theorem JetKernel.lowForm_tsum_of_norms
    {I : Type*} {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) {κ ρ s : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    {R : ℝ} (n : ℕ) (φ : JetLowFamily R (n + 2)) (hφ : φ.SummableFirst) :
    (JetKernel.tsum K).lowForm n φ = ∑' i, (K i).lowForm n φ := by
  let F (a : Fin (n + 2) → JetLeg) (i : I) (x : Fin (n + 2) → ℤ × ℤ) :=
    (K i).value (n + 2) a x * ∏ j, φ.jetValue j (a j) (x j)
  have h (a : Fin (n + 2) → JetLeg) :
      Summable (Function.uncurry (F a)) :=
    (joint_lowForm_sector_summable K hκ hρ hs hK n φ hφ a).of_norm
  simp only [JetKernel.lowForm, JetKernel.tsum, ← tsum_mul_right, tsum_mul_left]
  congr 1
  change (∑ a, ∑' x, ∑' i, F a i x) = ∑' i, ∑ a, ∑' x, F a i x
  have hprod (a : Fin (n + 2) → JetLeg) :
      Summable (fun i : I => ∑' x : Fin (n + 2) → ℤ × ℤ, F a i x) := (h a).prod
  rw [Summable.tsum_finsetSum (fun a _ => hprod a)]
  exact Finset.sum_congr rfl (fun a _ => (h a).tsum_comm)

/-- Once individual contractions descend, a normal canonical series
descends to the same low-form classes term by term. -/
theorem JetKernel.LowEquivalent.tsum_of_norms
    {I : Type*} {p : Fin 2 → ℝ × ℝ} {K L : I → JetKernel p} {κ ρ s R : ℝ}
    (hκ : 0 ≤ κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤) (hL : (∑' i, (L i).normAt κ ρ s) < ⊤)
    (h : ∀ i, (K i).LowEquivalent R (L i)) :
    (JetKernel.tsum K).LowEquivalent R (JetKernel.tsum L) := by
  intro n φ hφ
  rw [JetKernel.lowForm_tsum_of_norms K hκ hρ hs hK n φ hφ,
    JetKernel.lowForm_tsum_of_norms L hκ hρ hs hL n φ hφ]
  exact tsum_congr (fun i => h i n φ hφ)

end TiltedIsing.Impl.RG
