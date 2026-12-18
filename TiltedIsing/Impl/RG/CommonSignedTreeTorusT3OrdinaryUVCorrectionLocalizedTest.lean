-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3OrdinaryUVCorrectionModeWave
import TiltedIsing.Impl.RG.CoefficientRgCanonicalSmoothImages
import TiltedIsing.Impl.RG.TorusFirstStepImageMarkedWeights
import Mathlib.Tactic

/-! # One weighted ℓ¹ receiving test and three weighted supremum tests -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Transfer

/-- First receiving leg in jet-weighted ℓ¹, and all other legs bounded
in the corresponding jet-weighted supremum norm. All sites use the
original counting measure. -/
@[expose] def PhysicalT3LocalizedCorrectionTest (s : ℝ)
    (test : Fin 4 → JetLeg × Pt → ℂ) : Prop :=
  Summable (fun x : Pt => ∑ j : JetLeg, ‖test 0 (j, x)‖ / s^j.2.order) ∧
    ∃ B : Fin 4 → ℝ, (∀ l, 0 ≤ B l) ∧
      ∀ l, l ≠ 0 → ∀ x, ‖test l x‖ ≤ B l * s^x.1.2.order

private theorem correctionLineWeight_add {κ s : ℝ} (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (x y : Pt) :
    jetKernelOneStepLineWeight κ s (x + y) ≤
      jetKernelOneStepLineWeight κ s x * jetKernelOneStepLineWeight κ s y := by
  have h : rgIntegerDisplacement (x + y) = rgIntegerDisplacement x + rgIntegerDisplacement y := by
    ext <;> simp [rgIntegerDisplacement]
  rw [jetKernelOneStepLineWeight, jetKernelOneStepLineWeight, jetKernelOneStepLineWeight,
    ← Real.exp_add, Real.exp_le_exp, ← mul_add, h]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (real_sqrt_add_le_add_sqrt
    (mul_nonneg hs (norm_nonneg _)) (mul_nonneg hs (norm_nonneg _)))) hκ
  rw [← mul_add]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (norm_add_le _ _) hs)

private theorem correctionLineWeight_inv_summable {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) :
    Summable (fun x : Pt => (jetKernelOneStepLineWeight κ s x)⁻¹) := by
  obtain ⟨_, _, h⟩ := coefficientRgSmoothImageEnvelope_tsum_le hκ hs
  let e := finTwoArrowEquiv ℤ
  let f (v : Fin 2 → ℤ) := (jetKernelOneStepLineWeight κ s (e v))⁻¹
  have hf : Summable (fun v : {v : Fin 2 → ℤ // v ≠ 0} => f v.val) := by
    simpa only [f, e, finTwoArrowEquiv, piFinTwoEquiv, Equiv.coe_fn_mk, jetKernelOneStepLineWeight,
      rgIntegerDisplacement, Prod.norm_def, Real.norm_eq_abs, ← Real.exp_neg,
      neg_mul] using (h s le_rfl).1
  have hc : Summable (fun v : {v : Fin 2 → ℤ // v ∈ ({0} : Set (Fin 2 → ℤ))ᶜ} => f v.val) := by
    change Summable (fun v : {v : Fin 2 → ℤ // v ≠ 0} => f v.val)
    exact hf
  exact e.summable_iff.mp ((Set.finite_singleton (0 : Fin 2 → ℤ)).summable_compl_iff.mp hc)

/-- Convolution with the inverse line weight produces a summable positive
majorant. It can be moved through a link using that link's spatial
weight, and the contribution at zero displacement has coefficient one. -/
private theorem correction_profile_of_summable {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (f : Pt → ℝ) (hf₀ : ∀ x, 0 ≤ f x) (hf : Summable f) :
    ∃ g : Pt → ℝ, Summable g ∧ (∀ x, 0 ≤ g x) ∧ (∀ x, f x ≤ g x) ∧
      ∀ x y, g y ≤ g x * jetKernelOneStepLineWeight κ s (x - y) := by
  let W := jetKernelOneStepLineWeight κ s
  let d (x : Pt) := (W x)⁻¹
  let g (x : Pt) := ∑' y, f y * d (x - y)
  have hW (x : Pt) : 0 < W x := Real.exp_pos _
  have hd (x : Pt) : 0 ≤ d x := inv_nonneg.mpr (hW x).le
  have hd₁ (x : Pt) : d x ≤ 1 := by
    change (W x)⁻¹ ≤ 1
    rw [inv_le_one₀ (hW x)]
    exact Real.one_le_exp (mul_nonneg hκ.le (Real.sqrt_nonneg _))
  have hd₀ : d 0 = 1 := by simp [d, W, jetKernelOneStepLineWeight, rgIntegerDisplacement]
  have hds := correctionLineWeight_inv_summable hκ hs
  have hs₁ (x : Pt) : Summable (fun y => f y * d (x-y)) :=
    hf.of_nonneg_of_le (fun _ => mul_nonneg (hf₀ _) (hd _))
      (fun y => mul_le_of_le_one_right (hf₀ y) (hd₁ _))
  have hs₂ (y : Pt) : Summable (fun x => f y * d (x-y)) :=
    (((Equiv.addRight (-y)).summable_iff).mpr hds).mul_left (f y)
  have ht (y : Pt) : (∑' x, f y * d (x-y)) = f y * ∑' x, d x := by
    rw [tsum_mul_left]
    exact congrArg (f y * ·) ((Equiv.addRight (-y)).tsum_eq d)
  have hp : Summable (fun p : Pt × Pt => f p.1 * d (p.2 - p.1)) := by
    apply (summable_prod_of_nonneg (fun _ => mul_nonneg (hf₀ _) (hd _))).mpr
    exact ⟨hs₂, (hf.mul_right _).congr (fun y => (ht y).symm)⟩
  have hp' : Summable (fun p : Pt × Pt => f p.2 * d (p.1 - p.2)) :=
    (Equiv.prodComm Pt Pt).summable_iff.mpr hp
  refine ⟨g, ((summable_prod_of_nonneg (fun _ => mul_nonneg (hf₀ _) (hd _))).mp hp').2,
    fun _ => tsum_nonneg (fun _ => mul_nonneg (hf₀ _) (hd _)), ?_, ?_⟩
  · intro x
    simpa only [g, sub_self, hd₀, mul_one] using
      (hs₁ x).le_tsum x (fun y _ => mul_nonneg (hf₀ y) (hd _))
  · intro x y
    dsimp only [g]
    rw [← tsum_mul_right]
    apply (hs₁ y).tsum_le_tsum _ ((hs₁ x).mul_right _)
    intro a
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hf₀ a)
    change (W (y-a))⁻¹ ≤ (W (x-a))⁻¹ * W (x-y)
    rw [inv_mul_eq_div, ← one_div, div_le_div_iff₀ (hW _) (hW _), one_mul,
      show x-a = (x-y)+(y-a) by abel]
    exact correctionLineWeight_add hκ.le hs.le _ _

/-- A test in the weighted ℓ¹/sup class admits four chain weights, with
one summable spatial envelope on the first leg. -/
theorem physicalT3_localizedCorrectionTest_profile {κ s : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) {test : Fin 4 → JetLeg × Pt → ℂ}
    (htest : PhysicalT3LocalizedCorrectionTest s test) :
    ∃ (g : Pt → ℝ) (B : Fin 4 → ℝ), Summable g ∧ (∀ x, 0 ≤ g x) ∧
      (∀ x y, g y ≤ g x * jetKernelOneStepLineWeight κ s (x-y)) ∧
      (∀ l, 0 ≤ B l) ∧
      (∀ l x, ‖test l x‖ ≤ B l * (s^x.1.2.order * if l = 0 then g x.2 else 1)) := by
  obtain ⟨hf, B, hB, hb⟩ := htest
  obtain ⟨g, hg, hg₀, hfg, hshift⟩ := correction_profile_of_summable hκ hs _
    (fun _ => Finset.sum_nonneg (fun _ _ => by positivity)) hf
  refine ⟨g, fun l => if l = 0 then 1 else B l, hg, hg₀, hshift, ?_, ?_⟩
  · intro l
    change 0 ≤ if l = 0 then (1 : ℝ) else B l
    by_cases hl : l = 0 <;> simp [hl, hB]
  · intro l x
    by_cases hl : l = 0
    · subst l
      simp only [ite_true, one_mul]
      rw [mul_comm, ← div_le_iff₀ (pow_pos hs _)]
      exact (Finset.single_le_sum
        (f := fun j : JetLeg => ‖test 0 (j,x.2)‖ / s^j.2.order)
        (fun _ _ => by positivity) (Finset.mem_univ x.1)).trans (hfg x.2)
    · simpa only [hl, ite_false, mul_one] using hb l hl x

/-- The class permits full spatial support on all four legs. This test
also preserves every nonzero bare row when used as a multiplier. -/
theorem physicalT3_localizedCorrectionTest_exists_nonzero {κ s : ℝ}
    (hκ : 0 < κ) (hs : 0 < s) :
    ∃ test : Fin 4 → JetLeg × Pt → ℂ,
      PhysicalT3LocalizedCorrectionTest s test ∧ ∀ l x, test l x ≠ 0 := by
  let d (x : Pt) := (jetKernelOneStepLineWeight κ s x)⁻¹
  have hd (x : Pt) : 0 < d x := inv_pos.mpr (Real.exp_pos _)
  let test (l : Fin 4) (x : JetLeg × Pt) : ℂ :=
    ((s^x.1.2.order * if l = 0 then d x.2 else 1 : ℝ) : ℂ)
  refine ⟨test, ⟨?_, fun _ => 1, fun _ => zero_le_one, ?_⟩, ?_⟩
  · have hf : ∀ x : Pt,
        (∑ j : JetLeg, ‖test 0 (j, x)‖ / s^j.2.order) = (Fintype.card JetLeg : ℝ) * d x := by
      intro x
      have ht (j : JetLeg) : ‖test 0 (j,x)‖ / s^j.2.order = d x := by
        simp only [test, ite_true, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (pow_nonneg hs.le j.2.order) (hd x).le)]
        exact mul_div_cancel_left₀ _ (pow_ne_zero _ hs.ne')
      simp only [ht, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact ((correctionLineWeight_inv_summable hκ hs).mul_left _).congr (fun x => (hf x).symm)
  · intro l hl x
    simp [test, hl, abs_of_pos hs]
  · intro l x
    apply Complex.ofReal_ne_zero.mpr
    apply mul_ne_zero (pow_ne_zero _ hs.ne')
    split_ifs
    · exact (hd x.2).ne'
    · exact one_ne_zero

end TiltedIsing.Impl.RG.Packet3
