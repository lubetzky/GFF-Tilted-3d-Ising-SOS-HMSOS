-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpointTree
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointMass
import all TiltedIsing.Impl.Reference.GMT17NativeChartEndpointTree
import Mathlib.Tactic

/-! # Source endpoint norm of the native checkerboard interaction

The exact endpoint norm uses the minimum spanning-tree exponential and
the squared diameter. The ordered coefficient is controlled by four
pinned plane sums, one for each root label.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG
open scoped ENNReal

private theorem chartPhysicalBare_kernel_norm (a : ℝ) (k : ℕ)
    (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position) :
    ‖(chartPhysicalBare a).kernel _ γ x‖ =
      ((2 * (k + 1)).factorial : ℝ) * ‖planeBare a k (chartPinnedPlaneWord γ x)‖ := by
  rw [← RenormalizedQuasiparticleInteraction.toJetKernel_zeroJets _ _ (by omega),
    chartPhysicalBare_toJetKernel, chartCellBare_value_norm]

private theorem chartPhysicalBare_diameter_le (a : ℝ) (k : ℕ)
    (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position)
    (h : (chartPhysicalBare a).kernel _ γ x ≠ 0) :
    conditionalRGTupleDiameter x ≤ 2 * ((k : ℝ) + 2) := by
  have hval := norm_ne_zero_iff.mpr h
  rw [chartPhysicalBare_kernel_norm] at hval
  have hplane := norm_ne_zero_iff.mp (right_ne_zero_of_mul hval)
  have hdiam := chartPositionDiameter_le a k γ x hplane
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨i, j⟩, rfl⟩
  have he : ‖rgIntegerDisplacement (x i - x j)‖ ≤ (jetPositionDiameter x : ℝ) := by
    unfold jetPositionDiameter
    exact_mod_cast (Finset.le_sup (f := fun ij : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) =>
      ‖rgIntegerDisplacement (x ij.1 - x ij.2)‖₊) (Finset.mem_univ (i, j)))
  have hb := chartPositionNorm_le (x i - x j) ((k : ℝ) + 2) (by positivity) (he.trans hdiam)
  simpa only [Prod.fst_sub, Prod.snd_sub, Int.cast_sub] using hb

private theorem chartPlaneBare_pinned_tsum_le (a : ℝ) (k : ℕ) (g : Leg) :
    (∑' v : PlanePinnedWord (2 * (k + 1)) 0 g, ENNReal.ofReal ‖planeBare a k v.val‖) ≤
      ENNReal.ofReal (2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ (2 * (k + 1))) := by
  have hn (v : PlanePinnedWord (2 * (k + 1)) 0 g) : 0 ≤ ‖planeBare a k v.val‖ := norm_nonneg _
  have hP := planeBare_pinned_sum_norm_le a (k := k) 0 g
  have h := summable_of_sum_le hn hP
  rw [← ENNReal.ofReal_tsum_of_nonneg hn h]
  exact ENNReal.ofReal_le_ofReal (h.tsum_le_of_sum_le hP)

private theorem chartPhysicalBare_weighted_le (a : ℝ) (k : ℕ) (s κ : ℝ)
    (hs : 0 ≤ s) (hκ : 0 ≤ κ) (γ : Fin (2 * (k + 1)) → Fin 4)
    (x : Fin (2 * (k + 1)) → Position) :
    ‖(chartPhysicalBare a).kernel _ γ x‖ * (1 + s * conditionalRGTupleDiameter x) ^ 2 *
        Real.exp (2 * κ * conditionalRGPositionTreeLength s x) ≤
      (((2 * (k + 1)).factorial : ℝ) * (1 + 2 * s) ^ 2 * ((k : ℝ) + 2) ^ 2 *
        Real.exp (2 * κ * Real.sqrt (4 * s)) ^ (2 * (k + 1))) *
          ‖planeBare a k (chartPinnedPlaneWord γ x)‖ := by
  by_cases h : (chartPhysicalBare a).kernel _ γ x = 0
  · rw [h, norm_zero, zero_mul, zero_mul]
    positivity
  have hd := chartPhysicalBare_diameter_le a k γ x h
  have ht := chartPhysicalBare_treeLength_le a k s hs γ x h
  have hnonneg : 0 ≤ conditionalRGTupleDiameter x := by
    have hb : BddAbove (Set.range (fun ij : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) =>
      momentumNorm ((x ij.1).1 - (x ij.2).1, (x ij.1).2 - (x ij.2).2))) :=
      (Set.finite_range _).bddAbove
    exact (momentumNorm_nonneg _).trans (le_csSup hb ⟨(0, 0), rfl⟩)
  have hd' : (1 + s * conditionalRGTupleDiameter x) ^ 2 ≤
      (1 + 2 * s) ^ 2 * ((k : ℝ) + 2) ^ 2 := by
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by positivity) _ _
    have he := mul_le_mul_of_nonneg_left hd hs
    nlinarith
  have ht' : Real.exp (2 * κ * conditionalRGPositionTreeLength s x) ≤
      Real.exp (2 * κ * Real.sqrt (4 * s)) ^ (2 * (k + 1)) := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ (2 * κ) * (((2 * (k + 1) : ℕ) : ℝ) * Real.sqrt (4 * s)) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  rw [chartPhysicalBare_kernel_norm]
  calc
    _ ≤ (((2 * (k + 1)).factorial : ℝ) * ‖planeBare a k (chartPinnedPlaneWord γ x)‖) *
        ((1 + 2 * s) ^ 2 * ((k : ℝ) + 2) ^ 2) *
          Real.exp (2 * κ * Real.sqrt (4 * s)) ^ (2 * (k + 1)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd' (by positivity)) ht' (by positivity) (by positivity)
    _ = _ := by ring

private theorem chartPhysicalBare_rooted_sum_le (a : ℝ) (k : ℕ) (s κ : ℝ)
    (hs : 0 ≤ s) (hκ : 0 ≤ κ) (root : Position) :
    let n := 2 * (k + 1)
    let W := chartPhysicalBare a
    (∑' γ : Fin n → Fin 4, ∑' x : Fin n → Position, if x 0 = root then
      ENNReal.ofReal (‖W.kernel n γ x‖ * (1 + s * conditionalRGTupleDiameter x) ^ 2 *
        Real.exp (2 * κ * conditionalRGPositionTreeLength s x)) else 0) ≤
      ENNReal.ofReal (4 * ((n.factorial : ℝ) * (1 + 2 * s) ^ 2 * ((k : ℝ) + 2) ^ 2 *
        Real.exp (2 * κ * Real.sqrt (4 * s)) ^ n) *
        (2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ n)) := by
  classical
  let n := 2 * (k + 1)
  let W := chartPhysicalBare a
  let M := (n.factorial : ℝ) * (1 + 2 * s) ^ 2 * ((k : ℝ) + 2) ^ 2 *
        Real.exp (2 * κ * Real.sqrt (4 * s)) ^ n
  let L := 2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ n
  let X : Set (Fin n → Position) := {x | x 0 = root}
  let F (γ : Fin n → Fin 4) (x : Fin n → Position) :=
    ENNReal.ofReal (‖W.kernel n γ x‖ * (1 + s * conditionalRGTupleDiameter x) ^ 2 *
      Real.exp (2 * κ * conditionalRGPositionTreeLength s x))
  change (∑' γ : Fin n → Fin 4, ∑' x : Fin n → Position,
    if x 0 = root then F γ x else 0) ≤ ENNReal.ofReal (4 * M * L)
  have hroot (γ : Fin n → Fin 4) :
      (∑' x : Fin n → Position, if x 0 = root then F γ x else 0) =
      ∑' x : X, F γ x.val := by
    rw [tsum_subtype]
    apply tsum_congr
    intro x
    by_cases hx : x 0 = root
    · have hx' : x ∈ X := hx
      rw [ite_eq_left hx, Set.indicator_of_mem hx']
    · have hx' : x ∉ X := hx
      rw [ite_eq_right hx, Set.indicator_of_notMem hx']
  simp_rw [hroot]
  rw [← (Equiv.sigmaFiberEquiv (fun γ : Fin n → Fin 4 => γ 0)).tsum_eq,
    ENNReal.tsum_sigma']
  have hfiber (β : Fin 4) :
      (∑' γ : {γ : Fin n → Fin 4 // γ 0 = β}, ∑' x : X, F γ.val x.val) ≤
        ENNReal.ofReal (M * L) := by
    rw [← ENNReal.tsum_prod]
    let g : Leg := (chartCellSite β root, (infraredLabelFlavor β).castLE (by decide))
    let f (v : {γ : Fin n → Fin 4 // γ 0 = β} × ↑X) : PlanePinnedWord n 0 g :=
      ⟨chartPinnedPlaneWord v.1.val v.2.val, by
        have hv : v.2.val 0 = root := v.2.property
        simp [chartPinnedPlaneWord, v.1.property, hv, g]⟩
    have hi : Function.Injective f := by
      intro v w h
      have hv : chartPinnedPlaneWord v.1.val v.2.val =
          chartPinnedPlaneWord w.1.val w.2.val := congrArg Subtype.val h
      have hinj := @chartPinnedPlaneWord_injective n
      have he := @hinj (v.1.val, v.2.val) (w.1.val, w.2.val) hv
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
    calc
      _ ≤ ∑' v, ENNReal.ofReal M * ENNReal.ofReal ‖planeBare a k (f v).val‖ := by
        apply ENNReal.tsum_le_tsum
        intro v
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
        exact ENNReal.ofReal_le_ofReal
          (chartPhysicalBare_weighted_le a k s κ hs hκ v.1.val v.2.val)
      _ ≤ ∑' v : PlanePinnedWord n 0 g,
          ENNReal.ofReal M * ENNReal.ofReal ‖planeBare a k v.val‖ :=
        ENNReal.tsum_comp_le_tsum_of_injective hi
          (fun v : PlanePinnedWord n 0 g => ENNReal.ofReal M * ENNReal.ofReal ‖planeBare a k v.val‖)
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (by positivity : 0 ≤ M)]
        exact mul_le_mul le_rfl (chartPlaneBare_pinned_tsum_le a k g) bot_le bot_le
  simp only [Equiv.sigmaFiberEquiv, Equiv.coe_fn_mk, tsum_fintype (β := Fin 4)]
  calc
    _ ≤ ∑ _ : Fin 4, ENNReal.ofReal (M * L) :=
      Finset.sum_le_sum fun β _ => hfiber β
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast]
      change ENNReal.ofReal (4 : ℝ) * ENNReal.ofReal (M * L) = _
      rw [← ENNReal.ofReal_mul (show 0 ≤ (4 : ℝ) by norm_num)]
      exact congrArg ENNReal.ofReal (mul_assoc (4 : ℝ) M L).symm

end TiltedIsing.Impl.Reference.GMT17Native
