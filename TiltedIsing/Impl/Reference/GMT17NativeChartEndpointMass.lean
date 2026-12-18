-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativeChartEndpoint
public import TiltedIsing.Impl.RG.JetKernelNorm
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMoment
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopBareMass
import Mathlib.Tactic

/-! # Weighted mass of the native bare endpoint

The checkerboard map identifies each anchored, undifferentiated cell
word with a physical word pinned at one of the two cell sites.
The pinned contour estimate pays the ordered exterior factorial before
summing the degrees.
-/

public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open TiltedIsing.Impl.RG Classical
open scoped ENNReal

private def chartPinnedPlaneWord {n : ℕ} (γ : Fin n → Fin 4) (x : Fin n → Position) :
    Fin n → Leg := fun i => (chartCellSite (γ i) (x i), (infraredLabelFlavor (γ i)).castLE (by decide))

private theorem chartCellBare_value_norm (a : ℝ) (k : ℕ)
    (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position) :
    ‖(chartCellBare a).value _ (fun i => (γ i, JetMultiIndex.zero)) x‖ =
      ((2 * (k + 1)).factorial : ℝ) * ‖planeBare a k (chartPinnedPlaneWord γ x)‖ := by
  rw [chartCellBare_value, planeBare_eq_chartBareGeometry]
  have hf (j : Fin 4) : ‖fermiPrefactor j‖ = 1 := by
    fin_cases j <;> simp [fermiPrefactor]
  simp [chartPinnedPlaneWord, chartCellWeight, norm_mul, norm_prod, hf,
    norm_constantSiteVector_eq_one]

private theorem chartPinnedPlaneWord_injective {n : ℕ} :
    Function.Injective (fun a : (Fin n → Fin 4) × (Fin n → Position) =>
      chartPinnedPlaneWord a.1 a.2) := by
  rintro ⟨γ, x⟩ ⟨δ, y⟩ h
  refine Prod.ext ?_ ?_
  · funext i
    have hi := congrFun h i
    have hx : chartCellSite (γ i) (x i) = chartCellSite (δ i) (y i) := congrArg Prod.fst hi
    have hβ := congrArg chartSiteParity hx
    simp only [chartCellSite_parity, Int.natCast_inj] at hβ
    have hf := congrArg (fun w : Leg => w.2.val) hi
    change (infraredLabelFlavor (γ i)).val = (infraredLabelFlavor (δ i)).val at hf
    change γ i = δ i
    apply Fin.ext
    simp only [infraredLabelFlavor, Fin.val_mk] at hf
    omega
  · funext i
    simpa only [chartPinnedPlaneWord, chartSiteCell_cellSite] using
      congrArg (fun w : Leg => chartSiteCell w.1) (congrFun h i)

private theorem chartCellDistance_le (γ δ : Fin 4) (x y : Position) :
    ‖rgIntegerDisplacement (x - y)‖ ≤
      ‖realPosition (chartCellSite γ x - chartCellSite δ y)‖ + 1 := by
  let β : ℝ := ((γ.val % 2 : ℕ) : ℝ)
  let α : ℝ := ((δ.val % 2 : ℕ) : ℝ)
  let X : ℝ := (x.1 : ℝ) - (y.1 : ℝ)
  let Y : ℝ := (x.2 : ℝ) - (y.2 : ℝ)
  have hβ : 0 ≤ β ∧ β ≤ 1 := ⟨by dsimp [β]; positivity, by dsimp [β]; exact_mod_cast (show γ.val % 2 ≤ 1 by omega)⟩
  have hα : 0 ≤ α ∧ α ≤ 1 := ⟨by dsimp [α]; positivity, by dsimp [α]; exact_mod_cast (show δ.val % 2 ≤ 1 by omega)⟩
  have he : ‖realPosition (chartCellSite γ x - chartCellSite δ y)‖ =
      max |X + Y + β - α| |X - Y| := by
    simp only [chartCellSite, chartCellDisplacement, realPosition, Prod.mk_add_mk,
      Prod.mk_sub_mk, Prod.norm_def, Prod.fst, Prod.snd, Int.cast_sub, Int.cast_add, Int.cast_zero,
      Real.norm_eq_abs, β, α, X, Y, Int.cast_natCast]
    congr 2 <;> ring
  rw [he]
  simp only [rgIntegerDisplacement, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Int.cast_sub,
    Real.norm_eq_abs]
  change max |X| |Y| ≤ _
  let M := max |X + Y + β - α| |X - Y|
  have h₁ : |X + Y + β - α| ≤ M := le_max_left _ _
  have h₂ : |X - Y| ≤ M := le_max_right _ _
  rw [max_le_iff, abs_le, abs_le]
  obtain ⟨h₁l, h₁u⟩ := abs_le.mp h₁
  obtain ⟨h₂l, h₂u⟩ := abs_le.mp h₂
  exact ⟨⟨by linarith [hβ.2, hα.1], by linarith [hβ.1, hα.2]⟩,
    ⟨by linarith [hβ.2, hα.1], by linarith [hβ.1, hα.2]⟩⟩

private theorem chartPositionDiameter_le (a : ℝ) (k : ℕ)
    (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position)
    (h : planeBare a k (chartPinnedPlaneWord γ x) ≠ 0) :
    (jetPositionDiameter x : ℝ) ≤ (k : ℝ) + 2 := by
  have hU := right_ne_zero_of_mul
    (planeBare_eq_coordinate_pow_mul a k (chartPinnedPlaneWord γ x) ▸ h)
  have hle : ∀ i j, ‖rgIntegerDisplacement (x i - x j)‖ ≤ (k : ℝ) + 2 := by
    intro i j
    have hd := planeBareDisplacements_norm_le (planeBareUnit_sub_mem_displacements hU i j)
    have hcell := chartCellDistance_le (γ i) (γ j) (x i) (x j)
    change ‖realPosition (chartCellSite (γ i) (x i) - chartCellSite (γ j) (x j))‖ ≤ _ at hd
    linarith
  have hK : 0 ≤ (k : ℝ) + 2 := by positivity
  unfold jetPositionDiameter
  rw [← Real.coe_toNNReal _ hK, NNReal.coe_le_coe]
  apply Finset.sup_le
  rintro ⟨i, j⟩ _
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK]
  exact hle i j

private theorem chartPositionWeight_le (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (a : ℝ) (k : ℕ) (γ : Fin (2 * (k + 1)) → Fin 4) (x : Fin (2 * (k + 1)) → Position)
    (h : planeBare a k (chartPinnedPlaneWord γ x) ≠ 0) :
    jetPositionWeight κ s x ≤ Real.exp (κ * (s + 1)) ^ (2 * (k + 1)) := by
  rw [jetPositionWeight, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hd := chartPositionDiameter_le a k γ x h
  have hsd := mul_le_mul_of_nonneg_left hd hs
  have hsq : Real.sqrt (s * jetPositionDiameter x) ≤ (s + 1) * ((k : ℝ) + 2) := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hsk : 0 ≤ s * ((k : ℝ) + 2) := by positivity
      have h₁ : s * ((k : ℝ) + 2) ≤ (s + 1) * ((k : ℝ) + 2) := by nlinarith
      have h₂ : 1 ≤ (s + 1) * ((k : ℝ) + 2) := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr h₂)
        (show 0 ≤ (s + 1) * ((k : ℝ) + 2) by positivity)]
  have hn : (k : ℝ) + 2 ≤ (2 * (k + 1) : ℕ) := by push_cast; linarith
  calc
    _ ≤ κ * ((s + 1) * ((k : ℝ) + 2)) := mul_le_mul_of_nonneg_left hsq hκ
    _ ≤ ((2 * (k + 1) : ℕ) : ℝ) * (κ * (s + 1)) := by
      calc
        _ = ((k : ℝ) + 2) * (κ * (s + 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (by positivity)

/-- Finite ordered-word mass at a fixed degree, with a fixed charge
at the cell anchor. The physical pinned mass bounds the restricted sum. -/
theorem chartCellBare_pinned_weighted_sum_le (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s)
    (a : ℝ) (k : ℕ) (β : Fin 4)
    (P : Finset ({γ : Fin (2 * (k + 1)) → Fin 4 // γ 0 = β} ×
      RGAnchoredPositionTuple (2 * (k + 1) - 1))) :
    let n := 2 * (k + 1)
    let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by omega)
    (∑ v ∈ P, ‖(chartCellBare a).value n (fun i => (v.1.val i, JetMultiIndex.zero))
      (v.2.val ∘ e)‖ * jetPositionWeight κ s (v.2.val ∘ e)) ≤
      (n.factorial : ℝ) * Real.exp (κ * (s + 1)) ^ n *
        (2 * (|bareCoordinate a| / 32) ^ k * (4 : ℝ) ^ n) := by
  classical
  let n := 2 * (k + 1)
  let e : Fin n ≃ Fin (n - 1 + 1) := finCongr (by dsimp [n]; omega)
  let g : Leg := (chartCellSite β 0, (infraredLabelFlavor β).castLE (by decide))
  let f (v : {γ : Fin n → Fin 4 // γ 0 = β} × RGAnchoredPositionTuple (n - 1)) :
      PlanePinnedWord n 0 g :=
    ⟨chartPinnedPlaneWord v.1.val (v.2.val ∘ e), by
      have h₀ : e 0 = 0 := by ext; rfl
      have hv : v.2.val 0 = (0 : Position) := v.2.property
      simp [chartPinnedPlaneWord, h₀, v.1.property, hv, g]⟩
  have hf : Function.Injective f := by
    intro v w h
    have hval : chartPinnedPlaneWord v.1.val (v.2.val ∘ e) =
        chartPinnedPlaneWord w.1.val (w.2.val ∘ e) := congrArg Subtype.val h
    have hinj := @chartPinnedPlaneWord_injective n
    have he := @hinj (v.1.val, v.2.val ∘ e) (w.1.val, w.2.val ∘ e) hval
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst he)
    · apply Subtype.ext
      funext i
      have hpos := congrArg (fun z => z.2 (e.symm i)) he
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hpos
  change (∑ v ∈ P, ‖(chartCellBare a).value n (fun i => (v.1.val i, JetMultiIndex.zero))
      (v.2.val ∘ e)‖ * jetPositionWeight κ s (v.2.val ∘ e)) ≤ _
  calc
    _ ≤ ∑ v ∈ P, ((n.factorial : ℝ) * Real.exp (κ * (s + 1)) ^ n) *
        ‖planeBare a k (f v).val‖ := by
      apply Finset.sum_le_sum
      intro v _
      rw [chartCellBare_value_norm]
      by_cases hv : planeBare a k (f v).val = 0
      · simp [f] at hv
        simp [hv, f]
      · have hw := chartPositionWeight_le κ s hκ hs a k v.1.val (v.2.val ∘ e) hv
        change _ ≤ ((n.factorial : ℝ) * Real.exp (κ * (s + 1)) ^ n) *
          ‖planeBare a k (chartPinnedPlaneWord v.1.val (v.2.val ∘ e))‖
        calc
          _ = ((n.factorial : ℝ) * ‖planeBare a k (f v).val‖) *
              jetPositionWeight κ s (v.2.val ∘ e) := rfl
          _ ≤ ((n.factorial : ℝ) * ‖planeBare a k (f v).val‖) *
              Real.exp (κ * (s + 1)) ^ n :=
            mul_le_mul_of_nonneg_left hw (by positivity)
          _ = _ := by ring
    _ = ((n.factorial : ℝ) * Real.exp (κ * (s + 1)) ^ n) *
        ∑ v ∈ P.image f, ‖planeBare a k v.val‖ := by
      rw [Finset.mul_sum, Finset.sum_image hf.injOn]
    _ ≤ _ := mul_le_mul_of_nonneg_left (planeBare_pinned_sum_norm_le a 0 g (P.image f)) (by positivity)

end TiltedIsing.Impl.Reference.GMT17Native
