-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCanonicalSummation
public import TiltedIsing.Impl.RG.BulkFirstStepRates
import Mathlib.Tactic

/-! # A quantitative common majorant for moving first-step trees

Lemma 5.27 [`lem:moving-first-integration`]; the proof of Lemma 5.27 [`lem:moving-first-integration`]. A uniform finite row norm is fixed
before temperature. The stretched-exponential smallness of the
labelled input activities survives the connected tree summation.
-/

public section
open Classical Filter
open scoped ENNReal Topology
namespace TiltedIsing.Impl.RG
open Lozenge Dimers

/-- The quantitative bound on the common rooted pattern series after
summing all tree orders, with its original stretched-exponential rate. -/
theorem firstTreeAdmissiblePatternSeries_rate_of_row
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 < G)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ x : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure) k x ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2/5))) := by
  obtain ⟨C,c,hC,hc,hinput⟩ := firstTreeInputSupportActivity_rate F K pressure hP
  let u := pressure/16
  let δ (β : ℝ) := C * Real.exp (-c * Real.rpow β (2/5))
  have hu : 0 < u := by dsimp [u]; positivity
  let k' := fun x y => k (firstTreePatchVertexEquiv x) (firstTreePatchVertexEquiv y)
  have hrow' (x : HexVertex) : (∑' y, k' x y) ≤ ENNReal.ofReal G := by
    exact (firstTreePatchVertexEquiv.tsum_eq (fun y => k (firstTreePatchVertexEquiv x) y)).le.trans
      (hrow (firstTreePatchVertexEquiv x))
  have hsmall : ∀ᶠ β : ℝ in atTop, δ β < u/(8*(G+1)) :=
    (firstBulkRate_tendsto_zero C c hc).eventually
      (gt_mem_nhds (show 0 < u/(8*(G+1)) by positivity))
  refine ⟨2*C,c,by positivity,hc,?_⟩
  filter_upwards [hinput,hsmall] with β hb hβsmall
  intro hβ ξ hξ x
  rw [firstTreePatternSeries_image, firstTreePatternSeries_eq_supportSeries,
    firstTreeInputPatternActivity_pushforward]
  have hd : 0 ≤ δ β := by dsimp [δ]; positivity
  have hδ : 4*(G*δ β/u) ≤ 1/2 := by
    have hprod := (lt_div_iff₀ (show 0 < 8*(G+1) by positivity)).mp hβsmall
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hu).mpr
    nlinarith
  have hq : 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u) ≤ (2 : ℝ≥0∞)⁻¹ := by
    have he := ENNReal.ofReal_le_ofReal hδ
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_div_of_pos hu,
      ENNReal.ofReal_mul hG.le, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)] at he
    norm_num at he ⊢
    exact he
  unfold firstTreeLabelledSupportSeries
  calc
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*
        (4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))^r :=
      ENNReal.tsum_le_tsum (fun r => firstTreeLabelledSupportOrder_bound r _ _ u hu _ _
        hrow' (hb hβ ξ hξ) (firstTreePatchVertexEquiv.symm x))
    _ ≤ ∑' r : ℕ, ENNReal.ofReal (δ β)*((2 : ℝ≥0∞)⁻¹)^r :=
      ENNReal.tsum_le_tsum (fun r => mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (a := 4*(ENNReal.ofReal G*ENNReal.ofReal (δ β)/ENNReal.ofReal u))
        (b := (2 : ℝ≥0∞)⁻¹) (by positivity) hq r) bot_le)
    _ = 2 * ENNReal.ofReal (δ β) := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, mul_comm]
    _ = _ := by
      rw [← show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      dsimp [δ]
      rw [mul_assoc]

end TiltedIsing.Impl.RG

/-!
## Helper statements

### `firstTreeAdmissiblePatternSeries_rate_of_row`

```lean
theorem firstTreeAdmissiblePatternSeries_rate_of_row
    {Ξ : Type} [TopologicalSpace Ξ] (F : RGAdmissible Ξ)
    (K pressure : ℝ) (hP : 0 < pressure)
    (k : HexVertex → HexVertex → ℝ≥0∞) (G : ℝ) (hG : 0 < G)
    (hrow : ∀ x, (∑' y, k x y) ≤ ENNReal.ofReal G) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ᶠ β : ℝ in atTop,
      ∀ hβ : β ∈ F.betaRange, ∀ ξ : Ξ, ξ ∈ F.parameterRange → ∀ x : HexVertex,
        firstTreePatternSeries
          (fun P => (rgPlanarPatternSupportFinset P).image firstTreePatchVertexEquiv)
          (firstTreeInputPatternActivity F β K ξ pressure) k x ≤
          ENNReal.ofReal (C * Real.exp (-c * Real.rpow β (2/5)))
```

The family edge majorant is `k` with fixed row constant `G`. The result preserves the exponent 2/5 after all tree orders are summed, with the temperature threshold preceding the admissible input and spatial root.
-/
