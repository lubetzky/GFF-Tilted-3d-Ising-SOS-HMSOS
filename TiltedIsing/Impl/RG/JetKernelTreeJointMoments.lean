-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelSeries
public import TiltedIsing.Impl.RG.JetKernelTrimLinearity
import Mathlib.Tactic

/-!
# Joint Taylor summability over a normal kernel family
 Summability of each individual kernel
does not by itself justify commuting its Taylor sum with a tree sum.
The estimates below retain both indices and use the summed kernel norm.
-/

public section
open Classical
open scoped BigOperators ENNReal
namespace TiltedIsing.Impl.RG

/-- A finite total norm bounds the summed norm in every fixed sector. -/
theorem jetKernelTree_sum_sectorNorm_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    (∑' i, (K i).sectorNorm κ s (n + 1) a) < ⊤ := by
  let c := ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2))
  have hc : c ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr
    (mul_pos (pow_pos hρ _) (Real.rpow_pos_of_pos hs _)))
  have hd : (∑' i, (K i).degreeNorm κ s n) < ⊤ := by
    apply ENNReal.lt_top_of_mul_ne_top_right _ hc
    have hh : c * ∑' i, (K i).degreeNorm κ s n ≤ ∑' i, (K i).normAt κ ρ s := by
      rw [← ENNReal.tsum_mul_left]
      exact ENNReal.tsum_le_tsum (fun i => ENNReal.le_tsum
        (f := fun j : ℕ => ENNReal.ofReal (ρ ^ (j + 2) * s ^ ((j + 2 : ℝ) / 2 - 2)) *
          (K i).degreeNorm κ s j) n)
    exact (hh.trans_lt hK).ne
  apply ENNReal.lt_top_of_mul_ne_top_right _
    (show (Nat.factorial (n + 2) : ENNReal)⁻¹ ≠ 0 by simp)
  have hh : (Nat.factorial (n + 2) : ENNReal)⁻¹ *
      (∑' i, (K i).sectorNorm κ s (n + 1) a) ≤ ∑' i, (K i).degreeNorm κ s n := by
    rw [← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum (fun i => mul_le_mul_right (ENNReal.le_tsum a) _)
  exact (hh.trans_lt hd).ne

/-- Weighted absolute convergence jointly in the tree index and all
relative input positions. The input degree and word are arbitrary. -/
theorem jetKernelTree_joint_weighted_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ * jetPositionWeight κ s ix.2.val) := by
  have hsec := jetKernelTree_sum_sectorNorm_lt_top K κ ρ s hρ hs hK n a
  have hj : (∑' ix : I × RGAnchoredPositionTuple (n + 1),
      ENNReal.ofReal (‖(K ix.1).value (n + 2) a ix.2.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s ix.2.val))) < ⊤ := by
    rw [ENNReal.tsum_prod']
    simpa only [(K _).sectorNorm_eq_at κ s (n + 1) a 0, add_zero] using hsec
  have hw : Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ *
        (s ^ jetWordOrder a * jetPositionWeight κ s ix.2.val)) := by
    have hh := ENNReal.summable_toReal hj.ne
    apply hh.congr
    intro ix
    exact ENNReal.toReal_ofReal (mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg hs.le _) (Real.exp_pos _).le))
  convert hw.mul_right (s ^ jetWordOrder a)⁻¹ using 1
  funext ix
  field_simp

/-- The entire normal family supplies both Taylor moments jointly,
without an interchange of a conditionally convergent tree sum. -/
theorem jetKernelTree_joint_moment_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (r : ℕ) (hr : r ≤ 2) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ * (jetPositionDiameter ix.2.val : ℝ) ^ r) := by
  obtain ⟨C, hC, hb⟩ := jetPositionWeight_scale_moment κ hκ
  have hw := jetKernelTree_joint_weighted_summable K κ ρ s hρ hs hK n a
  have hm (x : RGAnchoredPositionTuple (n + 1)) :
      (s / 2) ^ r * (jetPositionDiameter x.val : ℝ) ^ r ≤
        C * jetPositionWeight κ s x.val := by
    have ht := hb s (s / 2) hs (by positivity) (by linarith) (n + 2) x.val r hr
    have he : 1 ≤ jetPositionWeight κ (s / 2) x.val := by
      apply Real.one_le_exp
      exact mul_nonneg hκ.le (Real.sqrt_nonneg _)
    calc
      _ ≤ ((s / 2) * (jetPositionDiameter x.val : ℝ)) ^ r *
          jetPositionWeight κ (s / 2) x.val := by
        rw [mul_pow]
        exact le_mul_of_one_le_right (by positivity) he
      _ ≤ _ := ht
  have hh : Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ *
        ((s / 2) ^ r * (jetPositionDiameter ix.2.val : ℝ) ^ r)) := by
    apply (hw.mul_right C).of_nonneg_of_le (fun _ => by positivity)
    intro ix
    simpa only [mul_assoc, mul_comm C] using
      mul_le_mul_of_nonneg_left (hm ix.2) (norm_nonneg _)
  convert hh.mul_right ((s / 2) ^ r)⁻¹ using 1
  funext ix
  field_simp

/-- Joint absolute convergence for the ordered sampled Taylor
integrand, with the tree index kept inside the same summability claim. -/
theorem jetKernelTree_joint_taylor_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 2))
    (m : JetMultiIndex) (c : ℂ) (y : ℤ × ℤ) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val * jetTaylorMonomial (ix.2.val j) m * c *
        jetTaylorSampling D k m.order (ix.2.val j) y‖) := by
  obtain ⟨C, hC, hb⟩ := jetTaylorSampling_norm_bound
  have hm := jetKernelTree_joint_moment_summable K κ ρ s hκ hρ hs hK n a m.order m.property
  apply (hm.mul_right (‖c‖ * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro ix
  simp only [norm_mul]
  have hmon := jetTaylorMonomial_norm_le_diameter ix.2 j m
  have hsam := hb D k hd m.order (ix.2.val j) y
  have hh := mul_le_mul hmon hsam (norm_nonneg _)
    (by positivity : 0 ≤ (jetPositionDiameter ix.2.val : ℝ) ^ m.order)
  calc
    _ = ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        (‖jetTaylorMonomial (ix.2.val j) m‖ *
          ‖jetTaylorSampling D k m.order (ix.2.val j) y‖) := by ring
    _ ≤ ‖(K ix.1).value (n + 2) a ix.2.val‖ * ‖c‖ *
        ((jetPositionDiameter ix.2.val : ℝ) ^ m.order * C) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_sum_sectorNorm_lt_top`

```lean
theorem jetKernelTree_sum_sectorNorm_lt_top {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    (∑' i, (K i).sectorNorm κ s (n + 1) a) < ⊤
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_joint_weighted_summable`

```lean
theorem jetKernelTree_joint_weighted_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hρ : 0 < ρ) (hs : 0 < s) (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ * jetPositionWeight κ s ix.2.val)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_joint_moment_summable`

```lean
theorem jetKernelTree_joint_moment_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (r : ℕ) (hr : r ≤ 2) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val‖ * (jetPositionDiameter ix.2.val : ℝ) ^ r)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_joint_taylor_summable`

```lean
theorem jetKernelTree_joint_taylor_summable {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (n : ℕ) (a : Fin (n + 2) → JetLeg) (j : Fin (n + 2))
    (m : JetMultiIndex) (c : ℂ) (y : ℤ × ℤ) :
    Summable (fun ix : I × RGAnchoredPositionTuple (n + 1) =>
      ‖(K ix.1).value (n + 2) a ix.2.val * jetTaylorMonomial (ix.2.val j) m * c *
        jetTaylorSampling D k m.order (ix.2.val j) y‖)
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
