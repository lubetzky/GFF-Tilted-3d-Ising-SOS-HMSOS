-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreeJointMoments
public import TiltedIsing.Impl.RG.JetKernelTrimAdd
import Mathlib.Tactic

/-!
# Infinite tree sums in the sampled Taylor coefficients
 The normal input mass supplies
the joint Taylor convergence used here. These identities concern the
actual quadratic and quartic formulas, including the telescope masks.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Quadratic Taylor coefficients commute with a normal tree sum. -/
theorem jetKernelTree_quadraticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    Summable (fun i => (K i).quadraticTrimCoefficient D k a y) ∧
      (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
        ∑' i, (K i).quadraticTrimCoefficient D k a y := by
  let P := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) =>
    (∑ i, (b i).order) < 2 ∧ m.order = 2 - ∑ i, (b i).order ∧
      (a 0).2 = b 0 ∧ (a 1).2.val = (b 1).val + m.val
  let F := fun (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) (i : I) (z : ℤ × ℤ) =>
    (K i).value 2 (fun j => ((a j).1, b j)) ![0,z] * jetTaylorMonomial z m *
      (Nat.factorial m.order : ℂ) * jetTaylorSampling D k m.order z y
  have hJ (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (Function.uncurry (F b m)) := by
    have hh := jetKernelTree_joint_taylor_summable K κ ρ s hκ hρ hs hK D k hd
      0 (fun j => ((a j).1, b j)) 1 m (Nat.factorial m.order : ℂ) y
    have he := hh.comp_injective
      (Equiv.prodCongr (Equiv.refl I) jetQuadraticRelativeEquiv.symm).injective
    exact he.of_norm
  have hterm (b : Fin 2 → JetMultiIndex) (m : JetMultiIndex) :
      Summable (fun i => if P b m then ∑' z, F b m i z else 0) := by
    by_cases hp : P b m
    · simpa only [if_pos hp, Function.uncurry] using (hJ b m).prod
    · simp only [if_neg hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0) :=
    summable_sum (fun b _ => summable_sum (fun m _ => hterm b m))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
    ∑' i, ∑ b : Fin 2 → JetMultiIndex, ∑ m : JetMultiIndex,
      if P b m then ∑' z, F b m i z else 0
  rw [Summable.tsum_finsetSum
    (fun b _ => summable_sum (fun m _ => hterm b m))]
  unfold JetKernel.quadraticTrimCoefficient
  apply Finset.sum_congr rfl
  intro b _
  rw [Summable.tsum_finsetSum (fun m _ => hterm b m)]
  apply Finset.sum_congr rfl
  intro m _
  change (if P b m then _ else 0) = _
  by_cases hp : P b m
  · simp only [if_pos hp]
    calc
      _ = ∑' z, ∑' i, F b m i z := by
        apply tsum_congr
        intro z
        simp only [JetKernel.tsum, F, tsum_mul_right]
      _ = _ := (hJ b m).tsum_comm
  · simp [hp]

set_option backward.isDefEq.respectTransparency false in
/-- Quartic Taylor coefficients commute with a normal tree sum, with
the same ordered telescope support and zero-jet input words. -/
theorem jetKernelTree_quarticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    Summable (fun i => (K i).quarticTrimCoefficient D k a x) ∧
      (JetKernel.tsum K).quarticTrimCoefficient D k a x =
        ∑' i, (K i).quarticTrimCoefficient D k a x := by
  let P := fun (j : Fin 3) (e : Fin 2) =>
    ∀ i : Fin 4, (a i).2 = if i = j.succ then JetMultiIndex.unit e else JetMultiIndex.zero
  let F := fun (j : Fin 3) (e : Fin 2) (i : I) (z : RGAnchoredPositionTuple 3) =>
    if jetQuarticTelescopeSupport j x z then
      (K i).value 4 (fun v => ((a v).1, JetMultiIndex.zero)) z.val *
        jetTaylorMonomial (z.val j.succ) (JetMultiIndex.unit e) *
          jetTaylorSampling D k 1 (z.val j.succ) (x j.succ) else 0
  have hJ (j : Fin 3) (e : Fin 2) : Summable (Function.uncurry (F j e)) := by
    have he : (JetMultiIndex.unit e).order = 1 := by
      fin_cases e <;> simp [JetMultiIndex.unit, JetMultiIndex.order]
    have hh := jetKernelTree_joint_taylor_summable K κ ρ s hκ hρ hs hK D k hd
      2 (fun v => ((a v).1, JetMultiIndex.zero)) j.succ (JetMultiIndex.unit e) 1 (x j.succ)
    simp only [he, mul_one] at hh
    apply hh.of_norm_bounded
    intro iz
    dsimp [F, Function.uncurry]
    split_ifs <;> simp only [norm_zero, le_refl, norm_nonneg]
  have hterm (j : Fin 3) (e : Fin 2) :
      Summable (fun i => if P j e then ∑' z, F j e i z else 0) := by
    by_cases hp : P j e
    · simpa only [if_pos hp, Function.uncurry] using (hJ j e).prod
    · simp only [if_neg hp]; exact summable_zero
  have hsum : Summable (fun i => ∑ j : Fin 3, ∑ e : Fin 2,
      if P j e then ∑' z, F j e i z else 0) :=
    summable_sum (fun j _ => summable_sum (fun e _ => hterm j e))
  refine ⟨hsum, ?_⟩
  change (JetKernel.tsum K).quarticTrimCoefficient D k a x =
    ∑' i, ∑ j : Fin 3, ∑ e : Fin 2, if P j e then ∑' z, F j e i z else 0
  rw [Summable.tsum_finsetSum
    (fun j _ => summable_sum (fun e _ => hterm j e))]
  unfold JetKernel.quarticTrimCoefficient
  apply Finset.sum_congr rfl
  intro j _
  rw [Summable.tsum_finsetSum (fun e _ => hterm j e)]
  apply Finset.sum_congr rfl
  intro e _
  change (if P j e then _ else 0) = _
  by_cases hp : P j e
  · simp only [if_pos hp]
    calc
      _ = ∑' z, ∑' i, F j e i z := by
        apply tsum_congr
        intro z
        by_cases hz : jetQuarticTelescopeSupport j x z
        · simp only [F, if_pos hz, JetKernel.tsum, tsum_mul_right]
        · simp [F, hz]
      _ = _ := (hJ j e).tsum_comm
  · simp [hp]

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_quadraticTrimCoefficient_tsum`

```lean
theorem jetKernelTree_quadraticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (a : Fin 2 → JetLeg) (y : ℤ × ℤ) :
    Summable (fun i => (K i).quadraticTrimCoefficient D k a y) ∧
      (JetKernel.tsum K).quadraticTrimCoefficient D k a y =
        ∑' i, (K i).quadraticTrimCoefficient D k a y
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTree_quarticTrimCoefficient_tsum`

```lean
theorem jetKernelTree_quarticTrimCoefficient_tsum {I : Type*}
    {p : Fin 2 → ℝ × ℝ} (K : I → JetKernel p) (κ ρ s : ℝ)
    (hκ : 0 < κ) (hρ : 0 < ρ) (hs : 0 < s)
    (hK : (∑' i, (K i).normAt κ ρ s) < ⊤)
    (D : InfraredShellData) (k : ℕ) (hd : 2 * infraredScale D k ≤ 1)
    (a : Fin 4 → JetLeg) (x : Fin 4 → ℤ × ℤ) :
    Summable (fun i => (K i).quarticTrimCoefficient D k a x) ∧
      (JetKernel.tsum K).quarticTrimCoefficient D k a x =
        ∑' i, (K i).quarticTrimCoefficient D k a x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
