-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalComparison
public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalIndex
public import TiltedIsing.Impl.RG.JetKernelOneStepShiftedColorSum
public import TiltedIsing.Impl.RG.JetKernelOneStepInputNormSeries
import Mathlib.Tactic

/-! # Summing the canonical branching primitive data

 Disjoint input color masses, finite original norms and
the uniform counted reserve give the full infinite input-degree sum.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Absolute convergence and the exact branching bound for the actual
constructed canonical primitive data over all input degrees. -/
theorem jetKernelOneStep_canonical_branching_norm
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (hr : 2 ≤ r + 1) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    let data := fun (d : Fin (r + 1) → ℕ)
      (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
      (b : JetKernelOneStepColorFiber d e.val S) =>
        (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).unitData
          g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
          (fun i => (((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ))
    Summable (fun d => ∑ e, ∑ S, ∑ b,
      (data d e S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
    (∑' d, ∑ e, ∑ S, ∑ b,
      (data d e S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
      (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, ((K i).normAt κ ρ s).toReal := by
  dsimp only
  let M := fun (i : Fin (r + 1)) (n : ℕ) =>
    (ENNReal.ofReal (ρ ^ (n + 2) * s ^ ((n + 2 : ℝ) / 2 - 2)) *
      (K i).degreeNorm κ s n).toReal
  have hM (i : Fin (r + 1)) (n : ℕ) : 0 ≤ M i n := ENNReal.toReal_nonneg
  have hMs (i) : Summable (M i) := ENNReal.summable_toReal (ne_of_lt (hK i))
  have hMt (i) : (∑' n, M i n) = ((K i).normAt κ ρ s).toReal :=
    (ENNReal.tsum_toReal_eq (ENNReal.ne_top_of_tsum_ne_top (ne_of_lt (hK i)))).symm
  let c := fun (d : Fin (r + 1) → ℕ) i =>
    (((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ)
  let mass := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (b : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).inputMass K κ s (c d)
  have hpartition (d) (e : {e // e ∈ jetKernelOneStepRetainedBox d})
      (S : JetKernelOneStepSelections (fun i => d i + 2) e.val) :
      (∑ b, ∏ i, mass d e S b i) ≤ ∏ i, M i (d i) := by
    by_cases hEven : ∀ i, Even (d i + 2)
    · apply (jetKernelOneStepColorFiber_input_partition (by omega) d e.val S
        K κ ρ s hK hρ hs (c d)).trans_eq
      apply Finset.prod_congr rfl
      intro i _
      dsimp only [M, c]
      rw [jetKernelOneStep_input_engineering _ (hEven i) ρ s hρ hs,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      push_cast
      rfl
    · haveI : IsEmpty (JetKernelOneStepColorFiber d e.val S) :=
        ⟨fun b => hEven b.property.2.2⟩
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      exact Finset.prod_nonneg (fun i _ => hM i _)
  have hh := jetKernelOneStep_shifted_color_branching_norm hr
    (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ) (c₁ / cΓ)
    (by positivity) (by positivity) (div_nonneg hc₁ hcΓ.le) hreserve M hM hMs
    jetKernelOneStepRetainedBox (fun _ => Finset.Subset.refl _)
    (fun d e S => JetKernelOneStepColorFiber d e.val S) mass hpartition
    (fun d e S b => (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).unitData
      g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK (c d))
  simpa only [hMt] using hh

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_canonical_branching_norm`

```lean
theorem jetKernelOneStep_canonical_branching_norm
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r: ℕ}
 (hr: 2 ≤ r + 1) (g: JetKernelOneStepPairingData p)
 (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 let data := fun (d: Fin (r + 1) → ℕ)
 (e: {e // e ∈ jetKernelOneStepRetainedBox d})
 (S: JetKernelOneStepSelections (fun i => d i + 2) e.val)
 (b: JetKernelOneStepColorFiber d e.val S) =>
 (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).unitData
 g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
 (fun i => (((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2): ℝ)): ℂ))
 Summable (fun d => ∑ e, ∑ S, ∑ b,
 (data d e S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ∧
 (∑' d, ∑ e, ∑ S, ∑ b,
 (data d e S b).norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) ≤
 (4 / (((r + 1 : ℕ): ℝ) * (r + 1 - 1 : ℕ)) *
 (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
 ∏ i, ((K i).normAt κ ρ s).toReal
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
