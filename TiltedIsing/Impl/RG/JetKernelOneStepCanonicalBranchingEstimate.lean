-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranching
import Mathlib.Tactic

/-! # The canonical branching norm estimate for finite inputs

 The constructed primitive norm sum controls the actual
carrier operators through the exact canonical datum enumeration.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The branching clause on the actual canonical carrier
operators, with finite original input norms. -/
theorem jetKernelOneStep_canonical_branching_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (hr : 2 ≤ r + 1) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    (∑' z : JetKernelOneStepColorDatum (r + 1),
      (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, (K i).normAt κ ρ s := by
  let data := fun (d : Fin (r + 1) → ℕ)
    (e : {e // e ∈ jetKernelOneStepRetainedBox d})
    (S : JetKernelOneStepSelections (fun i => d i + 2) e.val)
    (b : JetKernelOneStepColorFiber d e.val S) =>
      (jetKernelOneStepDatumOfFiber (by omega) d e.val S b).unitData
        g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
        (fun i => (((ρ ^ (d i + 2) * (Real.sqrt s) ^ (d i + 2) : ℝ)) : ℂ))
  have hh := jetKernelOneStep_canonical_branching_norm hr g A B κ ρ s c₁ cΓ ζ
    hρ hκ hs hc₁ hcΓ hreserve hg hA hB hgs hgl K hK
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / ρ
  have hn d e S b : 0 ≤ (data d e S b).norm a τ :=
    (data d e S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepColorDatum (r + 1)) :
      (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
        ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := by
    have hz := z.normalized_pretrimNorm_le
      g A B κ ρ s c₁ cΓ ζ hρ hκ hs hc₁ hcΓ hζ hg hA hB hgs hgl K hK
    have hc : (fun i => (((ρ ^ (z.family.words i).length *
        (Real.sqrt s) ^ (z.family.words i).length : ℝ)) : ℂ)) =
        (fun i => (((ρ ^ (z.degree i + 2) * (Real.sqrt s) ^ (z.degree i + 2) : ℝ)) : ℂ)) := by
      funext i
      rw [z.length]
    rw [hc] at hz
    exact hz
  have henum :
      (∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ)) =
      ∑' d, ∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ) := by
    rw [← (jetKernelOneStepCanonicalEquiv (by omega : 0 < r + 1)).symm.tsum_eq]
    change (∑' z : JetKernelOneStepCanonicalIndex (r + 1),
      ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ)) = _
    simp only [JetKernelOneStepCanonicalIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
  have hfinite (d) :
      (∑ e, ∑ S, ∑ b, ENNReal.ofReal ((data d e S b).norm a τ)) =
      ENNReal.ofReal (∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hn d e S b)))]
    apply Finset.sum_congr rfl
    intro e _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hn d e S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hn d e S b)
  calc
    _ ≤ ∑' z : JetKernelOneStepColorDatum (r + 1),
        ENNReal.ofReal ((data z.degree ⟨z.retained, z.retained_mem⟩ z.selection
          ⟨z.color, z.balanced, z.nonconstant, z.even⟩).norm a τ) := ENNReal.tsum_le_tsum hpoint
    _ = _ := henum
    _ = ENNReal.ofReal (∑' d, ∑ e, ∑ S, ∑ b, (data d e S b).norm a τ) := by
      simp_rw [hfinite]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun d => Finset.sum_nonneg (fun e _ => Finset.sum_nonneg (fun S _ =>
          Finset.sum_nonneg (fun b _ => hn d e S b)))) hh.1).symm
    _ ≤ ENNReal.ofReal ((4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, ((K i).normAt κ ρ s).toReal) := ENNReal.ofReal_le_ofReal hh.2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
      apply Finset.prod_congr rfl
      intro i _
      exact ENNReal.ofReal_toReal (ne_of_lt (hK i))

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_canonical_branching_estimate_of_finite`

```lean
theorem jetKernelOneStep_canonical_branching_estimate_of_finite
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r: ℕ}
 (hr: 2 ≤ r + 1) (g: JetKernelOneStepPairingData p)
 (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 (∑' z: JetKernelOneStepColorDatum (r + 1),
 (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal (4 / (((r + 1 : ℕ): ℝ) * (r + 1 - 1 : ℕ)) *
 (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
 ∏ i, (K i).normAt κ ρ s
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
