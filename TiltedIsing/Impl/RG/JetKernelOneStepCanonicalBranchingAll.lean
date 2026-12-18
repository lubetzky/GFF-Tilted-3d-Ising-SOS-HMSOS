-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalBranchingEstimate
public import TiltedIsing.Impl.RG.JetKernelOneStepZeroInput
import Mathlib.Tactic

/-! # Branching estimates for all algebraic inputs

 Zero norms annihilate actual coefficients. With no zero
input norm, any infinite input norm makes the positive product infinite.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- The actual canonical branching bound, including zero and infinite
input norms as required by the numerical flow interface. -/
theorem jetKernelOneStep_canonical_branching_estimate
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (hr : 2 ≤ r + 1) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p) :
    (∑' z : JetKernelOneStepColorDatum (r + 1),
      (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
        ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
        (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) *
          ∏ i, (K i).normAt κ ρ s := by
  by_cases hzero : ∃ i, (K i).normAt κ ρ s = 0
  · obtain ⟨i, hi⟩ := hzero
    have hL : (∑' z : JetKernelOneStepColorDatum (r + 1),
        (((JetKernel.oneStepColorContraction g (r + 1) z K).smul
          ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s) = 0 :=
      ENNReal.tsum_eq_zero.mpr (fun z =>
        JetKernel.oneStepColorContraction_pretrimNorm_zero_of_input_norm_zero g z K
          κ ρ s ζ _ hρ hs i hi)
    rw [hL]
    exact zero_le
  · by_cases hfinite : ∀ i, (K i).FiniteAt κ ρ s
    · exact jetKernelOneStep_canonical_branching_estimate_of_finite hr g A B κ ρ s c₁ cΓ ζ
        hρ hκ hs hc₁.le hcΓ hζ hreserve hg hA hB hgs hgl K hfinite
    · obtain ⟨i, hi⟩ := not_forall.mp hfinite
      have htop : (K i).normAt κ ρ s = ⊤ := eq_top_iff.mpr (le_of_not_gt hi)
      have hprod : (∏ j, (K j).normAt κ ρ s) = ⊤ := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), htop,
          ENNReal.top_mul (Finset.prod_ne_zero_iff.mpr (fun j _ hj => hzero ⟨j, hj⟩))]
      have hrpos : 0 < ((r + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r + 1 - 1 by omega)
      have hC : ENNReal.ofReal (4 / (((r + 1 : ℕ) : ℝ) * (r + 1 - 1 : ℕ)) *
          (c₁ / cΓ) ^ (r + 1 - 1) * (1 / 2 : ℝ) ^ (r + 1)) ≠ 0 := by
        apply ne_of_gt
        apply ENNReal.ofReal_pos.mpr
        positivity
      rw [hprod, ENNReal.mul_top hC]
      exact le_top

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_canonical_branching_estimate`

```lean
theorem jetKernelOneStep_canonical_branching_estimate
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r: ℕ}
 (hr: 2 ≤ r + 1) (g: JetKernelOneStepPairingData p)
 (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 < c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (K: Fin (r + 1) → JetKernel p):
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
