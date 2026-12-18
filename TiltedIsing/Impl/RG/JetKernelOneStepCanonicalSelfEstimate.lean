-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalSelf
import Mathlib.Tactic

/-! # The concrete contracted one-input norm estimate

 The canonical self index excludes carry by its actual
paired occurrence count. Primitive sums control the actual carrier norm.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The contracted one-input clause for finite original
input norm, with the exact `4 Cs τ²` constant. -/
theorem jetKernelOneStep_canonical_self_estimate_of_finite
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (g : JetKernelOneStepPairingData p) (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
    (hreserve : 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (V : JetKernel p) (hV : V.FiniteAt κ ρ s) :
    (∑' z : JetKernelOneStepCanonicalSelfIndex,
      ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).pretrimNorm κ ρ s) ≤
      ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) *
        V.normAt κ ρ s := by
  let data := fun (f : ℕ) (c : {c // c ∈ Finset.range (f + 1)})
    (S : JetKernelOneStepSelections (fun _ : Fin 1 => f + 2) (fun _ => f - c.val))
    (b : JetKernelOneStepColorFiber (fun _ => f) (fun _ => f - c.val) S) =>
      (jetKernelOneStepDatumOfFiber (by omega) (fun _ => f) (fun _ => f - c.val) S b).unitData
        g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl (fun _ => V) (fun _ => hV)
        (fun _ => (((ρ ^ (f + 2) * (Real.sqrt s) ^ (f + 2) : ℝ)) : ℂ))
  have hh := jetKernelOneStep_canonical_self_norm g A B κ ρ s c₁ cΓ ε ζ
    hρ hκ hs hc₁ hcΓ hε hζ hreserve hg hA hB hgs hgl V hV
  have hne : ζ ≠ 0 := by
    intro hz
    rw [hz] at hζ
    norm_num at hζ
    linarith
  let a := 1 / Real.sqrt (2 * ‖ζ‖)
  let τ := Real.sqrt cΓ / ρ
  have hn f c S b : 0 ≤ (data f c S b).norm a τ :=
    (data f c S b).norm_nonneg a τ (by dsimp [a]; positivity) (by dsimp [τ]; positivity)
  have hpoint (z : JetKernelOneStepCanonicalSelfIndex) :
      ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ) := by
    have hz := z.datum.normalized_pretrimNorm_le
      g A B κ ρ s c₁ cΓ ζ hρ hκ hs hc₁ hcΓ hne hg hA hB hgs hgl
      (fun _ => V) (fun _ => hV)
    have hc : (fun i => (((ρ ^ (z.datum.family.words i).length *
        (Real.sqrt s) ^ (z.datum.family.words i).length : ℝ)) : ℂ)) =
        (fun _ : Fin 1 => (((ρ ^ (z.1 + 2) * (Real.sqrt s) ^ (z.1 + 2) : ℝ)) : ℂ)) := by
      funext i
      rw [z.datum.length]
      rfl
    rw [hc] at hz
    conv_lhs at hz => rw [Nat.factorial_one, Nat.cast_one, inv_one, JetKernel.oneStep_smul_one]
    exact hz
  have henum :
      (∑' z : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ)) =
      ∑' f, ∑ c, ∑ S, ∑ b, ENNReal.ofReal ((data f c S b).norm a τ) := by
    simp only [JetKernelOneStepCanonicalSelfIndex, ENNReal.tsum_sigma']
    simp only [tsum_fintype]
  have hfinite (f) :
      (∑ c, ∑ S, ∑ b, ENNReal.ofReal ((data f c S b).norm a τ)) =
      ENNReal.ofReal (∑ c, ∑ S, ∑ b, (data f c S b).norm a τ) := by
    symm
    rw [ENNReal.ofReal_sum_of_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
      Finset.sum_nonneg (fun b _ => hn f c S b)))]
    apply Finset.sum_congr rfl
    intro c _
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => Finset.sum_nonneg (fun b _ => hn f c S b))]
    apply Finset.sum_congr rfl
    intro S _
    exact ENNReal.ofReal_sum_of_nonneg (fun b _ => hn f c S b)
  have hCs : 0 ≤ jetKernelOneStepSelfConstant := by
    have hh := jetKernelOneStep_le_self_constant 0
    norm_num at hh
    linarith
  calc
    _ ≤ ∑' z : JetKernelOneStepCanonicalSelfIndex,
        ENNReal.ofReal ((data z.1 z.2.1 z.2.2.1 z.2.2.2).norm a τ) := ENNReal.tsum_le_tsum hpoint
    _ = _ := henum
    _ = ENNReal.ofReal (∑' f, ∑ c, ∑ S, ∑ b, (data f c S b).norm a τ) := by
      simp_rw [hfinite]
      exact (ENNReal.ofReal_tsum_of_nonneg
        (fun f => Finset.sum_nonneg (fun c _ => Finset.sum_nonneg (fun S _ =>
          Finset.sum_nonneg (fun b _ => hn f c S b)))) hh.1).symm
    _ ≤ ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2 *
        (V.normAt κ ρ s).toReal) := ENNReal.ofReal_le_ofReal hh.2
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (ne_of_lt hV)]

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_canonical_self_estimate_of_finite`

```lean
theorem jetKernelOneStep_canonical_self_estimate_of_finite
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (g: JetKernelOneStepPairingData p) (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ ε : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hε : ε ≤ (1 / 96 : ℝ)) (hζ : ‖ζ - 1‖ ≤ ε)
 (hreserve: 1 / Real.sqrt (2 * ‖ζ‖) + 4 * (Real.sqrt cΓ / ρ) ≤ 1)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (V: JetKernel p) (hV: V.FiniteAt κ ρ s):
 (∑' z: JetKernelOneStepCanonicalSelfIndex,
 ((JetKernel.oneStepCanonicalSelf g z V).normalize ζ).pretrimNorm κ ρ s) ≤
 ENNReal.ofReal (4 * jetKernelOneStepSelfConstant * (Real.sqrt cΓ / ρ) ^ 2) *
 V.normAt κ ρ s
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
