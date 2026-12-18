-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCanonicalEnumeration
public import TiltedIsing.Impl.RG.JetKernelOneStepColorNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepHistoryNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepUnitMassComparison
public import TiltedIsing.Impl.RG.JetKernelOneStepDatumFieldCosts
import Mathlib.Tactic

/-! # Concrete canonical datum norms

 The actual normalized color operator is bounded by the
norm of the primitive datum constructed from the same masked inputs.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- The canonical physical datum comparison. The actual carrier norm
is controlled by the actual constructed primitive norm, with all
engineering factors and the disjoint color mask intact. -/
theorem JetKernelOneStepColorDatum.normalized_pretrimNorm_le
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s)
    (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p) (hK : ∀ i, (K i).FiniteAt κ ρ s) :
    (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
      ((Nat.factorial (r + 1) : ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
      ENNReal.ofReal ((d.unitData g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
        (fun i => (((ρ ^ (d.family.words i).length *
          (Real.sqrt s) ^ (d.family.words i).length : ℝ)) : ℂ))).norm
          (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)) := by
  let D := d.unitData g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
    (fun i => (((ρ ^ (d.family.words i).length *
      (Real.sqrt s) ^ (d.family.words i).length : ℝ)) : ℂ))
  have hnorm := D.ofReal_norm (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ)
    (by positivity) (by positivity) (div_nonneg hc₁ hcΓ.le)
  simp_rw [D.field_costs] at hnorm
  have hunit := JetKernel.oneStepMaskedContraction_pretrimNorm_le_unitMass_of_nonconstant
    d.family d.nonconstant (fun i => (d.length i).symm ▸ d.even i) d.mask K g
    κ ρ s cΓ ζ hρ hs hcΓ hζ
  apply hunit.trans_eq
  rw [hnorm]
  apply tsum_congr
  intro u
  congr 1
  dsimp only [D, JetKernelOneStepColorDatum.unitData,
    JetKernelOneStepColorDatum.primitiveData, jetKernelOneStepFinitePrimitiveData,
    jetKernelOneStepPrimitiveData, id]
  ring

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `JetKernelOneStepColorDatum.normalized_pretrimNorm_le`

```lean
theorem JetKernelOneStepColorDatum.normalized_pretrimNorm_le
 {p: Fin 2 → ℝ × ℝ} {H: Type*}
 [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r: ℕ}
 (d: JetKernelOneStepColorDatum (r + 1)) (g: JetKernelOneStepPairingData p)
 (A B: JetLeg × (ℤ × ℤ) → H)
 (κ ρ s c₁ cΓ : ℝ) (ζ : ℂ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs: 0 < s)
 (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ) (hζ : ζ ≠ 0)
 (hg: ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
 (hA: ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hB: ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
 (hgs: ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (K: Fin (r + 1) → JetKernel p) (hK: ∀ i, (K i).FiniteAt κ ρ s):
 (((JetKernel.oneStepColorContraction g (r + 1) d K).smul
 ((Nat.factorial (r + 1): ℂ)⁻¹)).normalize ζ).pretrimNorm κ ρ s ≤
 ENNReal.ofReal ((d.unitData g A B κ ρ s c₁ cΓ hρ hκ hs hcΓ hg hA hB hgs hgl K hK
 (fun i => (((ρ ^ (d.family.words i).length *
 (Real.sqrt s) ^ (d.family.words i).length: ℝ)): ℂ))).norm
 (1 / Real.sqrt (2 * ‖ζ‖)) (Real.sqrt cΓ / ρ))
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
