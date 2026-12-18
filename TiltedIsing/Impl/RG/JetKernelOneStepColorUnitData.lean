-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepColorPrimitiveData
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveRows
import Mathlib.Tactic

/-! # Canonical data in unit Gram coordinates

 (G1), (G2). Shell jet powers are removed from both
ends of each line, with the counting measure on the lattice unchanged.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

/-- Primitive differentiated shell rows give the exact unit-pairing
row bound required by the canonical norm datum. -/
theorem jetKernelOneStep_unit_line
    (g : (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
    (κ s c₁ cΓ : ℝ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (l m : JetLeg) :
    Summable (fun x => ‖jetKernelOneStepUnitPairing s cΓ g (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ∧
    (∑' x, ‖jetKernelOneStepUnitPairing s cΓ g (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ (c₁ / cΓ) / s ^ 2 := by
  let t := (cΓ * s)⁻¹ * (s ^ l.2.order)⁻¹ * (s ^ m.2.order)⁻¹
  have he (x) : ‖jetKernelOneStepUnitPairing s cΓ g (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x =
        t * (‖g (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) := by
    simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing,
      norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs, abs_of_pos hcΓ]
    dsimp only [t]
    ring
  simp_rw [he]
  refine ⟨(hgs l m).mul_left t, ?_⟩
  rw [tsum_mul_left]
  apply (mul_le_mul_of_nonneg_left (hgl l m) (by dsimp [t]; positivity)).trans_eq
  dsimp only [t]
  rw [pow_add]
  field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The actual canonical color datum with its physical differentiated
Gram rows and G1 line estimates. All finite input masses and all
occurrence geometry are supplied internally. -/
@[expose] noncomputable def JetKernelOneStepColorDatum.unitData
    {p : Fin 2 → ℝ × ℝ} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → H)
    (κ ρ s c₁ cΓ : ℝ) (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ *
      jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
    (K : Fin (r + 1) → JetKernel p)
    (hK : ∀ i, (K i).FiniteAt κ ρ s) (c : Fin (r + 1) → ℂ) :
    JetKernelOneStepNormData JetLeg (ℤ × ℤ) H
      (fun i => d.degree i + 2) d.retained (d.inputMass K κ s c) (c₁ / cΓ) := by
  have hgram := jetKernelOneStep_unit_gram s cΓ hs hcΓ g.value A B hg hA hB
  refine d.primitiveData (jetKernelOneStepUnitPairing s cΓ g.value) ?_
    (jetKernelOneStepUnitVector s cΓ A) (jetKernelOneStepUnitVector s cΓ B)
    hgram.1 hgram.2.1 hgram.2.2 κ ρ s (c₁ / cΓ) hρ hκ hs
    (fun l m => (jetKernelOneStep_unit_line g.value κ s c₁ cΓ hs hcΓ hgs hgl l m).1)
    (fun l m => (jetKernelOneStep_unit_line g.value κ s c₁ cΓ hs hcΓ hgs hgl l m).2)
    K hK c
  intro t l m
  simp only [jetKernelOneStepUnitPairing, jetKernelOneStepJetPairing, g.translate]

end TiltedIsing.Impl.RG

/-!
## Assembly statements (this continuation)

These declarations implement on the actual occurrence and jet carriers.

### `jetKernelOneStep_unit_line`

```lean
theorem jetKernelOneStep_unit_line
 (g: (JetLeg × (ℤ × ℤ)) → (JetLeg × (ℤ × ℤ)) → ℂ)
 (κ s c₁ cΓ : ℝ) (hs: 0 < s) (hcΓ : 0 < cΓ)
 (hgs: ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
 jetKernelOneStepLineWeight κ s x))
 (hgl: ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ c₁ * s ^ (l.2.order + m.2.order) / s)
 (l m: JetLeg):
 Summable (fun x => ‖jetKernelOneStepUnitPairing s cΓ g (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ∧
 (∑' x, ‖jetKernelOneStepUnitPairing s cΓ g (l,x) (m,0)‖ *
 jetKernelOneStepLineWeight κ s x) ≤ (c₁ / cΓ) / s ^ 2
```

Quantifiers and primitive hypotheses: the displayed binders, in their displayed order and ambient module variable context.
Conclusion: the full proposition after the final binder colon, including any displayed `let` binding.
-/
