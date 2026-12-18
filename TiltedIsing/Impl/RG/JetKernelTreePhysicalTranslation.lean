-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePhysicalExpansion
public import TiltedIsing.Impl.RG.JetKernelOneStepConcreteDatumNorm
import Mathlib.Tactic

/-!
# Removing the temporary pin from the signed vertex expansion

Translation keeps the actual Fermi character.
It reindexes the internal sum by a bijection and introduces neither
a sampling constant nor a new sum over anchors.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Exact translation of the signed normalized masked contraction. -/
theorem jetKernelTree_masked_normalized_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
      α (fun j => x j + t) =
      jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
        α x * renormalizedLatticeCharacter (jetWordMomentum p α) t := by
  let phase : JetLeg → ℂ := fun l => renormalizedLatticeCharacter
    (infraredSignedMomentum l.1 (p (infraredLabelFlavor l.1))) t
  have hK (i : Fin r) (β : Fin (a.words i).length → JetLeg)
      (y : Fin (a.words i).length → ℤ × ℤ) :
      jetKernelOneStepMaskedInput a mask K i β (fun j => y j + t) =
        jetKernelOneStepMaskedInput a mask K i β y * ∏ j, phase (β j) := by
    rw [jetKernelOneStepMaskedInput_translate]
    simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  unfold jetKernelOneStepNormalizedContraction
  rw [jetKernelOneStepContraction_translate a heven g.value t phase
    (g.translate t) (g.phase t) _ hK]
  simp only [jetWordMomentum, renormalizedLatticeCharacter_sum, phase]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Infinite multilinear expansion on the physical carrier at arbitrary
external positions. The temporary occurrence pin is removed with its
character, before applying the normalized exterior projection. -/
theorem jetKernelTreePhysical_normalizedContraction_tsum
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    Summable (fun t : (i : Fin (r + 1)) → I i =>
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x) ∧
    jetKernelOneStepNormalizedContraction d.family g.value
      (jetKernelOneStepMaskedInput d.family d.mask (fun i => JetKernel.tsum (K i))) α x =
      ∑' t : (i : Fin (r + 1)) → I i,
        jetKernelOneStepNormalizedContraction d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x := by
  let pin : Fin d.external := ⟨0, by have hn := d.nonconstant; change 2 ≤ d.external at hn; omega⟩
  let y : Fin d.external → ℤ × ℤ := fun j => x j - x pin
  have hy : y pin = 0 := sub_self _
  obtain ⟨hseries, he⟩ := jetKernelTreePhysical_normalizedContraction_tsum_pinned d g A B
    κ ρ s c₁ cΓ hρ hκ hs hc₁ hcΓ hg hA hB hgs hgl I K hK α y hy
  have hrepr : (fun j => y j + x pin) = x := by funext j; dsimp [y]; abel
  let χ := renormalizedLatticeCharacter (jetWordMomentum p α) (x pin)
  have hleft : jetKernelOneStepNormalizedContraction d.family g.value
      (jetKernelOneStepMaskedInput d.family d.mask (fun i => JetKernel.tsum (K i))) α x =
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => JetKernel.tsum (K i))) α y * χ := by
    rw [← hrepr]
    exact jetKernelTree_masked_normalized_translate g d.family
      (fun i => (d.length i).symm ▸ d.even i) d.mask _ α y (x pin)
  have hterm (t : (i : Fin (r + 1)) → I i) :
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x =
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α y * χ := by
    rw [← hrepr]
    exact jetKernelTree_masked_normalized_translate g d.family
      (fun i => (d.length i).symm ▸ d.even i) d.mask _ α y (x pin)
  constructor
  · simp_rw [hterm]
    exact hseries.mul_right χ
  · rw [hleft, he, ← tsum_mul_right]
    apply tsum_congr
    intro t
    exact (hterm t).symm

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTree_masked_normalized_translate`

```lean
theorem jetKernelTree_masked_normalized_translate
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p)
    {r q n : ℕ} [Nonempty (Fin r)]
    (a : GaussianOccurrenceFamily (Fin r) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (mask : (i : Fin r) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin r → JetKernel p) (α : Fin n → JetLeg) (x : Fin n → ℤ × ℤ) (t : ℤ × ℤ) :
    jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
      α (fun j => x j + t) =
      jetKernelOneStepNormalizedContraction a g.value (jetKernelOneStepMaskedInput a mask K)
        α x * renormalizedLatticeCharacter (jetWordMomentum p α) t
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
Source mapping: the declaration docstring above; this is an internal proof ingredient or diagnostic, not a source-node completion.

### `jetKernelTreePhysical_normalizedContraction_tsum`

```lean
theorem jetKernelTreePhysical_normalizedContraction_tsum
    {p : Fin 2 → ℝ × ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (g : JetKernelOneStepPairingData p)
    (A B : JetLeg × (ℤ × ℤ) → E) (κ ρ s c₁ cΓ : ℝ)
    (hρ : 0 < ρ) (hκ : 0 ≤ κ) (hs : 0 < s) (hc₁ : 0 ≤ c₁) (hcΓ : 0 < cΓ)
    (hg : ∀ l m, g.value l m = ⟪A l, B m⟫_ℂ)
    (hA : ∀ l, ‖A l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hB : ∀ l, ‖B l‖ ≤ Real.sqrt (cΓ * s) * s ^ l.1.2.order)
    (hgs : ∀ l m, Summable (fun x => ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x))
    (hgl : ∀ l m, (∑' x, ‖g.value (l,x) (m,0)‖ * jetKernelOneStepLineWeight κ s x) ≤
      c₁ * s ^ (l.2.order + m.2.order) / s)
    (I : Fin (r + 1) → Type*) (K : (i : Fin (r + 1)) → I i → JetKernel p)
    (hK : ∀ i, (∑' t, (K i t).normAt κ ρ s) < ⊤)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    Summable (fun t : (i : Fin (r + 1)) → I i =>
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x) ∧
    jetKernelOneStepNormalizedContraction d.family g.value
      (jetKernelOneStepMaskedInput d.family d.mask (fun i => JetKernel.tsum (K i))) α x =
      ∑' t : (i : Fin (r + 1)) → I i,
        jetKernelOneStepNormalizedContraction d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x
```

Parameters and hypotheses: the displayed binders, in their displayed order.
Conclusion: the full proposition after the final binder, including any displayed let.
-/
