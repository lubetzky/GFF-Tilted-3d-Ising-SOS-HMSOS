-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelTreePhysicalJoint
public import TiltedIsing.Impl.RG.JetKernelTreeCompleteExpansion
import Mathlib.Tactic

/-!
# Physical signed vertex expansion from the primitive shell bounds
 The unit-Gram complete
majorant proves the needed signed Fubini identity. Exact jet and
Gram transport then returns to the original physical contraction.
The retained position is pinned only during this calculation.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

set_option backward.isDefEq.respectTransparency false in
/-- Physical normalized ordered contraction commutes with independent
normal child sums at a fixed pinned output. No joint signed summability,
multilinearity or vertex-series identity is supplied as a hypothesis. -/
theorem jetKernelTreePhysical_normalizedContraction_tsum_pinned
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
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (hx : x ⟨0, by have hn := d.nonconstant; change 2 ≤ d.external at hn; omega⟩ = 0) :
    Summable (fun t : (i : Fin (r + 1)) → I i =>
      jetKernelOneStepNormalizedContraction d.family g.value
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x) ∧
    jetKernelOneStepNormalizedContraction d.family g.value
      (jetKernelOneStepMaskedInput d.family d.mask (fun i => JetKernel.tsum (K i))) α x =
      ∑' t : (i : Fin (r + 1)) → I i,
        jetKernelOneStepNormalizedContraction d.family g.value
          (jetKernelOneStepMaskedInput d.family d.mask (fun i => K i (t i))) α x := by
  let pin : Fin d.external := ⟨0, by have hn := d.nonconstant; change 2 ≤ d.external at hn; omega⟩
  let KU := fun (i : Fin (r + 1)) (t : I i) => ((K i t).rescaleJets s).smul 1
  let FU := fun (i : Fin (r + 1)) (t : I i)
      (β : Fin (d.family.words i).length → JetLeg) (y : Fin (d.family.words i).length → ℤ × ℤ) =>
    if d.mask i β then (KU i t).value _ β y else 0
  have hchild (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) (i : Fin (r + 1)) :
      Summable (fun t => ‖FU i t
        (fun j => (jetKernelOneStepOccurrences z α x ((d.family.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((d.family.words i).get j)).2)‖) := by
    have hvalue (n : ℕ) (hn : n = d.degree i + 2)
        (β : Fin n → JetLeg) (y : Fin n → ℤ × ℤ) :
        Summable (fun t => (K i t).value n β y) := by
      subst n
      exact JetKernel.coefficient_summable_of_sum_normAt_lt_top
        (K i) κ ρ s hρ hs (hK i) (d.degree i) β y
    dsimp only [FU]
    split_ifs
    · have hv := hvalue _ (d.length i)
        (fun j => (jetKernelOneStepOccurrences z α x ((d.family.words i).get j)).1)
        (fun j => (jetKernelOneStepOccurrences z α x ((d.family.words i).get j)).2)
      simpa only [KU, JetKernel.smul, one_mul, JetKernel.rescaleJets, norm_mul] using
        hv.norm.mul_left ‖(s : ℂ) ^ jetWordOrder
          (fun j => (jetKernelOneStepOccurrences z α x ((d.family.words i).get j)).1)‖
    · simp only [norm_zero]; exact summable_zero
  have hfull := jetKernelTreePhysical_joint_complete_summable d g A B κ ρ s c₁ cΓ
    hρ hκ hs hc₁ hcΓ hg hA hB hgs hgl I K hK
  have hgram := jetKernelOneStep_unit_gram s cΓ hs hcΓ g.value A B hg hA hB
  have hraw := jetKernelTreeContraction_map_tsum_of_complete_majorant d.family
    (fun i => (d.length i).symm ▸ d.even i) (jetKernelOneStepUnitPairing s cΓ g.value)
    (jetKernelOneStepUnitVector s cΓ A) (jetKernelOneStepUnitVector s cΓ B) 1
    (by norm_num) hgram.1 hgram.2.1 hgram.2.2 I FU
    (fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x) pin hfull α x hx
    (mul_pos (inv_pos.mpr (sq_pos_of_pos hs)) (Real.exp_pos _)) hchild
  have hjoint := jetKernelTreeContraction_joint_summable_of_complete_majorant d.family
    (fun i => (d.length i).symm ▸ d.even i) (jetKernelOneStepUnitPairing s cΓ g.value)
    (jetKernelOneStepUnitVector s cΓ A) (jetKernelOneStepUnitVector s cΓ B) 1
    (by norm_num) hgram.1 hgram.2.1 hgram.2.2 I FU
    (fun _ x => (s ^ 2)⁻¹ * jetPositionWeight κ s x) pin hfull α x hx
    (mul_pos (inv_pos.mpr (sq_pos_of_pos hs)) (Real.exp_pos _))
  have hseries : Summable (fun t : (i : Fin (r + 1)) → I i =>
      jetKernelOneStepNormalizedContraction d.family (jetKernelOneStepUnitPairing s cΓ g.value)
        (jetKernelOneStepMaskedInput d.family d.mask (fun i => KU i (t i))) α x) :=
    hjoint.of_norm.prod.mul_left (jetKernelOneStepDatumNormalization d.family)
  have hmask : jetKernelOneStepMaskedInput d.family d.mask
      (fun i => ((JetKernel.tsum (K i)).rescaleJets s).smul 1) =
        fun i β y => ∑' t, FU i t β y := by
    funext i β y
    dsimp [jetKernelOneStepMaskedInput, FU, KU]
    split_ifs
    · simp only [JetKernel.smul, one_mul, JetKernel.rescaleJets, JetKernel.tsum, tsum_mul_left]
    · simp
  have hunit : jetKernelOneStepNormalizedContraction d.family
      (jetKernelOneStepUnitPairing s cΓ g.value)
      (jetKernelOneStepMaskedInput d.family d.mask
        (fun i => ((JetKernel.tsum (K i)).rescaleJets s).smul 1)) α x =
      ∑' t : (i : Fin (r + 1)) → I i,
        jetKernelOneStepNormalizedContraction d.family (jetKernelOneStepUnitPairing s cΓ g.value)
          (jetKernelOneStepMaskedInput d.family d.mask (fun i => KU i (t i))) α x := by
    unfold jetKernelOneStepNormalizedContraction
    rw [hmask, hraw, tsum_mul_left]
    rfl
  rw [jetKernelOneStep_masked_scaled_unit_transport d.family
    (fun i => (d.length i).symm ▸ d.even i) d.mask
    (fun i => JetKernel.tsum (K i)) (fun _ => 1) g.value s cΓ hs] at hunit
  simp_rw [KU, jetKernelOneStep_masked_scaled_unit_transport d.family
    (fun i => (d.length i).symm ▸ d.even i) d.mask _ (fun _ => 1) g.value s cΓ hs] at hunit
  simp only [Finset.prod_const_one, one_mul] at hunit
  rw [tsum_mul_left] at hunit
  have hc : (((cΓ * s : ℝ) : ℂ)⁻¹) ^ d.pairs * (s : ℂ) ^ jetWordOrder α ≠ 0 := by
    apply mul_ne_zero
    · apply pow_ne_zero
      exact inv_ne_zero (by exact_mod_cast (mul_pos hcΓ hs).ne')
    · exact pow_ne_zero _ (by exact_mod_cast hs.ne')
  simp_rw [KU, jetKernelOneStep_masked_scaled_unit_transport d.family
    (fun i => (d.length i).symm ▸ d.even i) d.mask _ (fun _ => 1) g.value s cΓ hs] at hseries
  simp only [Finset.prod_const_one, one_mul] at hseries
  exact ⟨(summable_mul_left_iff hc).mp hseries, mul_left_cancel₀ hc hunit⟩

end TiltedIsing.Impl.RG

/-!
## Generated verbatim helper statements

### `jetKernelTreePhysical_normalizedContraction_tsum_pinned`

```lean
theorem jetKernelTreePhysical_normalizedContraction_tsum_pinned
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
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
    (hx : x ⟨0, by have hn := d.nonconstant; change 2 ≤ d.external at hn; omega⟩ = 0) :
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
