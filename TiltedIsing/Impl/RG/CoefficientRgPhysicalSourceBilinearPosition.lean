-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceBilinearAssignment
import Mathlib.Tactic

/-! # Signed position readout of the two marked bilinear orderings -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

set_option backward.isDefEq.respectTransparency false in
/-- For each retained label word, the complete assignment bound supplies
both the internal sums and the absolute summability of the signed ordered
remainder over external positions (the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem JetKernelOneStepColorDatum.localizedBilinearPosition_summable_of_centeredInputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    (α : Fin d.external → JetLeg) :
    let K := sourceRGRawLocalizedBilinearInput d root b U
    let T (l : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ)
        (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct d.family K (jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) z l x) *
        renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)
    (∀ l x, Summable (T l x)) ∧
      Summable (jetKernelOneStepAlternatingContraction
        (q := d.pairs) (n := d.external) d.family g.value K α) := by
  intro K T
  let X := Fin d.external → ℤ × ℤ
  let Z := Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)
  have h := (d.localizedBilinearAssignments_summable_of_centeredInputs
    g G hs₁ root b U pivot hb₀ hU).of_norm
  have hp (l : Fin d.external → JetLeg) : Summable fun v : X × Z => T l v.1 v.2 := by
    let f (v : X × Z) := jetKernelOneStepOccurrences (q := d.pairs) (n := d.external) v.2 l v.1
    have hf : Function.Injective f := by
      intro v w e
      apply Prod.ext
      · funext j
        have hj := congrFun e (Fin.natAdd (d.pairs + d.pairs) j)
        simp only [f, jetKernelOneStepOccurrences, Fin.append_right] at hj
        exact congrArg Prod.snd hj
      · funext j
        simpa only [f, jetKernelOneStepOccurrences, Fin.append_left]
          using congrFun e (Fin.castAdd d.external j)
    have hy := h.comp_injective hf
    refine hy.congr fun v => ?_
    simp only [Function.comp_apply, f, T, jetKernelOneStepOccurrences,
      sourceBlackBlock, sourceWhiteBlock, Function.Embedding.trans_apply,
      Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.append_left]
    rfl
  refine ⟨fun l x => (hp l).prod_factor x, ?_⟩
  have hnormalized (l : Fin d.external → JetLeg) :
      Summable (jetKernelOneStepNormalizedContraction
        (q := d.pairs) (n := d.external) d.family g.value K l) := by
    exact (hp l).prod.mul_left _
  change Summable (fun x : X =>
    (d.external.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin d.external),
      (Equiv.Perm.sign π : ℂ) *
        jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
          d.family g.value K (α ∘ π) (x ∘ π))
  have hsum : Summable (fun x : X => ∑ π : Equiv.Perm (Fin d.external),
      (Equiv.Perm.sign π : ℂ) *
        jetKernelOneStepNormalizedContraction (q := d.pairs) (n := d.external)
          d.family g.value K (α ∘ π) (x ∘ π)) := by
    exact summable_sum fun (π : Equiv.Perm (Fin d.external)) _ =>
      ((hnormalized (α ∘ π)).comp_injective
        (jetOccurrencePermute (A := ℤ × ℤ) π).injective).mul_left (Equiv.Perm.sign π : ℂ)
  exact hsum.mul_left _

set_option backward.isDefEq.respectTransparency false in
/-- The full mixed-color subtraction has a convergent signed position
readout, given by the two ordered remainders. This exchange uses the
centered endpoint bounds at the same shell scale for both orderings. -/
theorem JetKernelOneStepColorDatum.localizedBilinearReadout_split_of_centeredInputs
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    {κ s c₁ cΓ : ℝ} (G : JetKernelTreeShellControl g κ s c₁ cΓ) (hs₁ : s ≤ 1)
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (pivot : (v : Fin (r + 1)) → Fin (d.family.words v).length)
    {b₀ : ℝ} (hb₀ : 0 ≤ b₀) {N : Fin (r + 1) → ℝ}
    (hU : CoefficientRgCenteredColorInputs d root pivot κ s b₀ U N)
    (α : Fin d.external → JetLeg) :
    let K := sourceRGRawMaskedInput d.family d.mask U
    let b' := (Equiv.swap 0 1).trans b
    let W := sourceRGRawMixedBilinearWord d root b U
    let F (e : Fin 2 ≃ Fin (d.family.words root).length) :=
      jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external) d.family g.value
        (sourceRGRawLocalizedBilinearInput d root e U) α
    let H := jetKernelOneStepAlternatingContraction (q := d.pairs) (n := d.external)
      d.family g.value (Function.update K root W) α
    Summable H ∧ (∑' x, H x) = (∑' x, F b x) + ∑' x, F b' x := by
  intro K b' W F H
  have hb := d.localizedBilinearPosition_summable_of_centeredInputs g G hs₁ root b U pivot hb₀ hU α
  have hb' := d.localizedBilinearPosition_summable_of_centeredInputs g G hs₁ root b' U pivot hb₀ hU α
  have hF : H = fun x => F b x + F b' x := by
    funext x
    exact sourceRGRawLocalizedBilinear_contraction_split_of_summable g d root b U α x
      (fun π => hb.1 (α ∘ π) (x ∘ π)) (fun π => hb'.1 (α ∘ π) (x ∘ π))
  rw [hF]
  exact ⟨hb.2.add hb'.2, hb.2.tsum_add hb'.2⟩

end TiltedIsing.Impl.RG
