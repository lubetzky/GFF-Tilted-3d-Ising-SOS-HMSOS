-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgPhysicalSourceLocalizedMask
import Mathlib.Tactic

/-! # Recombining both marked bilinear orderings in the signed contraction -/

public section

namespace TiltedIsing.Impl.RG

open scoped BigOperators Classical

/-- Mixed-color marked input with its position readout put at the source
and subtracted at each fixed jet label. The ordinary slots are unchanged
when this word is inserted at the marked slot (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]). -/
@[expose] noncomputable def sourceRGRawMixedBilinearWord
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (l : Fin (d.family.words root).length → JetLeg)
    (y : Fin (d.family.words root).length → ℤ × ℤ) : ℂ :=
  let K := sourceRGRawMaskedInput d.family d.mask U
  if (((l (b 0)).1.val % 2 = 0) ≠ ((l (b 1)).1.val % 2 = 0)) ∧ d.mask root l then
    K root l y - (if y = 0 then ∑' z, K root l z else 0)
  else 0

/-- At a fixed set of retained fields, summability of the two internal
assignment sums permits addition in the marked slot of the normalized
alternating contraction. The ordinary slots keep their original factors. -/
theorem jetKernelOneStepAlternatingContraction_update_add_of_summable
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (i : Fin s)
    (U V : (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
    (α : Fin n → L) (x : Fin n → X) :
    let term (W : (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ)
        (π : Equiv.Perm (Fin n)) (z : Fin (q + q) → L × X) :=
      jetKernelOneStepInputProduct a (Function.update K i W)
        (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
      renormalizedVertexCumulant a (jetKernelOneStepCovariance g z)
    (∀ π, Summable (term U π)) → (∀ π, Summable (term V π)) →
    jetKernelOneStepAlternatingContraction a g (Function.update K i (U + V)) α x =
      jetKernelOneStepAlternatingContraction a g (Function.update K i U) α x +
        jetKernelOneStepAlternatingContraction a g (Function.update K i V) α x := by
  intro term hU hV
  have hadd (y : Fin (q + q + n) → L × X) :
      jetKernelOneStepInputProduct a (Function.update K i (U + V)) y =
        jetKernelOneStepInputProduct a (Function.update K i U) y +
          jetKernelOneStepInputProduct a (Function.update K i V) y := by
    have hprod (W : (Fin (a.words i).length → L) → (Fin (a.words i).length → X) → ℂ) :
        jetKernelOneStepInputProduct a (Function.update K i W) y =
          W (fun j => (y ((a.words i).get j)).1) (fun j => (y ((a.words i).get j)).2) *
            ∏ k ∈ Finset.univ.erase i,
              K k (fun j => (y ((a.words k).get j)).1) (fun j => (y ((a.words k).get j)).2) := by
      unfold jetKernelOneStepInputProduct
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    simp only [hprod, Pi.add_apply, add_mul]
  have hcontract (π : Equiv.Perm (Fin n)) :
      jetKernelOneStepContraction a g (Function.update K i (U + V)) (α ∘ π) (x ∘ π) =
        jetKernelOneStepContraction a g (Function.update K i U) (α ∘ π) (x ∘ π) +
          jetKernelOneStepContraction a g (Function.update K i V) (α ∘ π) (x ∘ π) := by
    unfold jetKernelOneStepContraction
    simp only [hadd, add_mul]
    exact (hU π).tsum_add (hV π)
  simp only [jetKernelOneStepAlternatingContraction, jetKernelOneStepAlternating,
    jetKernelOneStepNormalizedContraction, hcontract, mul_add, Finset.sum_add_distrib]

set_option backward.isDefEq.respectTransparency false in
/-- The mixed-color marked word with its local jet subtracted contracts to
the sum of the two ordered marked remainders, with the original signs.
Here the two summability inputs concern the signed internal assignments
for each retained ordering (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRawLocalizedBilinear_contraction_split_of_summable
    {p : Fin 2 → ℝ × ℝ} (g : JetKernelOneStepPairingData p) {r : ℕ}
    (d : JetKernelOneStepColorDatum (r + 1)) (root : Fin (r + 1))
    (b : Fin 2 ≃ Fin (d.family.words root).length)
    (U : Fin (r + 1) → SourceRGRawKernel)
    (α : Fin d.external → JetLeg) (x : Fin d.external → ℤ × ℤ) :
    let K := sourceRGRawMaskedInput d.family d.mask U
    let b' := (Equiv.swap 0 1).trans b
    let W := sourceRGRawMixedBilinearWord d root b U
    let term (e : Fin 2 ≃ Fin (d.family.words root).length)
        (π : Equiv.Perm (Fin d.external)) (z : Fin (d.pairs + d.pairs) → JetLeg × (ℤ × ℤ)) :=
      jetKernelOneStepInputProduct d.family (sourceRGRawLocalizedBilinearInput d root e U)
        (jetKernelOneStepOccurrences z (α ∘ π) (x ∘ π)) *
      renormalizedVertexCumulant d.family (jetKernelOneStepCovariance g.value z)
    (∀ π, Summable (term b π)) → (∀ π, Summable (term b' π)) →
    jetKernelOneStepAlternatingContraction d.family g.value (Function.update K root W) α x =
      jetKernelOneStepAlternatingContraction d.family g.value
        (sourceRGRawLocalizedBilinearInput d root b U) α x +
      jetKernelOneStepAlternatingContraction d.family g.value
        (sourceRGRawLocalizedBilinearInput d root b' U) α x := by
  intro K b' W term hb hb'
  let R (e : Fin 2 ≃ Fin (d.family.words root).length) :=
    sourceRGRawLocalizedBilinearInput d root e U root
  have hupdate (e : Fin 2 ≃ Fin (d.family.words root).length) :
      Function.update K root (R e) = sourceRGRawLocalizedBilinearInput d root e U := by
    funext i
    by_cases hi : i = root
    · subst i
      exact Function.update_self root (R e) K
    · rw [Function.update_of_ne hi]
      simp only [K, sourceRGRawLocalizedBilinearInput, Function.update_of_ne hi]
  have hW : R b + R b' = W := by
    funext l y
    exact sourceRGRawLocalizedBilinearInput_root_swap_add d root b U l y
  rw [← hW, ← hupdate b, ← hupdate b']
  apply jetKernelOneStepAlternatingContraction_update_add_of_summable (q := d.pairs) (n := d.external)
  · simpa only [term, hupdate] using hb
  · simpa only [term, hupdate] using hb'

end TiltedIsing.Impl.RG
