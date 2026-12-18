-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

/-! # Reindexing the signed retained-leg subtraction by its output sites -/

public section

namespace TiltedIsing.Impl.RG

/-- Sum all signed contributions with the same retained lattice sites. -/
@[expose] noncomputable def sourceRGRetainedOutputKernel {ι X : Type*}
    (sites : ι → X) (coef : ι → ℂ) (x : X) : ℂ :=
  ∑' i : {i // sites i = x}, coef i

private theorem weighted_summable_mul_test {ι X : Type*} (sites : ι → X) (coef : ι → ℂ)
    (weight : X → ℝ) (hw : ∀ x, 1 ≤ weight x)
    (h : Summable fun i => weight (sites i) * ‖coef i‖)
    (test : X → ℂ) {B : ℝ} (hB : 0 ≤ B) (htest : ∀ x, ‖test x‖ ≤ B) :
    Summable (fun i => coef i * test (sites i)) := by
  apply Summable.of_norm
  refine (h.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) ?_
  intro i
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (htest _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) (hw _)) hB)

private theorem retained_sample_sum {ι X Y : Type*}
    (y : ι → X) (update : ι → Y → X) (a : ι → ℂ) (sample : ι × Y → ℂ)
    (test : X → ℂ) (target : ι → ℂ)
    (ha : Summable fun i => a i * test (y i))
    (hs : Summable fun u => sample u * test (update u.1 u.2))
    (hrow : ∀ i, HasSum (fun t => sample (i,t) * test (update i t))
      (target i - a i * test (y i))) :
    (∑' i, Sum.elim a sample i * test (Sum.elim y (fun u => update u.1 u.2) i)) =
      ∑' i, target i := by
  have hprod : HasSum (fun i => ∑' t, sample (i,t) * test (update i t))
      (∑' u, sample u * test (update u.1 u.2)) :=
    hs.hasSum.prod_fiberwise (fun i => (hrow i).summable.hasSum)
  have htotal := ha.hasSum.add hprod
  have heq (i : ι) : target i =
      a i * test (y i) + (∑' t, sample (i,t) * test (update i t)) := by
    rw [(hrow i).tsum_eq]
    abel
  exact (ha.hasSum.sum hs.hasSum).tsum_eq.trans (htotal.congr_fun heq).tsum_eq.symm

/-- Regrouping an absolutely convergent lattice representative preserves
its action on bounded tests and can only decrease its weighted mass. -/
theorem sourceRGRetainedOutputKernel_assembly_of_summable
    {ι X : Type*} (sites : ι → X) (coef : ι → ℂ) (weight : X → ℝ)
    (hw : ∀ x, 1 ≤ weight x)
    (h : Summable fun i => weight (sites i) * ‖coef i‖) :
    let K := sourceRGRetainedOutputKernel sites coef
    (Summable (fun x => weight x * ‖K x‖) ∧
      (∑' x, weight x * ‖K x‖) ≤ ∑' i, weight (sites i) * ‖coef i‖) ∧
    ∀ (test : X → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
      HasSum (fun x => K x * test x) (∑' i, coef i * test (sites i)) := by
  intro K
  let M (i : ι) := weight (sites i) * ‖coef i‖
  have hw₀ x : 0 ≤ weight x := zero_le_one.trans (hw x)
  have hcoef : Summable (fun i => ‖coef i‖) :=
    h.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => le_mul_of_one_le_left
      (norm_nonneg _) (hw _))
  let F (x : X) := ∑' i : {i // sites i = x}, M i
  have hF := h.hasSum.tsum_fiberwise sites
  change HasSum F (∑' i, M i) at hF
  have hpoint (x : X) : weight x * ‖K x‖ ≤ F x := by
    have hnorm := norm_tsum_le_tsum_norm (hcoef.subtype {i | sites i = x})
    refine (mul_le_mul_of_nonneg_left hnorm (hw₀ x)).trans_eq ?_
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    change weight x * ‖coef i.val‖ = weight (sites i.val) * ‖coef i.val‖
    exact congrArg (fun t => weight t * ‖coef i.val‖) i.property.symm
  have hK := hF.summable.of_nonneg_of_le (fun x => mul_nonneg (hw₀ x) (norm_nonneg _)) hpoint
  refine ⟨⟨hK, (hK.tsum_le_tsum hpoint hF.summable).trans_eq hF.tsum_eq⟩, ?_⟩
  intro test B hB htest
  have hpair := weighted_summable_mul_test sites coef weight hw h test hB htest
  have hf := hpair.hasSum.tsum_fiberwise sites
  refine hf.congr_fun ?_
  intro x
  symm
  change (∑' i : {i // sites i = x}, coef i * test (sites i)) = K x * test x
  rw [show K x * test x = ∑' i : {i // sites i = x}, coef i * test x from
    (tsum_mul_right).symm]
  exact tsum_congr fun i => congrArg (fun x => coef i * test x) i.property

/-- Assemble the two signed contributions to the retained-leg subtraction.
The contracted difference retains the original output index. The sampled
difference replaces it using the sampling index. Their weighted masses
add, with no loss from collecting the fibers (the proof of Lemma 5.30 [`lem:source-endpoints-localization`]; the proof of Proposition 5.31 [`prop:source-flow-bound`]). -/
theorem sourceRGRetainedHistory_outputKernel_of_summable
    {ι X Y : Type*} (y : ι → X) (update : ι → Y → X)
    (a : ι → ℂ) (sample : ι × Y → ℂ) (weight : X → ℝ) (hw : ∀ x, 1 ≤ weight x)
    (ha : Summable fun i => weight (y i) * ‖a i‖)
    (hs : Summable fun u : ι × Y => weight (update u.1 u.2) * ‖sample u‖) :
    let W := sourceRGRetainedOutputKernel (Sum.elim y (fun u => update u.1 u.2))
      (Sum.elim a sample)
    (Summable (fun x => weight x * ‖W x‖) ∧
      (∑' x, weight x * ‖W x‖) ≤ (∑' i, weight (y i) * ‖a i‖) +
        (∑' u : ι × Y, weight (update u.1 u.2) * ‖sample u‖)) ∧
    ∀ (test : X → ℂ) {B : ℝ}, 0 ≤ B → (∀ x, ‖test x‖ ≤ B) →
      ∀ target : ι → ℂ,
        (∀ i, HasSum (fun t => sample (i,t) * test (update i t))
          (target i - a i * test (y i))) →
        HasSum (fun x => W x * test x) (∑' i, target i) := by
  intro W
  let sites : ι ⊕ (ι × Y) → X := Sum.elim y (fun u => update u.1 u.2)
  let coef : ι ⊕ (ι × Y) → ℂ := Sum.elim a sample
  have hmass : HasSum (fun i => weight (sites i) * ‖coef i‖)
      ((∑' i, weight (y i) * ‖a i‖) + ∑' u : ι × Y, weight (update u.1 u.2) * ‖sample u‖) :=
    ha.hasSum.sum hs.hasSum
  obtain ⟨⟨hW, hle⟩, htest⟩ :=
    sourceRGRetainedOutputKernel_assembly_of_summable sites coef weight hw hmass.summable
  refine ⟨⟨hW, hle.trans_eq hmass.tsum_eq⟩, ?_⟩
  intro test B hB ht target hrow
  have hpairA := weighted_summable_mul_test y a weight hw ha test hB ht
  have hpairS := weighted_summable_mul_test (fun u : ι × Y => update u.1 u.2) sample
    weight hw hs test hB ht
  have heq : (∑' i, coef i * test (sites i)) = ∑' i, target i :=
    retained_sample_sum y update a sample test target hpairA hpairS hrow
  exact heq ▸ htest test hB ht

end TiltedIsing.Impl.RG
