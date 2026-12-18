-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepCoordinates
public import TiltedIsing.Impl.RG.RenormalizedTreeWickConvolution
import Mathlib.Tactic

/-!
# Positive spatial sums in complete occurrence coordinates

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. These identities concern
the actual BBF majorant, including all internal labels. Absolute
summability is retained when the external and internal sums are separated.
-/

public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG

/-- The positive kernel majorant on a complete configuration. The
external weight and the covariance use precisely the retained and
contracted occurrences, respectively. -/
@[expose] noncomputable def jetKernelOneStepCompleteMajorant
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (R : ℝ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (y : Fin (q + q + n) → L × X) : ℝ :=
  weight (fun i => (y (Fin.natAdd (q + q) i)).1)
    (fun i => (y (Fin.natAdd (q + q) i)).2) *
    ‖jetKernelOneStepInputProduct a K y‖ *
    jetKernelOneStepWickMajorant a
      (jetKernelOneStepCovariance g (fun i => y (Fin.castAdd n i))) R

/-- Complete and split positive integrands agree pointwise, without
altering any labels, occurrences or covariance entries. -/
theorem jetKernelOneStepCompleteMajorant_occurrences
    {L X : Type*} {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (R : ℝ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (α : Fin n → L) (x : Fin n → X) (z : Fin (q + q) → L × X) :
    jetKernelOneStepCompleteMajorant a g K R weight
      (jetKernelOneStepOccurrences z α x) =
      weight α x * jetKernelOneStepKernelMajorant a g K R α x z := by
  simp only [jetKernelOneStepCompleteMajorant, jetKernelOneStepOccurrences,
    Fin.append_left, Fin.append_right, jetKernelOneStepKernelMajorant, mul_assoc]

/-- The complete positive sum is over ALL labelled
occurrences with one retained position pinned. Under absolute summability
it equals the external-label, external-position and internal-occurrence
sum used by the actual signed-kernel norm comparison. Summability of
every internal fiber and the weighted outer sum is part of the conclusion. -/
theorem jetKernelOneStep_complete_majorant_external_sum
    {L X : Type*} [Zero X] {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ) (R : ℝ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ) (pin : Fin n)
    (hs : Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g K R weight y.val)) :
    (∀ α (x : {x : Fin n → X // x pin = 0}), Summable (fun z =>
      weight α x.val * jetKernelOneStepKernelMajorant a g K R α x.val z)) ∧
    Summable (fun α => ∑' x : {x : Fin n → X // x pin = 0}, ∑' z,
      weight α x.val * jetKernelOneStepKernelMajorant a g K R α x.val z) ∧
    (∑' y : {y : Fin (q + q + n) → L × X //
        (y (Fin.natAdd (q + q) pin)).2 = 0},
      jetKernelOneStepCompleteMajorant a g K R weight y.val) =
      ∑' α, ∑' x : {x : Fin n → X // x pin = 0}, ∑' z,
        weight α x.val * jetKernelOneStepKernelMajorant a g K R α x.val z := by
  let F := fun y : (Fin n → L) × {x : Fin n → X // x pin = 0} ×
      (Fin (q + q) → L × X) =>
    weight y.1 y.2.1.val * jetKernelOneStepKernelMajorant a g K R y.1 y.2.1.val y.2.2
  have hsplit : Summable F := by
    have h := (jetKernelOneStepExternalEquiv (L := L) (X := X) (q := q) pin).summable_iff.mpr hs
    simpa only [Function.comp_def, jetKernelOneStepExternalEquiv, Equiv.coe_fn_mk,
      jetKernelOneStepCompleteMajorant_occurrences, F] using h
  refine ⟨fun α x => (hsplit.prod_factor α).prod_factor x, ?_, ?_⟩
  · have h := hsplit.prod
    simpa only [F, fun α => (hsplit.prod_factor α).tsum_prod] using h
  · rw [← (jetKernelOneStepExternalEquiv (L := L) (X := X) (q := q) pin).tsum_eq]
    simp only [jetKernelOneStepExternalEquiv, Equiv.coe_fn_mk,
      jetKernelOneStepCompleteMajorant_occurrences]
    change (∑' y, F y) = _
    rw [hsplit.tsum_prod]
    apply tsum_congr
    intro α
    exact (hsplit.prod_factor α).tsum_prod

/-- Independent nonnegative summable child configurations, with a
different configuration type allowed at every vertex. -/
theorem jetKernelOneStep_fintype_product_rows
    {V : Type*} [Fintype V] {Y : V → Type*}
    (A : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i) :
    Summable (fun y : (i : V) → Y i => ∏ i, A i (y i)) ∧
      (∑' y : (i : V) → Y i, ∏ i, A i (y i)) ≤ ∏ i, N i := by
  have hfinite (S : Finset ((i : V) → Y i)) :
      (∑ y ∈ S, ∏ i, A i (y i)) ≤ ∏ i, N i := by
    let box : (i : V) → Finset (Y i) := fun i => S.image (fun y => y i)
    calc
      _ ≤ ∑ y ∈ Fintype.piFinset box, ∏ i, A i (y i) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro y hy
          simp only [Fintype.mem_piFinset]
          intro i
          exact Finset.mem_image_of_mem (fun y => y i) hy
        · intro y _ _
          exact Finset.prod_nonneg (fun i _ => hA i (y i))
      _ = ∏ i, ∑ y ∈ box i, A i y := (Finset.prod_univ_sum box A).symm
      _ ≤ ∏ i, N i := by
        apply Finset.prod_le_prod₀
          (fun i _ => Finset.sum_nonneg (fun y _ => hA i y))
        intro i _
        exact ((hs i).sum_le_tsum (box i) (fun y _ => hA i y)).trans (hN i)
  exact ⟨summable_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hA i (y i))) hfinite,
    Real.tsum_le_of_sum_le (fun y => Finset.prod_nonneg (fun i _ => hA i (y i))) hfinite⟩

/-- Absolute Fubini for a nonnegative integrand dominated by a
summable mass times uniformly summable spatial rows. -/
theorem jetKernelOneStep_positive_fiber_sum
    {U Z : Type*} (A : U → ℝ) (N : ℝ)
    (hA : ∀ y, 0 ≤ A y) (hAs : Summable A) (hN : (∑' y, A y) ≤ N)
    (P : U → Z → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hP : ∀ y, Summable (P y)) (hbP : ∀ y, ∑' z, P y z ≤ B)
    (F : U × Z → ℝ) (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y z, F (y, z) ≤ D * A y * P y z) :
    Summable F ∧ (∑' z, F z) ≤ D * N * B := by
  have hs (y : U) : Summable (fun x => F (y, x)) :=
    ((hP y).mul_left (D * A y)).of_nonneg_of_le
      (fun x => hn (y, x)) (hF y)
  have hb (y : U) :
      (∑' x, F (y, x)) ≤ (D * B) * A y := by
    calc
      _ ≤ ∑' x, D * (A y) * P y x :=
        (hs y).tsum_le_tsum (hF y) ((hP y).mul_left _)
      _ = D * (A y) * ∑' x, P y x := tsum_mul_left
      _ ≤ D * (A y) * B :=
        mul_le_mul_of_nonneg_left (hbP y)
          (mul_nonneg hD (hA y))
      _ = _ := by ac_rfl
  have hm := hAs.mul_left (D * B)
  have ho := hm.of_nonneg_of_le (fun y => tsum_nonneg (fun x => hn (y, x))) hb
  have htotal := (summable_prod_of_nonneg hn).mpr ⟨hs, ho⟩
  refine ⟨htotal, ?_⟩
  rw [htotal.tsum_prod]
  calc
    _ ≤ ∑' y, (D * B) * A y := ho.tsum_le_tsum hb hm
    _ = (D * B) * ∑' y : U, A y := tsum_mul_left
    _ ≤ (D * B) * N := mul_le_mul_of_nonneg_left hN (mul_nonneg hD hB)
    _ = _ := by ac_rfl

/-- Integrate a nonnegative product bound over independent child
configurations and a uniformly summable spatial fiber. -/
theorem jetKernelOneStep_product_spatial_sum
    {V Z : Type*} [Fintype V] {Y : V → Type*}
    (A : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i)
    (P : ((i : V) → Y i) → Z → ℝ) (B D : ℝ) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hP : ∀ y, Summable (P y)) (hbP : ∀ y, ∑' z, P y z ≤ B)
    (F : (((i : V) → Y i) × Z) → ℝ) (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y z, F (y, z) ≤ D * (∏ i, A i (y i)) * P y z) :
    Summable F ∧ (∑' z, F z) ≤ D * (∏ i, N i) * B := by
  have hp := jetKernelOneStep_fintype_product_rows A N hA hAs hN
  exact jetKernelOneStep_positive_fiber_sum (U := (i : V) → Y i) (Z := Z)
    (fun y : (i : V) → Y i => ∏ i, A i (y i)) (∏ i, N i)
    (fun y => Finset.prod_nonneg (fun i _ => hA i _)) hp.1 hp.2
    P B D hB hD hP hbP F hn hF

/-- `G` is the actual connected Wick graph, rooted at
an occurrence's input. `A` contains weighted absolute child kernels in
relative coordinates; its row sums are the input masses `N`. The rows
may depend on every child label and relative position. Their summability
and bound are uniform in this dependence. `hF` is a pointwise product
bound, supplied by weight gluing and the whole-determinant Gram bound;
it is not an integrated contraction estimate. The conclusion is absolute
summability of the complete spatial integrand and its product bound. -/
theorem jetKernelOneStep_graph_spatial_sum
    {X : Type*} [AddCommGroup X] {V : Type*} [Fintype V] {Y : V → Type*}
    (G : SimpleGraph (V)) (hc : G.Connected) (root : V)
    (A : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i))
    (hN : ∀ i, ∑' y, A i y ≤ N i)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (B : {i : V // i ≠ root} → ℝ) (hBn : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x)
    (hrs : ∀ y i, Summable (row y i))
    (hB : ∀ y i, ∑' x, row y i x ≤ B i)
    (D : ℝ) (hD : 0 ≤ D)
    (F : (((i : V) → Y i) × {x : V → X // x root = 0}) → ℝ)
    (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y x, F (y, x) ≤ D * (∏ i, A i (y i)) *
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) :
    Summable F ∧ (∑' z, F z) ≤ D * (∏ i, N i) * ∏ i, B i := by
  exact jetKernelOneStep_product_spatial_sum (Z := {x : V → X // x root = 0}) A N hA hAs hN
    (fun (y : (i : V) → Y i) (x : {x : V → X // x root = 0}) => ∏ i, row y i
      (x.val i.val - x.val (renormalizedAnchorParent G hc root i)))
    (∏ i, B i) D (Finset.prod_nonneg (fun i _ => hBn i)) hD
    (fun y => (renormalizedGraphAnchor_product_summable G hc root
      (row y) B (hrow y) (hrs y) (hB y)).1)
    (fun y => (renormalizedGraphAnchor_product_summable G hc root
      (row y) B (hrow y) (hrs y) (hB y)).2) F hn hF

end TiltedIsing.Impl.RG
