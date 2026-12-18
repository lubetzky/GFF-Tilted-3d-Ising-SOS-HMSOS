-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepDatumNorm
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedSpatial
import Mathlib.Tactic

/-!
# Signed datum norm assembly from primitive weighted spatial data

The proof of Theorem 5.17 [`thm:conditional-renormalized-trees`]. The gluing assumption below
is pointwise: an external weight times the actual tree covariance product
is bounded by child weights times individual parent-edge rows. It is the
form of (W1)–(W2) after multiplying by the tree-line covariances. It contains
no determinant, spatial integral, contracted-kernel norm or convergence law.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

noncomputable section

attribute [local instance] classicalFinDecidableEq

/-- The labelled relative configurations of the complete child words. -/
abbrev JetKernelOneStepRelativeConfigurations {L X : Type*} [Zero X]
    {s N : ℕ} (a : GaussianOccurrenceFamily (Fin s) N)
    (pivot : (i : Fin s) → Fin (a.words i).length) :=
  (i : Fin s) → {y : Fin (a.words i).length → L × X // (y (pivot i)).2 = 0}

/-- Transport a complete pinned sum through the two actual spatial
coordinate bijections. The analytic integrand is kept abstract here so
that reducing coordinate maps never unfolds a BBF determinant. -/
theorem jetKernelOneStep_transport_pinned_sum
    {L X : Type*} [AddCommGroup X] {s q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (pin : Fin n) (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (P : (Fin (q + q + n) → L × X) → ℝ)
    (F : JetKernelOneStepRelativeConfigurations a pivot ×
      {x : Fin s → X // x root = 0} → ℝ)
    (heq : ∀ u, P ((jetKernelOneStepSpatialEquiv (L := L) (X := X)
      a root pivot).symm u).val = F u)
    (hs : Summable F) :
    Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0} => P y.val) ∧
    (∑' y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0}, P y.val) = ∑' u, F u := by
  have hh := jetKernelOneStep_spatial_reindex a root pivot
    (fun y => P y.val)
  have hss : Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y ((a.words root).get (pivot root))).2 = 0} => P y.val) :=
    hh.1.mp (by simpa only [heq] using hs)
  have hsum : (∑' y : {y : Fin (q + q + n) → L × X //
      (y ((a.words root).get (pivot root))).2 = 0}, P y.val) = ∑' u, F u := by
    exact hh.2.symm.trans (tsum_congr heq)
  let j : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0} ≃
      {y : Fin (q + q + n) → L × X //
      (y ((a.words root).get (pivot root))).2 = 0} :=
    Equiv.subtypeEquivRight (fun y => by rw [hpin])
  refine ⟨j.summable_iff.mpr hss, ?_⟩
  exact (j.tsum_eq (fun y => P y.val)).trans hsum

private theorem jetKernelOneStep_transport_anchor_sum
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (P : (Fin N → L × X) → ℝ)
    (F : JetKernelOneStepRelativeConfigurations a pivot ×
      {x : Fin s → X // x root = 0} → ℝ)
    (heq : ∀ u, P ((jetKernelOneStepSpatialEquiv (L := L) (X := X)
      a root pivot).symm u).val = F u)
    (hs : Summable F) :
    Summable (fun y : {y : Fin N → L × X //
      (y ((a.words root).get (pivot root))).2 = 0} => P y.val) ∧
    (∑' y : {y : Fin N → L × X // (y ((a.words root).get (pivot root))).2 = 0},
      P y.val) = ∑' u, F u := by
  have hh := jetKernelOneStep_spatial_reindex a root pivot (fun y => P y.val)
  exact ⟨hh.1.mp (by simpa only [heq] using hs), hh.2.symm.trans (tsum_congr heq)⟩

/-- `a` is one actual selected datum. Its anchor is the
chosen pivot of the root child, including when every occurrence is integrated. `hK` is
unit-modulus translation covariance. `W` are nonnegative child weights;
`hAs,hN` are the primitive weighted input masses. `row,hrs,hrB` are
individual weighted tree-line rows and their uniform (G1) bound. `hglue`
is the pointwise (W1)–(W2) gluing inequality, with the actual compatible
history and actual covariance product. The conclusion is convergence
and the complete positive spatial bound, with the actual assignment
count and the whole residual Gram exponent. -/
theorem jetKernelOneStep_complete_spatial_bound_at_anchor
    {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (R : ℝ) (hR : 0 ≤ R)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ) (N : Fin s → ℝ)
    (hW : ∀ i y, 0 ≤ W i y)
    (hAs : ∀ i, Summable (fun y => W i y *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (hN : ∀ i, (∑' y, W i y *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations a pivot → {i : Fin s // i ≠ root} → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : ∀ h y (x : {x : Fin s → X // x root = 0}),
      let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm (y,x)).val
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      weight (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2) *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
      (∏ i, W i (y i)) * ∏ i, row h y i
        (x.val i.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root i))) :
    Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y ((a.words root).get (pivot root))).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g K R weight y.val) ∧
    (∑' y : {y : Fin (q + q + n) → L × X //
      (y ((a.words root).get (pivot root))).2 = 0},
      jetKernelOneStepCompleteMajorant a g K R weight y.val) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        (R ^ (2 * (q - (s - 1))) * (∏ i, N i) * B ^ (s - 1)) := by
  let e := jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot
  let F := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (u : JetKernelOneStepRelativeConfigurations a pivot × {x : Fin s → X // x root = 0}) =>
    let z := (e.symm u).val
    weight (fun i => (z (Fin.natAdd (q + q) i)).1)
      (fun i => (z (Fin.natAdd (q + q) i)).2) *
      ‖jetKernelOneStepInputProduct a K z‖ *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ *
      R ^ (2 * (q - (s - 1)))
  have hF : ∀ h y x,
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      F h (y,x) ≤ R ^ (2 * (q - (s - 1))) *
        (∏ i, W i (y i) * ‖K i (fun j => ((y i).val j).1)
          (fun j => ((y i).val j).2)‖) *
        ∏ i, row h y i (x.val i.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root i)) := by
    intro h y x
    dsimp only [F]
    rw [jetKernelOneStep_inputProduct_relative a root pivot K hK]
    have hh := mul_le_mul_of_nonneg_right (hglue h y x)
      (mul_nonneg (Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (K i
          (fun j => ((y i).val j).1) (fun j => ((y i).val j).2))))
        (pow_nonneg hR (2 * (q - (s - 1)))))
    dsimp only at hh ⊢
    simp only [Finset.prod_mul_distrib]
    convert hh using 1 <;> ring
  have hsp := jetKernelOneStep_counted_spatial_sum (X := X)
    (Y := fun i => {y : Fin (a.words i).length → L × X // (y (pivot i)).2 = 0})
    a.blackVertex a.whiteVertex root
    (fun i y => W i y * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
    N (fun i y => mul_nonneg (hW i y) (norm_nonneg _)) hAs hN
    row B (R ^ (2 * (q - (s - 1)))) hB (pow_nonneg hR _)
    hrow hrs hrB F (fun h u => mul_nonneg
      (mul_nonneg (mul_nonneg (hw _ _) (norm_nonneg _)) (norm_nonneg _))
      (pow_nonneg hR _)) hF
  have heq (u : JetKernelOneStepRelativeConfigurations a pivot ×
      {x : Fin s → X // x root = 0}) :
      jetKernelOneStepCompleteMajorant a g K R weight (e.symm u).val = ∑ h, F h u := by
    unfold jetKernelOneStepCompleteMajorant
    rw [jetKernelOneStep_majorant_eq_history_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    have hc := wickSpanningTrees_card h.1.property
    have hl : h.1.val.toList.length = s - 1 := by
      simp only [Finset.length_toList, Fintype.card_fin] at hc ⊢
      omega
    dsimp only [F]
    simp only [hl]
    ring
  have htransport := jetKernelOneStep_transport_anchor_sum a root pivot
    (jetKernelOneStepCompleteMajorant a g K R weight) (fun u => ∑ h, F h u) heq hsp.1
  exact ⟨htransport.1, htransport.2.trans_le hsp.2⟩

private theorem jetKernelOneStep_anchor_bound_congr
    {L X : Type*} [Zero X] {N : ℕ} {i j : Fin N} (hij : i = j)
    (P : (Fin N → L × X) → ℝ) (B : ℝ)
    (h : Summable (fun y : {y : Fin N → L × X // (y i).2 = 0} => P y.val) ∧
      (∑' y : {y : Fin N → L × X // (y i).2 = 0}, P y.val) ≤ B) :
    Summable (fun y : {y : Fin N → L × X // (y j).2 = 0} => P y.val) ∧
      (∑' y : {y : Fin N → L × X // (y j).2 = 0}, P y.val) ≤ B := by
  subst j
  exact h

/-- `a` is one actual selected datum; `pin` is a retained
occurrence and `root,pivot,hpin` put it at the root child anchor. `hK` is
unit-modulus translation covariance. `W` are nonnegative child weights;
`hAs,hN` are the primitive weighted input masses. `row,hrs,hrB` are
individual weighted tree-line rows and their uniform (G1) bound. `hglue`
is the pointwise (W1)–(W2) gluing inequality, with the actual compatible
history and actual covariance product. The conclusion is convergence
and the complete positive spatial bound, with the actual assignment
count and the whole residual Gram exponent. -/
theorem jetKernelOneStep_complete_spatial_bound
    {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (hK : ∀ i α x t, ‖K i α (fun j => x j + t)‖ = ‖K i α x‖)
    (R : ℝ) (hR : 0 ≤ R)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x) (pin : Fin n)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ) (N : Fin s → ℝ)
    (hW : ∀ i y, 0 ≤ W i y)
    (hAs : ∀ i, Summable (fun y => W i y *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖))
    (hN : ∀ i, (∑' y, W i y *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤ N i)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations a pivot → {i : Fin s // i ≠ root} → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : ∀ h y (x : {x : Fin s → X // x root = 0}),
      let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm (y,x)).val
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      weight (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2) *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
      (∏ i, W i (y i)) * ∏ i, row h y i
        (x.val i.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root i))) :
    Summable (fun y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0} =>
      jetKernelOneStepCompleteMajorant a g K R weight y.val) ∧
    (∑' y : {y : Fin (q + q + n) → L × X //
      (y (Fin.natAdd (q + q) pin)).2 = 0},
      jetKernelOneStepCompleteMajorant a g K R weight y.val) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        (R ^ (2 * (q - (s - 1))) * (∏ i, N i) * B ^ (s - 1)) := by
  have h := jetKernelOneStep_complete_spatial_bound_at_anchor
    a g K hK R hR weight hw root pivot W N hW hAs hN row B hB hrow hrs hrB hglue
  exact jetKernelOneStep_anchor_bound_congr hpin
    (jetKernelOneStepCompleteMajorant a g K R weight) _ h

end

end TiltedIsing.Impl.RG
