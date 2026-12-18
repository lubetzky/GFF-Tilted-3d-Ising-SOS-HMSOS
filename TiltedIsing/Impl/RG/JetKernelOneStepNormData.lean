-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepDatumSpatial
public import TiltedIsing.Impl.RG.JetKernelOneStepCountedNorm
import Mathlib.Tactic

/-!
# Dimensionless primitive data for the abstract one-step norm

The pairing has been divided by its Gram constant,
and each derivative label has been divided by its shell power. This
record contains actual kernels, actual Gaussian occurrence words, a
Gram representation, individual spatial rows and pointwise weight
gluing. It contains no bound on a contracted kernel.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

attribute [local instance] classicalFinDecidableEq

/-- A rescaled selected contraction with primitive (G1), (G2), (W1)–(W2)
data. `mass` is the dimensionless input degree mass. Factorials are kept
in the input mass because complete ordered kernels carry `1/f!`.
The external degree and black/white balance are part of the datum. -/
structure JetKernelOneStepNormData (L X H : Type*) [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s : ℕ} [Nonempty (Fin s)] (f e : Fin s → ℕ) (mass : Fin s → ℝ) (lam : ℝ) where
  q : ℕ
  n : ℕ
  retained_degree : n = ∑ i, e i
  datum : GaussianOccurrenceFamily (Fin s) (q + q + n)
  lengths : ∀ i, (datum.words i).length = f i
  even : ∀ i, Even (datum.words i).length
  capacity : ∀ v, Nat.card {j : Fin q ⊕ Fin q //
    Sum.elim datum.blackVertex datum.whiteVertex j = v} = f v - e v
  covariance : (L × X) → (L × X) → ℂ
  left : L × X → H
  right : L × X → H
  gram : ∀ l m, covariance l m = ⟪left l, right m⟫_ℂ
  left_bound : ∀ l, ‖left l‖ ≤ 1
  right_bound : ∀ m, ‖right m‖ ≤ 1
  kernel : (i : Fin s) → (Fin (datum.words i).length → L) →
    (Fin (datum.words i).length → X) → ℂ
  translate : ∀ i α x t, ‖kernel i α (fun j => x j + t)‖ = ‖kernel i α x‖
  weight : (Fin n → L) → (Fin n → X) → ℝ
  weight_nonneg : ∀ α x, 0 ≤ weight α x
  pin : Fin n
  root : Fin s
  pivot : (i : Fin s) → Fin (datum.words i).length
  pin_eq : (datum.words root).get (pivot root) = Fin.natAdd (q + q) pin
  childWeight : (i : Fin s) → {y : Fin (datum.words i).length → L × X //
    (y (pivot i)).2 = 0} → ℝ
  childWeight_nonneg : ∀ i y, 0 ≤ childWeight i y
  input_summable : ∀ i, Summable (fun y => childWeight i y *
    ‖kernel i (fun j => (y.val j).1) (fun j => (y.val j).2)‖)
  input_bound : ∀ i, (∑' y, childWeight i y *
    ‖kernel i (fun j => (y.val j).1) (fun j => (y.val j).2)‖) ≤
      (f i).factorial * mass i
  row : JetKernelOneStepWickHistories datum.blackVertex datum.whiteVertex →
    JetKernelOneStepRelativeConfigurations (L := L) (X := X) datum pivot → {i : Fin s // i ≠ root} → X → ℝ
  row_nonneg : ∀ h y i x, 0 ≤ row h y i x
  row_summable : ∀ h y i, Summable (row h y i)
  row_bound : ∀ h y i, ∑' x, row h y i x ≤ lam
  lineWeight : JetKernelOneStepWickHistories datum.blackVertex datum.whiteVertex →
    JetKernelOneStepRelativeConfigurations (L := L) (X := X) datum pivot →
    {x : Fin s → X // x root = 0} → ℝ
  weight_gluing : ∀ h y (x : {x : Fin s → X // x root = 0}),
    let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) datum root pivot).symm (y,x)).val
    weight (fun i => (z (Fin.natAdd (q + q) i)).1)
      (fun i => (z (Fin.natAdd (q + q) i)).2) ≤
      (∏ i, childWeight i (y i)) * lineWeight h y x
  row_identity : ∀ h y (x : {x : Fin s → X // x root = 0}),
    let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) datum root pivot).symm (y,x)).val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
      (fun e => e.val.2) h.1.val
    ‖contractionCovarianceProduct
      (jetKernelOneStepCovariance covariance (fun i => z (Fin.castAdd n i))) h.2.val‖ *
      lineWeight h y x =
    ∏ i, row h y i (x.val i.val - x.val (renormalizedAnchorParent G
      (wickSpanningTrees_isTree h.1.property).connected root i))

variable {L X H : Type*} [AddCommGroup X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {s : ℕ} [Nonempty (Fin s)] {f e : Fin s → ℕ} {mass : Fin s → ℝ} {lam : ℝ}

/-- (W1)–(W2), multiplied by the actual covariance product. The
separate `row_identity` is an exact occurrence/parent-coordinate identity;
no pointwise contraction estimate is assumed in the datum record. -/
theorem JetKernelOneStepNormData.gluing
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (h : JetKernelOneStepWickHistories D.datum.blackVertex D.datum.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := L) (X := X) D.datum D.pivot)
    (x : {x : Fin s → X // x D.root = 0}) :
    let z := ((jetKernelOneStepSpatialEquiv (L := L) (X := X) D.datum D.root D.pivot).symm (y,x)).val
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
      (fun e => e.val.2) h.1.val
    D.weight (fun i => (z (Fin.natAdd (D.q + D.q) i)).1)
        (fun i => (z (Fin.natAdd (D.q + D.q) i)).2) *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance D.covariance (fun i => z (Fin.castAdd D.n i))) h.2.val‖ ≤
    (∏ i, D.childWeight i (y i)) * ∏ i, D.row h y i
      (x.val i.val - x.val (renormalizedAnchorParent G
        (wickSpanningTrees_isTree h.1.property).connected D.root i)) := by
  dsimp only
  apply (mul_le_mul_of_nonneg_right (D.weight_gluing h y x) (_root_.norm_nonneg _)).trans_eq
  rw [mul_assoc, mul_comm (D.lineWeight h y x), D.row_identity]

/-- The actual signed, factorial-normalized datum mass. The leading
four, retained-field factor and contracted-field factor are the
engineering, normalization-ratio and Gram rescalings. -/
@[expose] noncomputable def JetKernelOneStepNormData.norm
    (D : JetKernelOneStepNormData L X H f e mass lam) (a τ : ℝ) : ℝ :=
  jetKernelOneStepDatumNorm D.datum D.covariance D.kernel D.weight D.pin
    (4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i))

/-- A datum mass is nonnegative, including when some field cost is zero. -/
theorem JetKernelOneStepNormData.norm_nonneg
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) : 0 ≤ D.norm a τ := by
  unfold JetKernelOneStepNormData.norm jetKernelOneStepDatumNorm
  apply tsum_nonneg
  intro u
  exact mul_nonneg (mul_nonneg (by positivity) (D.weight_nonneg _ _))
    (div_nonneg (_root_.norm_nonneg _) (Nat.cast_nonneg _))

/-- This is the actual signed datum estimate from the
primitive record, with no positive-integral or signed-output bound as a
premise. The assignment count is the actual contracted complement count;
all infinite spatial sums are justified before applying the finite
counting reserve. `a,τ,lam` are dimensionless retained, Gram and tree
costs. No smallness assumption is needed for a single datum. -/
theorem JetKernelOneStepNormData.norm_le
    (D : JetKernelOneStepNormData L X H f e mass lam)
    (a τ : ℝ) (ha : 0 ≤ a) (hτ : 0 ≤ τ) (hlam : 0 ≤ lam) :
    D.norm a τ ≤
      (4 * lam ^ (s - 1) / (s.factorial : ℝ)) *
        (Nat.card (JetKernelOneStepAssignedWickTrees (fun i => f i - e i)) : ℝ) *
        (∏ i, a ^ (e i) * τ ^ (f i - e i)) * ∏ i, mass i := by
  have hsp := jetKernelOneStep_complete_spatial_bound D.datum D.covariance D.kernel
    D.translate 1 (by norm_num) D.weight D.weight_nonneg D.pin D.root D.pivot D.pin_eq
    D.childWeight (fun i => (f i).factorial * mass i) D.childWeight_nonneg
    D.input_summable D.input_bound D.row lam hlam D.row_nonneg D.row_summable D.row_bound D.gluing
  have hnorm := jetKernelOneStep_datum_norm_le_complete D.datum D.even D.covariance
    D.left D.right 1 (by norm_num) D.gram D.left_bound D.right_bound D.kernel
    D.weight D.weight_nonneg D.pin
    (4 / (s.factorial : ℝ) * ∏ i, a ^ (e i) * τ ^ (f i - e i)) (by positivity) hsp.1
  apply hnorm.2.trans
  apply (mul_le_mul_of_nonneg_left hsp.2 (by positivity)).trans_eq
  simp only [one_pow, one_mul, D.capacity, D.lengths, Finset.prod_mul_distrib]
  have hfac : (∏ i, ((f i).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => by positivity)
  field_simp
  <;> ring

end TiltedIsing.Impl.RG
