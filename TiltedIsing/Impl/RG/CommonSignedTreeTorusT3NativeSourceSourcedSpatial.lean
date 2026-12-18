-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedOneStep
public import TiltedIsing.Impl.RG.JetKernelOneStepDatumSpatial
import Mathlib.Tactic

/-! # Spatial summation of the complete majorant for sourced inputs

Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`] ("summed in all fermion positions and
pointwise in the sources"). This module is the unpinned analogue of
`JetKernelOneStepDatumSpatial.lean`. A sourced child kernel is not
translation covariant, so its norm depends on the absolute position of
its anchor. The root child carries sources and is summed over its
relative configuration AND its absolute anchor; every other child is
dominated uniformly in its anchor by a summable function of its relative
configuration. For a source-free (translation covariant) child this
dominating function is its pinned weighted kernel; for a sourced child
it may be taken to be its absolute anchor sum. The tree lines are
summed exactly as in the pinned case.

Contents:
* `sourcedGraphSpatialSum`: the abstract rooted tree summation with
  anchor-dependent child factors;
* `sourcedUnpinEquiv`, `sourcedSpatialEquiv`: complete occurrence
  configurations are relative child configurations, relative child
  anchors with the root anchor at the origin, and one absolute
  translation;
* `sourcedInputProduct_relative`: the input product in these coordinates;
* `sourcedOneStep_complete_spatial_bound`: convergence and the counted
  bound of the complete positive majorant over ALL occurrence
  configurations;
* `sourcedOneStep_datum_norm_le`: the resulting bound of the unpinned
  datum mass `sourcedOneStepDatumNorm`.

Leg-gauge convention: none. Sourced output rows are read at absolute
positions; nothing is pinned or translated, so no leg character is
attached (`sourcedBBFRescaledOutput`). The row-polynomial readout of
sourced outputs uses the same convention.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

noncomputable section

attribute [local instance] classicalFinDecidableEq

/-! ### Abstract tree summation with anchor-dependent children -/

/-- Extension by zero of a nonnegative summable function along `y ↦ (y, 0)`. -/
theorem sourced_extend_zero_summable {Y X : Type*} [Zero X]
    (f : Y → ℝ) (hf : Summable f) :
    Summable (fun p : Y × X => f p.1 * (if p.2 = 0 then 1 else 0)) ∧
      (∑' p : Y × X, f p.1 * (if p.2 = 0 then 1 else 0)) = ∑' y, f y := by
  let ι : Y → Y × X := fun y => (y, 0)
  have hι : Function.Injective ι := fun a b h => congrArg Prod.fst h
  have hsupp : (Function.support
      (fun p : Y × X => f p.1 * (if p.2 = 0 then 1 else 0))) ⊆ Set.range ι := by
    intro p hp
    by_cases h : p.2 = 0
    · exact ⟨p.1, Prod.ext rfl h.symm⟩
    · exact absurd (by simp [h]) hp
  have hcomp : ((fun p : Y × X => f p.1 * (if p.2 = 0 then 1 else 0)) ∘ ι) = f := by
    funext y
    simp [ι]
  refine ⟨?_, ?_⟩
  · have h := (hι.summable_iff (f := fun p : Y × X => f p.1 * (if p.2 = 0 then 1 else 0))
      (fun p hp => by
        by_contra hne
        exact hp (hsupp hne)))
    exact h.mp (by rw [hcomp]; exact hf)
  · have h := hι.tsum_eq hsupp
    rw [← h]
    exact congrArg tsum hcomp

/-- `G` is a connected graph rooted at `root` (the actual
Wick tree in applications). `A i y t` is the weighted child kernel at
relative configuration `y` and absolute anchor `t`. The root factor is
summable jointly in `y` and `t` with sum at most `N root`; every other
factor is dominated, uniformly in its anchor, by a summable `Ahat i` of
sum at most `N i`. `row` are the tree-line rows (they may depend on all
relative configurations), uniformly summable with bounds `B`. `hF` is a
pointwise product bound in which the root anchor is the absolute
translation `t` and every other anchor is `x i + t`. Conclusion:
absolute summability of `F` over every configuration and the product
bound, with no volume factor. -/
theorem sourcedGraphSpatialSum
    {X : Type*} [AddCommGroup X] {V : Type*} [Fintype V] {Y : V → Type*}
    (G : SimpleGraph V) (hc : G.Connected) (root : V)
    (A : (i : V) → Y i → X → ℝ) (hA : ∀ i y t, 0 ≤ A i y t)
    (Ahat : (i : V) → Y i → ℝ) (N : V → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t, A i y t ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ N i)
    (hs0 : Summable (fun p : Y root × X => A root p.1 p.2))
    (hN0 : ∑' p : Y root × X, A root p.1 p.2 ≤ N root)
    (row : ((i : V) → Y i) → {i : V // i ≠ root} → X → ℝ)
    (B : {i : V // i ≠ root} → ℝ) (hBn : ∀ i, 0 ≤ B i)
    (hrow : ∀ y i x, 0 ≤ row y i x)
    (hrs : ∀ y i, Summable (row y i))
    (hB : ∀ y i, ∑' x, row y i x ≤ B i)
    (D : ℝ) (hD : 0 ≤ D)
    (F : (((i : V) → Y i) × {x : V → X // x root = 0}) × X → ℝ)
    (hn : ∀ z, 0 ≤ F z)
    (hF : ∀ y x t, F ((y, x), t) ≤ D * (∏ i, A i (y i) (x.val i + t)) *
      ∏ i, row y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))) :
    Summable F ∧ (∑' z, F z) ≤ D * (∏ i, N i) * ∏ i, B i := by
  -- child factors on `Y i × X`; non-root anchors are forced to vanish
  let A2 : (i : V) → Y i × X → ℝ := fun i p =>
    if i = root then A i p.1 p.2 else Ahat i p.1 * (if p.2 = 0 then 1 else 0)
  have hAhat_nonneg (i : V) (hi : i ≠ root) (y : Y i) : 0 ≤ Ahat i y :=
    (hA i y 0).trans (hdom i hi y 0)
  have hA2 (i : V) (p : Y i × X) : 0 ≤ A2 i p := by
    dsimp only [A2]
    split_ifs with h₁ h₂
    · exact hA i p.1 p.2
    · simpa using hAhat_nonneg i h₁ p.1
    · simp
  have hA2s (i : V) : Summable (A2 i) ∧ ∑' p, A2 i p ≤ N i := by
    by_cases hi : i = root
    · subst hi
      have he : A2 i = fun p : Y i × X => A i p.1 p.2 := by
        funext p
        simp [A2]
      rw [he]
      exact ⟨hs0, hN0⟩
    · have he : A2 i = fun p : Y i × X => Ahat i p.1 * (if p.2 = 0 then 1 else 0) := by
        funext p
        simp [A2, hi]
      rw [he]
      have h := sourced_extend_zero_summable (X := X) (Ahat i) (hAs i hi)
      exact ⟨h.1, h.2.trans_le (hN i hi)⟩
  have hprod := jetKernelOneStep_fintype_product_rows A2 N hA2
    (fun i => (hA2s i).1) (fun i => (hA2s i).2)
  -- the injection of `(y, t)` into independent child slots
  let ι : ((i : V) → Y i) × X → ((i : V) → Y i × X) :=
    fun u i => (u.1 i, if i = root then u.2 else 0)
  have hι : Function.Injective ι := by
    intro u v huv
    have h1 : u.1 = v.1 := funext (fun i => congrArg Prod.fst (congrFun huv i))
    have h2 : u.2 = v.2 := by
      have := congrArg Prod.snd (congrFun huv root)
      simpa [ι] using this
    exact Prod.ext h1 h2
  let A' : ((i : V) → Y i) × X → ℝ := fun u => ∏ i, A2 i (ι u i)
  have hA'n : ∀ u, 0 ≤ A' u := fun u => Finset.prod_nonneg (fun i _ => hA2 i _)
  have hA's : Summable A' := hprod.1.comp_injective hι
  have hA'N : (∑' u, A' u) ≤ ∏ i, N i :=
    (tsum_comp_le_tsum_of_inj hprod.1
      (fun w => Finset.prod_nonneg (fun i _ => hA2 i (w i))) hι).trans hprod.2
  -- the fiber over `(y, t)` is the pinned anchor sum
  let P : ((i : V) → Y i) × X → {x : V → X // x root = 0} → ℝ := fun u x =>
    ∏ i, row u.1 i (x.val i.val - x.val (renormalizedAnchorParent G hc root i))
  have hP (u : ((i : V) → Y i) × X) := renormalizedGraphAnchor_product_summable G hc root
    (row u.1) B (hrow u.1) (hrs u.1) (hB u.1)
  let e : ((((i : V) → Y i) × {x : V → X // x root = 0}) × X) ≃
      ((((i : V) → Y i) × X) × {x : V → X // x root = 0}) :=
    { toFun := fun z => ((z.1.1, z.2), z.1.2)
      invFun := fun z => ((z.1.1, z.2), z.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let F' : (((i : V) → Y i) × X) × {x : V → X // x root = 0} → ℝ := fun z => F (e.symm z)
  have hF' : ∀ u x, F' (u, x) ≤ D * A' u * P u x := by
    intro u x
    refine (hF u.1 x u.2).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ?_ hD) (Finset.prod_nonneg (fun i _ => hrow _ _ _)))
    apply Finset.prod_le_prod₀ (fun i _ => hA i _ _)
    intro i _
    by_cases hi : i = root
    · subst hi
      simp [A2, ι, x.property]
    · simpa [A2, ι, hi] using hdom i hi (u.1 i) (x.val i + u.2)
  have hfib := jetKernelOneStep_positive_fiber_sum A' (∏ i, N i) hA'n hA's hA'N
    P (∏ i, B i) D (Finset.prod_nonneg (fun i _ => hBn i)) hD
    (fun u => (hP u).1) (fun u => (hP u).2) F' (fun z => hn _) hF'
  refine ⟨e.symm.summable_iff.mp hfib.1, ?_⟩
  rw [← e.symm.tsum_eq]
  exact hfib.2

/-! ### Unpinned coordinates -/

/-- A complete configuration is a configuration with a chosen occurrence
at the origin together with the absolute position of that occurrence. -/
@[expose] def sourcedUnpinEquiv {L X : Type*} [AddCommGroup X] {N : ℕ} (p : Fin N) :
    (Fin N → L × X) ≃ {y : Fin N → L × X // (y p).2 = 0} × X where
  toFun y := (⟨fun j => ((y j).1, (y j).2 - (y p).2), sub_self _⟩, (y p).2)
  invFun u := fun j => ((u.1.val j).1, (u.1.val j).2 + u.2)
  left_inv y := by
    funext j
    simp
  right_inv u := by
    rcases u with ⟨⟨y, hy⟩, t⟩
    have hp : (y p).2 + t - t = (y p).2 := add_sub_cancel_right _ _
    refine Prod.ext (Subtype.ext ?_) ?_
    · funext j
      simp [hy]
    · simp [hy]

/-- Relative child configurations, relative anchors (root at the origin)
and one absolute translation enumerate all complete configurations once. -/
@[expose] noncomputable def sourcedSpatialEquiv
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length) :
    (Fin N → L × X) ≃
      (JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot ×
        {x : Fin s → X // x root = 0}) × X :=
  (sourcedUnpinEquiv ((a.words root).get (pivot root))).trans
    (Equiv.prodCongr (jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot)
      (Equiv.refl X))

/-- The occurrence of child `i`, slot `j`, in unpinned coordinates. -/
theorem sourcedSpatialEquiv_symm_apply
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (u : (JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot ×
        {x : Fin s → X // x root = 0}) × X)
    (i : Fin s) (j : Fin (a.words i).length) :
    (sourcedSpatialEquiv (L := L) (X := X) a root pivot).symm u ((a.words i).get j) =
      (((u.1.1 i).val j).1, ((u.1.1 i).val j).2 + (u.1.2.val i + u.2)) := by
  have he : (jetKernelOneStepWordEquiv a (L × X))
      ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm u.1).val =
      ((jetKernelOneStepRelativeEquiv (L := L) (X := X)
        (fun i => (a.words i).length) root pivot).symm u.1).val :=
    (jetKernelOneStepWordEquiv a (L × X)).apply_symm_apply _
  have hij : ((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm u.1).val
      ((a.words i).get j) = (((u.1.1 i).val j).1, ((u.1.1 i).val j).2 + u.1.2.val i) :=
    congrFun (congrFun he i) j
  change ((((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm u.1).val
      ((a.words i).get j)).1,
    (((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm u.1).val
      ((a.words i).get j)).2 + u.2) = _
  rw [hij, add_assoc]

/-- The norm of the complete input product in unpinned coordinates: child
`i` is read at its relative configuration translated by its absolute
anchor `x i + t`. -/
theorem sourcedInputProduct_relative
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (u : (JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot ×
        {x : Fin s → X // x root = 0}) × X) :
    ‖jetKernelOneStepInputProduct a K
      ((sourcedSpatialEquiv (L := L) (X := X) a root pivot).symm u)‖ =
      ∏ i, ‖K i (fun j => ((u.1.1 i).val j).1)
        (fun j => ((u.1.1 i).val j).2 + (u.1.2.val i + u.2))‖ := by
  rw [jetKernelOneStepInputProduct, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [sourcedSpatialEquiv_symm_apply]

/-! ### The complete positive spatial bound for sourced inputs -/

/-- The unpinned analogue of
`jetKernelOneStep_complete_spatial_bound_at_anchor`. No translation
covariance is assumed. `W i y t` is the child weight at relative
configuration `y` and absolute anchor `t`. The ROOT child (a sourced
child in applications) is summed over its relative configuration and its
absolute anchor (`hs0, hN0`: its absolute weighted mass). Every other
child is dominated uniformly in its anchor by `Ahat i` with sum at most
`Nm i` (`hdom, hAs, hN`): for a translation covariant child take its
pinned weighted kernel, for a sourced child its anchor sum. `row` are the
tree-line rows with uniform bound `B`; `hglue` is the pointwise (W1)–(W2)
gluing with the actual history and covariance product, at absolute anchors
`x i + t`. Conclusion: absolute summability of the complete positive
majorant over every occurrence configuration and its counted bound. -/
theorem sourcedOneStep_complete_spatial_bound
    {L X : Type*} [AddCommGroup X] {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (g : (L × X) → (L × X) → ℂ)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (R : ℝ) (hR : 0 ≤ R)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → X → ℝ)
    (hW : ∀ i y t, 0 ≤ W i y t)
    (Ahat : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin s → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t, W i y t *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → L × X //
      (y (pivot root)).2 = 0} × X => W root p.1 p.2 *
        ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → L × X //
      (y (pivot root)).2 = 0} × X, W root p.1 p.2 *
        ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations a pivot → {i : Fin s // i ≠ root} → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : ∀ h y (x : {x : Fin s → X // x root = 0}) (t : X),
      let z := (sourcedSpatialEquiv (L := L) (X := X) a root pivot).symm ((y, x), t)
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      weight (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2) *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
      (∏ i, W i (y i) (x.val i + t)) * ∏ i, row h y i
        (x.val i.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root i))) :
    Summable (fun y : Fin (q + q + n) → L × X =>
      jetKernelOneStepCompleteMajorant a g K R weight y) ∧
    (∑' y : Fin (q + q + n) → L × X,
      jetKernelOneStepCompleteMajorant a g K R weight y) ≤
      (Nat.card (JetKernelOneStepAssignedWickTrees
        (fun v => Nat.card {j : Fin q ⊕ Fin q //
          Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
        (R ^ (2 * (q - (s - 1))) * (∏ i, Nm i) * B ^ (s - 1)) := by
  let e := sourcedSpatialEquiv (L := L) (X := X) a root pivot
  let A : (i : Fin s) → {y : Fin (a.words i).length → L × X // (y (pivot i)).2 = 0} →
      X → ℝ := fun i y t =>
    W i y t * ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖
  have hA : ∀ i y t, 0 ≤ A i y t := fun i y t => mul_nonneg (hW i y t) (norm_nonneg _)
  let F := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (u : (JetKernelOneStepRelativeConfigurations a pivot ×
        {x : Fin s → X // x root = 0}) × X) =>
    let z := e.symm u
    weight (fun i => (z (Fin.natAdd (q + q) i)).1)
      (fun i => (z (Fin.natAdd (q + q) i)).2) *
      ‖jetKernelOneStepInputProduct a K z‖ *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ *
      R ^ (2 * (q - (s - 1)))
  have hFn : ∀ h u, 0 ≤ F h u := fun h u => mul_nonneg
    (mul_nonneg (mul_nonneg (hw _ _) (norm_nonneg _)) (norm_nonneg _)) (pow_nonneg hR _)
  have hF : ∀ h y x t,
      F h ((y, x), t) ≤ R ^ (2 * (q - (s - 1))) * (∏ i, A i (y i) (x.val i + t)) *
        ∏ i, row h y i (x.val i.val - x.val (renormalizedAnchorParent
          (forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
            (fun e => e.val.2) h.1.val)
          (wickSpanningTrees_isTree h.1.property).connected root i)) := by
    intro h y x t
    dsimp only [F]
    rw [sourcedInputProduct_relative a root pivot K ((y, x), t)]
    have hh := mul_le_mul_of_nonneg_right (hglue h y x t)
      (mul_nonneg (Finset.prod_nonneg (s := Finset.univ) (fun i _ => norm_nonneg (K i
          (fun j => ((y i).val j).1) (fun j => ((y i).val j).2 + (x.val i + t)))))
        (pow_nonneg hR (2 * (q - (s - 1)))))
    dsimp only at hh ⊢
    simp only [A, Finset.prod_mul_distrib]
    convert hh using 1 <;> ring
  have hsp (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex) :
      Summable (F h) ∧ (∑' u, F h u) ≤
        R ^ (2 * (q - (s - 1))) * (∏ i, Nm i) * B ^ (s - 1) := by
    have hh := sourcedGraphSpatialSum (X := X)
      (forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1) (fun e => e.val.2) h.1.val)
      (wickSpanningTrees_isTree h.1.property).connected root A hA Ahat Nm hdom hAs hN
      hs0 hN0 (row h) (fun _ => B) (fun _ => hB) (hrow h) (hrs h) (hrB h)
      (R ^ (2 * (q - (s - 1)))) (pow_nonneg hR _) (F h) (hFn h) (hF h)
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin] using hh
  have hNn (i : Fin s) : 0 ≤ Nm i := by
    by_cases hi : i = root
    · subst hi
      exact (tsum_nonneg (fun (p : _ × X) => hA i p.1 p.2)).trans hN0
    · exact (tsum_nonneg (fun y => (hA i y 0).trans (hdom i hi y 0))).trans (hN i hi)
  have hcount := jetKernelOneStep_history_spatial_sum_le_count a.blackVertex a.whiteVertex F
    _ (mul_nonneg (mul_nonneg (pow_nonneg hR _) (Finset.prod_nonneg (fun i _ => hNn i)))
      (pow_nonneg hB _)) (fun h => (hsp h).1) (fun h => (hsp h).2)
  have heq (u : (JetKernelOneStepRelativeConfigurations a pivot ×
      {x : Fin s → X // x root = 0}) × X) :
      jetKernelOneStepCompleteMajorant a g K R weight (e.symm u) = ∑ h, F h u := by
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
  have hs : Summable (fun u => jetKernelOneStepCompleteMajorant a g K R weight (e.symm u)) := by
    simpa only [heq] using hcount.1
  refine ⟨e.symm.summable_iff.mp hs, ?_⟩
  rw [← e.symm.tsum_eq]
  simpa only [heq] using hcount.2

/-- The unpinned datum mass of one selected sourced
output sector is bounded by the input factorials, the counted assignment
carrier, the residual Gram cost, the child masses and the tree-line cost.
All hypotheses are those of `sourcedOneStep_datum_norm_le_complete` (Gram
representation, evenness, nonnegative weight and factor) and of
`sourcedOneStep_complete_spatial_bound` (primitive child masses, rows,
pointwise gluing); no output bound is assumed. -/
theorem sourcedOneStep_datum_norm_le
    {L X H : Type*} [AddCommGroup X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {s q n : ℕ} [Nonempty (Fin s)]
    (a : GaussianOccurrenceFamily (Fin s) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (L × X) → (L × X) → ℂ)
    (U V : L × X → H) (R : ℝ) (hR : 0 ≤ R)
    (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ R) (hV : ∀ m, ‖V m‖ ≤ R)
    (K : (i : Fin s) → (Fin (a.words i).length → L) →
      (Fin (a.words i).length → X) → ℂ)
    (weight : (Fin n → L) → (Fin n → X) → ℝ)
    (hw : ∀ α x, 0 ≤ weight α x)
    (factor : ℝ) (hf : 0 ≤ factor)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (W : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → X → ℝ)
    (hW : ∀ i y t, 0 ≤ W i y t)
    (Ahat : (i : Fin s) → {y : Fin (a.words i).length → L × X //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin s → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t, W i y t *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → L × X //
      (y (pivot root)).2 = 0} × X => W root p.1 p.2 *
        ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → L × X //
      (y (pivot root)).2 = 0} × X, W root p.1 p.2 *
        ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root)
    (row : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex →
      JetKernelOneStepRelativeConfigurations a pivot → {i : Fin s // i ≠ root} → X → ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hrow : ∀ h y i x, 0 ≤ row h y i x)
    (hrs : ∀ h y i, Summable (row h y i))
    (hrB : ∀ h y i, ∑' x, row h y i x ≤ B)
    (hglue : ∀ h y (x : {x : Fin s → X // x root = 0}) (t : X),
      let z := (sourcedSpatialEquiv (L := L) (X := X) a root pivot).symm ((y, x), t)
      let G := forestEdgeSetGraph (fun e : ForestPair (Fin s) => e.val.1)
        (fun e => e.val.2) h.1.val
      weight (fun i => (z (Fin.natAdd (q + q) i)).1)
          (fun i => (z (Fin.natAdd (q + q) i)).2) *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
      (∏ i, W i (y i) (x.val i + t)) * ∏ i, row h y i
        (x.val i.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root i))) :
    sourcedOneStepDatumNorm a g K weight factor ≤
      (factor / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          (R ^ (2 * (q - (s - 1))) * (∏ i, Nm i) * B ^ (s - 1))) := by
  have hsp := sourcedOneStep_complete_spatial_bound a g K R hR weight hw root pivot W hW
    Ahat Nm hdom hAs hN hs0 hN0 row B hB hrow hrs hrB hglue
  have hnorm := sourcedOneStep_datum_norm_le_complete a heven g U V R hR hg hU hV K
    weight hw factor hf hsp.1
  refine hnorm.2.trans (mul_le_mul_of_nonneg_left hsp.2 ?_)
  exact div_nonneg hf (Finset.prod_nonneg (fun i _ => Nat.cast_nonneg _))

end

end TiltedIsing.Impl.RG
