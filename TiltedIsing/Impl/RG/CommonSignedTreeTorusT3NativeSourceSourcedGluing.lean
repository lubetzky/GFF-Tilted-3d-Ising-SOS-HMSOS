-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeSourceSourcedSpatial
public import TiltedIsing.Impl.RG.JetKernelFiniteVolumeBBFDatum
import Mathlib.Tactic

/-! # Sourced weight gluing on the actual selected BBF lines

Lemma 5.36 [`lem:finite-size-source-kernels`]; the proof of Lemma 5.36 [`lem:finite-size-source-kernels`]. The sourced analogue of
`JetKernelFiniteVolumeBBFWeights.lean` and of the gluing part of
`JetKernelFiniteVolumeBBFDatum.lean`. The output weight
`e^{κ√(s·diam(sources ++ retained))}` is glued from the child weights, each
child carrying its own sources, and the weights of the selected Wick-tree
lines, in the unpinned coordinates `sourcedSpatialEquiv`.

Contents:
* `sourcedJetBBF_metric_weight_history`: diameter gluing in any pseudometric
  space, each child cluster enlarged by a finite source set;
* `sourcedJetBBF_scaled_weight_gluing`: the quotient version with the area
  factors `s⁻²` of the output and of each child and `s²` of each line;
* `sourcedSpatialEquiv_symm_eq_translate`, `sourcedJetBBF_covariance_translate`,
  `sourcedJetBBF_historyLineWeight_translate`: translation invariance of the
  covariance product and line weights;
* `sourcedJetBBF_glue`: the pointwise (W1)–(W2) gluing with the actual
  covariance product and the actual parent rows `jetBBFParentRow`, in the form
  consumed by `sourcedOneStep_complete_spatial_bound`.

Leg-gauge convention: none (absolute output rows), as in
`CommonSignedTreeTorusT3NativeSourceSourcedSpatial.lean`.
-/

public section
open Classical
open scoped BigOperators InnerProductSpace
namespace TiltedIsing.Impl.RG

local notation "Q[" Γ "]" => (ℤ × ℤ) ⧸ Γ

/-- Diameter gluing in the original BBF history order, with
each child cluster enlarged by a finite set `E i` (its sources). Any set `Y`
of occurrence positions and sources is admissible. -/
theorem sourcedJetBBF_metric_weight_history {X : Type*} [PseudoMetricSpace X] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (root : Fin (r + 1)) (z : Fin (q + q + n) → X)
    (E : Fin (r + 1) → Set X) (hE : ∀ i, (E i).Finite)
    (Y : Set X) (hY : Y ⊆ Set.range z ∪ ⋃ i, E i)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) :
    Real.exp (κ * Real.sqrt (s * Metric.diam Y)) ≤
      (∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (E i ∪ Set.range (fun j =>
        z ((a.words i).get j)))))) *
        ∏ k : Fin h.1.val.toList.length,
          Real.exp (κ * Real.sqrt (s * dist
            (z (Fin.castAdd n (Fin.castAdd q
              (jetKernelOneStepHistoryBlackEmbedding h.2.val k))))
            (z (Fin.castAdd n (Fin.natAdd q
              (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))))) := by
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.1.1)
    (fun e => e.1.2) h.1.val
  let hc := (wickSpanningTrees_isTree h.1.property).connected
  let I := {v : Fin (r + 1) // v ≠ root}
  let k (v : I) := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
  let b (v : I) := Fin.castAdd n (Fin.castAdd q
    (jetKernelOneStepHistoryBlackEmbedding h.2.val (k v)))
  let w (v : I) := Fin.castAdd n (Fin.natAdd q
    (jetKernelOneStepHistoryWhiteEmbedding h.2.val (k v)))
  have he (v : I) :
      (a.owner (b v) = v.val ∧ a.owner (w v) = renormalizedAnchorParent G hc root v) ∨
      (a.owner (b v) = renormalizedAnchorParent G hc root v ∧ a.owner (w v) = v.val) := by
    exact Sym2.eq_iff.mp (jetKernelOneStep_parent_line_endpoints h.1.val h.1.property
      root a.blackVertex a.whiteVertex h.2 v)
  let cluster (i : Fin (r + 1)) := E i ∪ Set.range (fun j : Fin (a.words i).length =>
    z ((a.words i).get j))
  have hmem (j : Fin (q + q + n)) : z j ∈ cluster (a.owner j) :=
    Or.inr (jetBBF_occurrence_mem_cluster a z j)
  let A (v : I) := if a.owner (b v) = v.val then
    z (w v) else z (b v)
  let B (v : I) := if a.owner (b v) = v.val then
    z (b v) else z (w v)
  have hA (v : I) : A v ∈ cluster (renormalizedAnchorParent G hc root v) := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [A]
      rw [ite_eq_left hb]
      have hm := hmem (w v)
      rw [hw] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [A]
      rw [ite_eq_right hne]
      have hm := hmem (b v)
      rw [hb] at hm
      exact hm
  have hB (v : I) : B v ∈ cluster v.val := by
    rcases he v with ⟨hb, hw⟩ | ⟨hb, hw⟩
    · dsimp only [B]
      rw [ite_eq_left hb]
      have hm := hmem (b v)
      rw [hb] at hm
      exact hm
    · have hne : a.owner (b v) ≠ v.val := by
        rw [hb]
        exact (renormalizedAnchorParent_adj G hc root v).ne.symm
      dsimp only [B]
      rw [ite_eq_right hne]
      have hm := hmem (w v)
      rw [hw] at hm
      exact hm
  have hsub : Y ⊆ ⋃ i, cluster i := by
    intro x hx
    rcases hY hx with ⟨j, rfl⟩ | hx'
    · exact Set.mem_iUnion.mpr ⟨a.owner j, hmem j⟩
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
      exact Set.mem_iUnion.mpr ⟨i, Or.inl hi⟩
  have hd := Metric.diam_mono hsub
    (Set.finite_iUnion (fun i => (hE i).union (Set.finite_range _))).isBounded
  have hm := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd hs)) hκ)
  apply hm.trans
  have ht := jetKernelOneStep_weight_connected_tree G hc root cluster A B hA hB κ s hκ hs
  have hdist (v : I) : dist (A v) (B v) = dist (z (b v)) (z (w v)) := by
    dsimp only [A, B]
    split_ifs
    · exact dist_comm _ _
    · rfl
  simp_rw [hdist] at ht
  apply ht.trans_eq
  dsimp only [cluster]
  congr 1
  exact (Equiv.prod_comp (jetKernelOneStepParentLineIndex h.1.val h.1.property root)
    (fun j => Real.exp (κ * Real.sqrt (s * dist
      (z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val j))))
      (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val j))))))))

/-- Unpinned coordinates are the pinned coordinates translated by the
absolute translation. -/
theorem sourcedSpatialEquiv_symm_eq_translate
    {L X : Type*} [AddCommGroup X] {s N : ℕ}
    (a : GaussianOccurrenceFamily (Fin s) N)
    (root : Fin s) (pivot : (i : Fin s) → Fin (a.words i).length)
    (y : JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot)
    (x : {x : Fin s → X // x root = 0}) (t : X) (j : Fin N) :
    (sourcedSpatialEquiv (L := L) (X := X) a root pivot).symm ((y, x), t) j =
      ((((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm (y, x)).val j).1,
        (((jetKernelOneStepSpatialEquiv (L := L) (X := X) a root pivot).symm (y, x)).val j).2
          + t) := rfl

/-- The selected covariance product is invariant under the absolute
translation. -/
theorem sourcedJetBBF_covariance_translate
    {X : Type*} [AddCommGroup X] {q n : ℕ}
    (g : (JetLeg × X) → (JetLeg × X) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (z : Fin (q + q + n) → JetLeg × X) (t : X) :
    jetKernelOneStepCovariance g (fun i => ((z (Fin.castAdd n i)).1,
        (z (Fin.castAdd n i)).2 + t)) =
      jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i)) := by
  funext i j
  exact ht t _ _

/-- The history line weights are invariant under the absolute translation. -/
theorem sourcedJetBBF_historyLineWeight_translate
    (Γ : AddSubgroup (ℤ × ℤ)) {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (z : Fin (q + q + n) → JetLeg × Q[Γ]) (t : Q[Γ]) :
    finiteVolumeJetBBFHistoryLineWeight Γ a κ s h (fun j => ((z j).1, (z j).2 + t)) =
      finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z := by
  simp only [finiteVolumeJetBBFHistoryLineWeight, add_sub_add_right_eq_sub]

/-- W1–W2 for the sourced output and child weights with
their area factors. `e i` are the sources of child `i`; `eOut` the output
sources, any tuple of child sources (`hOut`). The output weight sees the
output sources and the retained positions; child `i` sees its own sources
and its absolute occurrence positions. Pointwise on the unpinned spatial
bijection; no output estimate is a premise. -/
theorem sourcedJetBBF_scaled_weight_gluing
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    {ι : Type*} [Fintype ι] (eOut : ι → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
    (x : {x : Fin (r + 1) → Q[Γ] // x root = 0}) (t : Q[Γ]) :
    let z := (sourcedSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm ((y, x), t)
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim eOut (fun i => (z (Fin.natAdd (q + q) i)).2)))) ≤
      (∏ i, (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => ((y i).val j).2 + (x.val i + t)))))) *
        finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z := by
  intro z
  let _ := finiteVolumeJetPseudoMetric Γ
  have hY : Set.range (Sum.elim eOut (fun i => (z (Fin.natAdd (q + q) i)).2)) ⊆
      Set.range (fun j => (z j).2) ∪ ⋃ i, Set.range (e i) := by
    rw [Set.Sum.elim_range]
    refine Set.union_subset (hOut.trans Set.subset_union_right) ?_
    rintro _ ⟨i, rfl⟩
    exact Or.inl ⟨_, rfl⟩
  have hh := sourcedJetBBF_metric_weight_history a h root (fun j => (z j).2)
    (fun i => Set.range (e i)) (fun i => Set.finite_range _) _ hY κ s hκ hs.le
  have hchild (i : Fin (r + 1)) :
      quotientTupleDiameter Γ (Sum.elim (e i) (fun j => ((y i).val j).2 + (x.val i + t))) =
        Metric.diam (Set.range (e i) ∪
          Set.range (fun j => (z ((a.words i).get j)).2)) := by
    rw [quotientTupleDiameter_eq_diam, Set.Sum.elim_range]
    congr 2
    funext j
    simp only [z, sourcedSpatialEquiv_symm_apply]
  rw [quotientTupleDiameter_eq_diam]
  simp_rw [hchild]
  apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (sq_nonneg s))).trans_eq
  simp only [finiteVolumeJetBBFHistoryLineWeight, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hs0 : s ^ 2 ≠ 0 := pow_ne_zero _ hs.ne'
  have hc : ((s ^ 2)⁻¹) ^ (r + 1) * (s ^ 2) ^ r = (s ^ 2)⁻¹ := by
    rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ hs0, one_pow, one_mul]
  let W := ∏ i, Real.exp (κ * Real.sqrt (s * Metric.diam (Set.range (e i) ∪
    Set.range (fun j => (z ((a.words i).get j)).2))))
  let L := ∏ k : Fin h.1.val.toList.length,
    finiteVolumeJetBBFLineWeight Γ κ s
      ((z (Fin.castAdd n (Fin.castAdd q (jetKernelOneStepHistoryBlackEmbedding h.2.val k)))).2 -
        (z (Fin.castAdd n (Fin.natAdd q (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)))).2)
  change (s ^ 2)⁻¹ * (W * L) = (((s ^ 2)⁻¹) ^ (r + 1) * W) * ((s ^ 2) ^ r * L)
  linear_combination -W * L * hc

/-- The pointwise (W1)–(W2) gluing multiplied by the actual
selected covariance product, with the actual parent rows. `ht` is the
translation invariance of the covariance. This is exactly the `hglue`
premise of `sourcedOneStep_complete_spatial_bound` for the sourced BBF
weights. -/
theorem sourcedJetBBF_glue
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    {ι : Type*} [Fintype ι] (eOut : ι → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
    (x : {x : Fin (r + 1) → Q[Γ] // x root = 0}) (t : Q[Γ]) :
    let z := (sourcedSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm ((y, x), t)
    let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
      (fun e => e.val.2) h.1.val
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim eOut (fun i => (z (Fin.natAdd (q + q) i)).2)))) *
      ‖contractionCovarianceProduct
        (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.2.val‖ ≤
    (∏ i, (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => ((y i).val j).2 + (x.val i + t)))))) *
      ∏ v, jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot h y v
        (x.val v.val - x.val (renormalizedAnchorParent G
          (wickSpanningTrees_isTree h.1.property).connected root v)) := by
  intro z G
  let z' := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Q[Γ]) a root pivot).symm
    (y, x)).val
  have hz : z = fun j => ((z' j).1, (z' j).2 + t) := rfl
  have hcov : jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i)) =
      jetKernelOneStepCovariance g (fun i => z' (Fin.castAdd n i)) := by
    rw [hz]
    exact sourcedJetBBF_covariance_translate g ht z' t
  have hline : finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z =
      finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z' := by
    rw [hz]
    exact sourcedJetBBF_historyLineWeight_translate Γ a κ s h z' t
  have hrows := finiteVolumeJetBBF_parent_rows_product Γ a g ht κ s root pivot h y x
  have hw := sourcedJetBBF_scaled_weight_gluing Γ a κ s hκ hs root pivot h e eOut hOut y x t
  dsimp only at hrows hw
  rw [hcov]
  calc
    _ ≤ ((∏ i, (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => ((y i).val j).2 + (x.val i + t)))))) *
          finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z) *
        ‖contractionCovarianceProduct
          (jetKernelOneStepCovariance g (fun i => z' (Fin.castAdd n i))) h.2.val‖ :=
      mul_le_mul_of_nonneg_right hw (norm_nonneg _)
    _ = _ := by
      rw [hline, mul_assoc, mul_comm (finiteVolumeJetBBFHistoryLineWeight Γ a κ s h z'),
        hrows]

/-- The sourced analogue of `JetKernelOneStepNormData.norm_le`
for the quotient BBF weights. Data: one actual selected datum `a` with even
words; a unit Gram representation of a translation invariant covariance `g`
with line row bound `hgl` (G1); child sources `e`, output sources `eOut`
(any tuple of child sources); kernels `K`. The ROOT child (a sourced child)
has absolute weighted mass at most `Nm root` (`hs0, hN0`, summed over its
relative configuration and its absolute anchor); every other child is
dominated uniformly in its anchor by `Ahat i` of sum at most `Nm i`.
Conclusion: the unpinned datum mass with output weight
`s⁻² e^{κ√(s·diam(eOut ++ retained))}` is at most the input factorials,
the counted assignment carrier, `∏ Nm` and `lam ^ r`. -/
theorem sourcedJetBBF_datum_norm_le
    (Γ : AddSubgroup (ℤ × ℤ)) [Fintype Q[Γ]] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (heven : ∀ i, Even (a.words i).length)
    (g : (JetLeg × Q[Γ]) → (JetLeg × Q[Γ]) → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Q[Γ] → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ 1) (hV : ∀ m, ‖V m‖ ≤ 1)
    (κ s lam : ℝ) (hκ : 0 ≤ κ) (hs : 0 < s) (hlam : 0 ≤ lam)
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      finiteVolumeJetBBFLineWeight Γ κ s x) ≤ lam / s ^ 2)
    {m : Fin (r + 1) → ℕ} (e : (i : Fin (r + 1)) → Fin (m i) → Q[Γ])
    {ι : Type*} [Fintype ι] (eOut : ι → Q[Γ])
    (hOut : Set.range eOut ⊆ ⋃ i, Set.range (e i))
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Q[Γ]) → ℂ)
    (factor : ℝ) (hf : 0 ≤ factor)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (Ahat : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × Q[Γ] //
      (y (pivot i)).2 = 0} → ℝ) (Nm : Fin (r + 1) → ℝ)
    (hdom : ∀ i, i ≠ root → ∀ y t,
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e i) (fun j => (y.val j).2 + t)))) *
      ‖K i (fun j => (y.val j).1) (fun j => (y.val j).2 + t)‖ ≤ Ahat i y)
    (hAs : ∀ i, i ≠ root → Summable (Ahat i))
    (hN : ∀ i, i ≠ root → ∑' y, Ahat i y ≤ Nm i)
    (hs0 : Summable (fun p : {y : Fin (a.words root).length → JetLeg × Q[Γ] //
      (y (pivot root)).2 = 0} × Q[Γ] =>
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖))
    (hN0 : ∑' p : {y : Fin (a.words root).length → JetLeg × Q[Γ] //
      (y (pivot root)).2 = 0} × Q[Γ],
      (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim (e root) (fun j => (p.1.val j).2 + p.2)))) *
      ‖K root (fun j => (p.1.val j).1) (fun j => (p.1.val j).2 + p.2)‖ ≤ Nm root) :
    sourcedOneStepDatumNorm a g K
      (fun _ xs => (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
        (Sum.elim eOut xs)))) factor ≤
      (factor / ∏ i, ((a.words i).length.factorial : ℝ)) *
        ((Nat.card (JetKernelOneStepAssignedWickTrees
          (fun v => Nat.card {j : Fin q ⊕ Fin q //
            Sum.elim a.blackVertex a.whiteVertex j = v})) : ℝ) *
          ((∏ i, Nm i) * lam ^ r)) := by
  let W : (i : Fin (r + 1)) → {y : Fin (a.words i).length → JetLeg × Q[Γ] //
      (y (pivot i)).2 = 0} → Q[Γ] → ℝ := fun i y t =>
    (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim (e i) (fun j => (y.val j).2 + t))))
  let row := fun (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot) =>
    jetBBFParentRow a g (finiteVolumeJetBBFLineWeight Γ κ s) s root pivot h y
  have hrowb (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Q[Γ]) a pivot)
      (v : {v : Fin (r + 1) // v ≠ root}) :=
    jetBBFParentRow_summable a g ht (finiteVolumeJetBBFLineWeight Γ κ s) s (lam / s ^ 2)
      (fun _ _ => Summable.of_finite) hgl root pivot h y v
  have hrow : ∀ h y v t, 0 ≤ row h y v t := by
    intro h y v t
    simp only [row, jetBBFParentRow, finiteVolumeJetBBFLineWeight]
    positivity
  have hB : s ^ 2 * (lam / s ^ 2) = lam := by
    field_simp
  have hmain := sourcedOneStep_datum_norm_le a heven g U V 1 zero_le_one hg hU hV K
    (fun _ xs => (s ^ 2)⁻¹ * Real.exp (κ * Real.sqrt (s * quotientTupleDiameter Γ
      (Sum.elim eOut xs)))) (fun _ _ => by positivity) factor hf root pivot W
    (fun _ _ _ => by positivity) Ahat Nm hdom hAs hN hs0 hN0 row lam hlam hrow
    (fun h y v => (hrowb h y v).1) (fun h y v => hB ▸ (hrowb h y v).2)
    (fun h y x t => by
      have hg' := sourcedJetBBF_glue Γ a g ht κ s hκ hs root pivot e eOut hOut h y x t
      dsimp only at hg' ⊢
      convert hg' using 3
      congr 1
      exact Subsingleton.elim _ _)
  refine hmain.trans_eq ?_
  simp only [one_pow, one_mul, Nat.add_sub_cancel]

end TiltedIsing.Impl.RG
