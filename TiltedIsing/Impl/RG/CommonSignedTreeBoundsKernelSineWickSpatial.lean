-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickMass
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight

import TiltedIsing.Impl.RG.JetKernelOneStepPositiveSum
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveCoordinates
import Mathlib.Tactic

/-! # Weighted position sum after signed sine displacements -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators InnerProductSpace

/-- The covariance entry obtained by averaging both signed endpoints at
their fixed center positions. The axes and leg labels are fixed before
summing the center positions. -/
@[expose] noncomputable def sineWickCovariance
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (a b : Option (Fin 2)) (l m : JetLeg × Pt) : ℂ :=
  ∑ u : Bool, ∑ v : Bool, (sineWickWeight a u : ℂ) * (sineWickWeight b v : ℂ) *
    g (l.1, sineWickSite a l.2 u) (m.1, sineWickSite b m.2 v)

/-- The two signed endpoint averages keep simultaneous translation
invariance of the selected line. -/
theorem sineWickCovariance_translate
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (hg : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (a b : Option (Fin 2)) (t : Pt) (l m : JetLeg × Pt) :
    sineWickCovariance g a b (l.1, l.2 + t) (m.1, m.2 + t) =
      sineWickCovariance g a b l m := by
  have hsite (d : Option (Fin 2)) (x : Pt) (u : Bool) :
      sineWickSite d (x + t) u = sineWickSite d x u + t := by
    cases d with
    | none => rfl
    | some e =>
      cases u <;> simp only [sineWickSite, Option.elim_some, Bool.false_eq_true,
        ↓reduceIte] <;> abel
  simp only [sineWickCovariance, hsite]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [hg t (l.1, sineWickSite a l.2 u) (m.1, sineWickSite b m.2 v)]

private theorem sineWickCovariance_norm_bound
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g κ s c₁ cΓ) (hS : S.HasDisplacementBound R)
    (hR : 0 ≤ R)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg × Pt) :
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance g.value (a i) (b j) (l i) (m j)
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).1.2.order
    let h' j := (b j).elim 1 (fun _ => R) * s ^ (m j).1.2.order
    ‖renormalizedVertexBBFChannel d E h.1.val h.2.val‖ ≤
      ‖contractionCovarianceProduct E h.2.val‖ * ((cΓ * s) ^ (q - r) *
        ((∏ i, f (contractionResidualBlack h.2.val i)) *
          ∏ j, h' (contractionResidualWhite h.2.val j))) := by
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  intro E f h'
  have he :
      (∑ u : Fin q → Bool, ∑ v : Fin q → Bool,
        ((∏ i, (sineWickWeight (a i) (u i) : ℂ)) * (∏ j, (sineWickWeight (b j) (v j) : ℂ))) *
          renormalizedVertexBBFChannel d
            (fun i j => g.value ((l i).1, sineWickSite (a i) (l i).2 (u i))
              ((m j).1, sineWickSite (b j) (m j).2 (v j))) h.1.val h.2.val) =
        renormalizedVertexBBFChannel d E h.1.val h.2.val :=
    wickHistory_sum_channel d h (fun i u => (sineWickWeight (a i) u : ℂ))
      (fun j v => (sineWickWeight (b j) v : ℂ))
      (fun i j u v => g.value ((l i).1, sineWickSite (a i) (l i).2 u)
        ((m j).1, sineWickSite (b j) (m j).2 v))
  have hE (i j : Fin q) :
      E i j = ⟪(a i).elim (S.left (l i))
          (fun e => sineCentral e (fun x => S.left ((l i).1, x)) (l i).2),
        (b j).elim (S.right (m j))
          (fun e => sineCentral e (fun x => S.right ((m j).1, x)) (m j).2)⟫_ℂ := by
    unfold E sineWickCovariance
    simp_rw [S.gram]
    exact sineWickPairing_eq_inner (a i) (b j)
      (fun x => S.left ((l i).1, x)) (fun x => S.right ((m j).1, x)) (l i).2 (m j).2
  have hm := wickHistory_sineDisplacements_mass_le_of_shellControl S hS hR d h a b l m
  simp_rw [← S.gram] at hm
  rw [he] at hm
  have hmatrix : E = (fun i j => ⟪(a i).elim (S.left (l i))
          (fun e => sineCentral e (fun x => S.left ((l i).1, x)) (l i).2),
        (b j).elim (S.right (m j))
          (fun e => sineCentral e (fun x => S.right ((m j).1, x)) (m j).2)⟫_ℂ) := by
    ext i j
    exact hE i j
  rw [hmatrix] at hm ⊢
  exact hm

/-- The strongly weighted position sum of one complete averaged Wick
history. The child masses include their relative spatial weights and can
be supported on coincident centers for sine leaves. Each selected line
uses its own signed displacement bound, and each residual slot pays its
own momentum-radius factor. No norm of an integrated contraction is an
input. Both orientations of each parent edge are included. -/
theorem wickHistory_sineSpatialMass_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound R) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (B : Fin q → Fin q → ℝ) (hB₀ : ∀ i j, 0 ≤ B i j)
    (hline : ∀ i j,
      let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ B i j)
    (A : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℝ)
    (N : Fin (r + 1) → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i)) (hN : ∀ i, ∑' y, A i y ≤ N i) :
    let Y := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot
    let F : Y × {x : Fin (r + 1) → Pt // x root = 0} → ℝ := fun (y, x) =>
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
        (y, x)).val
      let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
        sineWickCovariance g.value (a i) (b j)
          (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
          (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
      (∏ i, A i (y i)) *
        (‖renormalizedVertexBBFChannel d E h.1.val h.2.val‖ *
          ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val (fun j => (z j).2) k).1
            (wickLineSites h.2.val (fun j => (z j).2) k).2))
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    Summable F ∧ (∑' z, F z) ≤
      ((cΓ * s) ^ (q - r) *
        ((∏ i, f (contractionResidualBlack h.2.val i)) *
          ∏ j, f' (contractionResidualWhite h.2.val j))) *
        (∏ i, N i) *
        ∏ k, B (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
          (jetKernelOneStepHistoryWhiteEmbedding h.2.val k) := by
  intro Y F f f'
  letI occurrenceDecidable (v : Fin (r + 1)) : Decidable (v ≠ root) :=
    @instDecidableNot _ (Classical.propDecidable (v = root))
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
  let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let left (k : Fin h.1.val.toList.length) := jetKernelOneStepHistoryBlackEmbedding h.2.val k
  let right (k : Fin h.1.val.toList.length) := jetKernelOneStepHistoryWhiteEmbedding h.2.val k
  let pair (v : {v : Fin (r + 1) // v ≠ root}) (x y : Pt) :=
    sineWickCovariance g.value (a (left (key v))) (b (right (key v)))
      (l (left (key v)), x) (m (right (key v)), y) *
      (Real.exp (κ * conditionalRGScaledEdgeLength s x y) : ℂ)
  have hpair_translate v t x y : pair v (x + t) (y + t) = pair v x y := by
    dsimp only [pair]
    rw [sineWickCovariance_translate _ g.translate _ _ t
      (l (left (key v)), x) (m (right (key v)), y)]
    simp only [conditionalRGScaledEdgeLength, Prod.fst_add, Prod.snd_add, Int.cast_add,
      add_sub_add_right_eq_sub]
  have hpair v x y : ‖pair v x y‖ =
      ‖sineWickCovariance g.value (a (left (key v))) (b (right (key v)))
        (l (left (key v)), x) (m (right (key v)), y)‖ *
        Real.exp (κ * conditionalRGScaledEdgeLength s x y) := by
    dsimp only [pair]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  let row (y : Y) (v : {v : Fin (r + 1) // v ≠ root}) (t : Pt) : ℝ :=
    let z := jetKernelOneStepParentEndpoints d h root pivot y v t
    ‖pair v z.1.2 z.2.2‖
  have hrows y v : Summable (row y v) ∧ (∑' t, row y v t) ≤ B (left (key v)) (right (key v)) := by
    let C (u v' : JetLeg × Pt) := pair v u.2 v'.2
    have ht t (u v' : JetLeg × Pt) : C (u.1, u.2 + t) (v'.1, v'.2 + t) = C u v' :=
      hpair_translate v t u.2 v'.2
    have hbase : Summable (fun x : Pt => ‖pair v x 0‖) ∧
        (∑' x : Pt, ‖pair v x 0‖) ≤ B (left (key v)) (right (key v)) := by
      have hpoint (x : Pt) : ‖pair v x 0‖ ≤
          ‖sineWickCovariance g.value (a (left (key v))) (b (right (key v)))
            (l (left (key v)), x) (m (right (key v)), 0)‖ *
            jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x := by
        rw [hpair]
        exact mul_le_mul_of_nonneg_left
          (by simpa only [sub_zero] using sourceWickEdgeWeight_le_lineWeight κ s hκ S.scale_pos.le x 0)
          (norm_nonneg _)
      obtain ⟨hs, hsum⟩ := hline (left (key v)) (right (key v))
      have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
      exact ⟨hs', (hs'.tsum_le_tsum hpoint hs).trans hsum⟩
    have hrow := jetKernelOneStepParentRow_summable d C ht 0 1
      (B (left (key v)) (right (key v)))
      (fun _ _ => by simpa [C, jetKernelOneStepLineWeight] using hbase.1)
      (fun _ _ => by simpa [C, jetKernelOneStepLineWeight] using hbase.2)
      root pivot h y v
    have he : jetKernelOneStepParentRow d C 0 1 root pivot h y v = row y v := by
      funext t
      simp [row, jetKernelOneStepParentRow, C, jetKernelOneStepLineWeight]
    rw [he, one_pow, one_mul] at hrow
    exact hrow
  let M := (cΓ * s) ^ (q - r) *
    ((∏ i, f (contractionResidualBlack h.2.val i)) *
      ∏ j, f' (contractionResidualWhite h.2.val j))
  have hM : 0 ≤ M := by
    have hs := S.scale_pos.le
    have hg := S.gram_pos.le
    dsimp only [M, f, f']
    have hoption (o : Option (Fin 2)) : 0 ≤ o.elim (1 : ℝ) (fun _ => R) := by
      cases o
      · exact zero_le_one
      · exact hR
    refine mul_nonneg (pow_nonneg (mul_nonneg hg hs) _) (mul_nonneg ?_ ?_) <;>
      exact Finset.prod_nonneg (fun _ _ => mul_nonneg (hoption _) (pow_nonneg hs _))
  have hpoint (y : Y) (x : {x : Fin (r + 1) → Pt // x root = 0}) :
      F (y, x) ≤ M * (∏ i, A i (y i)) *
        ∏ v, row y v (x.val v.val - x.val (renormalizedAnchorParent G hc root v)) := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm (y, x)).val
    let L (i : Fin q) := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
    let U (j : Fin q) := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
    let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
      sineWickCovariance g.value (a i) (b j) (L i) (U j)
    let w (k : Fin h.1.val.toList.length) :=
      Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (fun j => (z j).2) k).1
        (wickLineSites h.2.val (fun j => (z j).2) k).2)
    have hb : ‖renormalizedVertexBBFChannel d E h.1.val h.2.val‖ ≤
        ‖contractionCovarianceProduct E h.2.val‖ * M :=
      sineWickCovariance_norm_bound S hS hR d h a b L U
    have hw := jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val E w
    have he (v : {v : Fin (r + 1) // v ≠ root}) :
        ‖E (left (key v)) (right (key v))‖ * w (key v) =
          row y v (x.val v.val - x.val (renormalizedAnchorParent G hc root v)) := by
      let C (u v' : JetLeg × Pt) := pair v u.2 v'.2
      have ht t (u v' : JetLeg × Pt) : C (u.1, u.2 + t) (v'.1, v'.2 + t) = C u v' :=
        hpair_translate v t u.2 v'.2
      have hrow := jetKernelOneStepParentRow_eq d C ht 0 1 root pivot h y x v
      simp only [jetKernelOneStepParentRow, C, jetKernelOneStepLineWeight, one_pow, one_mul,
        zero_mul, Real.exp_zero, mul_one] at hrow
      change _ = ‖pair v (jetKernelOneStepParentEndpoints d h root pivot y v _).1.2
        (jetKernelOneStepParentEndpoints d h root pivot y v _).2.2‖
      rw [hrow, hpair]
      rfl
    change (∏ i, A i (y i)) * (‖renormalizedVertexBBFChannel d E h.1.val h.2.val‖ *
      ∏ k, w k) ≤ _
    calc
      _ ≤ (∏ i, A i (y i)) * ((‖contractionCovarianceProduct E h.2.val‖ * M) *
          ∏ k, w k) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))
          (Finset.prod_nonneg (fun i _ => hA i _))
      _ = M * (∏ i, A i (y i)) * (‖contractionCovarianceProduct E h.2.val‖ * ∏ k, w k) := by
        ac_rfl
      _ = _ := by
        rw [hw]
        congr 1
        apply Finset.prod_congr
        · ext v
          simp only [Finset.mem_univ]
        · intro v _
          exact he v
  have hsum := jetKernelOneStep_graph_spatial_sum G hc root A N hA hAs hN row
    (fun v => B (left (key v)) (right (key v))) (fun v => hB₀ _ _)
    (fun _ _ _ => norm_nonneg _) (fun y v => (hrows y v).1) (fun y v => (hrows y v).2)
    M hM F (fun ⟨y, x⟩ => by
      dsimp only [F]
      exact mul_nonneg (Finset.prod_nonneg (fun i _ => hA i _))
        (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg (fun _ _ => Real.exp_nonneg _)))) hpoint
  refine ⟨hsum.1, hsum.2.trans_eq ?_⟩
  congr 1
  exact key.prod_comp (fun k => B (left k) (right k))

end TiltedIsing.Impl.RG.Packet3
