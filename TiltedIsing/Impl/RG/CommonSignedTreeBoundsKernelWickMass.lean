-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialWeight
public import TiltedIsing.Impl.RG.CommonSignedTreeKernelChart
public import TiltedIsing.Impl.RG.RenormalizedTreeVertexBBF
public import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
public import TiltedIsing.Impl.RG.JetKernelTreeShellControl
import TiltedIsing.Impl.RG.FirstTreesCumulant
import TiltedIsing.Impl.RG.ConditionalRenormalizedTreesEndpointGeometry
import Mathlib.Tactic

/-! # Strong spatial weight on individual signed contractions

The position sum for each compatible history keeps the exponential of the
sum of the child and selected-line edge costs. The residual minor is
estimated on the actual interpolation cube, using the shell Gram vectors.
-/

public section

namespace TiltedIsing.Impl.RG.Packet3

open MeasureTheory
open scoped BigOperators InnerProductSpace

private theorem edgeLength_translate (s : ℝ) (x y z : Pt) :
    conditionalRGScaledEdgeLength s (x + z) (y + z) =
      conditionalRGScaledEdgeLength s x y := by
  simp [conditionalRGScaledEdgeLength, add_sub_add_right_eq_sub]

private theorem treeCost_translate {n : ℕ} (s : ℝ) (x : Fin n → Pt)
    (T : SimpleGraph (Fin n)) (z : Pt) :
    conditionalRGPositionTreeCost s (fun j => x j + z) T =
      conditionalRGPositionTreeCost s x T := by
  simp only [conditionalRGPositionTreeCost, edgeLength_translate]

private theorem treeLength_translate {n : ℕ} (s : ℝ) (x : Fin n → Pt) (z : Pt) :
    conditionalRGPositionTreeLength s (fun j => x j + z) =
      conditionalRGPositionTreeLength s x := by
  simp only [conditionalRGPositionTreeLength, treeCost_translate]

/-- The sum of the minimum child-tree costs and the actual selected line
costs, on the complete occurrence tuple. The minimizing child trees can
vary with the relative positions inside the sum. -/
@[expose] noncomputable def joinedWickTreeCost {r q n l : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (c : ContractionHistory q l) (x : Fin (q + q + n) → Pt) (s : ℝ) : ℝ :=
  (∑ i, conditionalRGPositionTreeLength s (fun j => x ((a.words i).get j))) +
    ∑ i, conditionalRGScaledEdgeLength s (wickLineSites c x i).1 (wickLineSites c x i).2

theorem joinedWickTreeCost_nonneg {r q n l : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (c : ContractionHistory q l) (x : Fin (q + q + n) → Pt) (s : ℝ) :
    0 ≤ joinedWickTreeCost a c x s := by
  unfold joinedWickTreeCost
  refine add_nonneg (Finset.sum_nonneg (fun _ _ => ?_))
    (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  apply Real.sInf_nonneg
  rintro _ ⟨T, _, rfl⟩
  exact initialEndpoint_positionTreeCost_nonneg _ _ T

private theorem joinedWickTreeWeight_parent_product {r q n : ℕ}
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (S : Finset (ForestPair (Fin (r + 1)))) (hS : S ∈ wickSpanningTrees)
    (root : Fin (r + 1)) (c : ContractionHistory q S.toList.length)
    (x : Fin (q + q + n) → Pt) (C : Matrix (Fin q) (Fin q) ℂ) (κ s : ℝ) :
    let k := jetKernelOneStepParentLineIndex S hS root
    let lineWeight := fun j =>
      Real.exp (κ * conditionalRGScaledEdgeLength s (wickLineSites c x j).1 (wickLineSites c x j).2)
    ‖contractionCovarianceProduct C c‖ * Real.exp (κ * joinedWickTreeCost a c x s) =
      (∏ i, Real.exp (κ * conditionalRGPositionTreeLength s (fun j => x ((a.words i).get j)))) *
      ∏ v : {v : Fin (r + 1) // v ≠ root},
        ‖C (jetKernelOneStepHistoryBlackEmbedding c (k v))
          (jetKernelOneStepHistoryWhiteEmbedding c (k v))‖ * lineWeight (k v) := by
  intro k lineWeight
  have hsplit : Real.exp (κ * joinedWickTreeCost a c x s) =
      (∏ i, Real.exp (κ * conditionalRGPositionTreeLength s (fun j => x ((a.words i).get j)))) *
      ∏ j, lineWeight j := by
    simp only [joinedWickTreeCost, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum, lineWeight]
  rw [hsplit, mul_left_comm, jetKernelOneStep_parent_row_product S hS root c C lineWeight]

private noncomputable def weightedPair (κ s : ℝ)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ) (l m : JetLeg × Pt) : ℂ :=
  g l m * (Real.exp (κ * conditionalRGScaledEdgeLength s l.2 m.2) : ℂ)

private theorem weightedPair_norm (κ s : ℝ)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ) (l m : JetLeg × Pt) :
    ‖weightedPair κ s g l m‖ =
      ‖g l m‖ * Real.exp (κ * conditionalRGScaledEdgeLength s l.2 m.2) := by
  rw [weightedPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private theorem weightedPair_translate (κ s : ℝ)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (t : Pt) (l m : JetLeg × Pt) :
    weightedPair κ s g (l.1, l.2 + t) (m.1, m.2 + t) = weightedPair κ s g l m := by
  simp only [weightedPair, ht, edgeLength_translate]

private theorem wickHistoryCoefficient_norm_le {r q n : ℕ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (C : Matrix (Fin q) (Fin q) ℂ) (U V : Fin q → H)
    (R : ℝ) (hR : 0 ≤ R)
    (hC : ∀ i j, C i j = ⟪U i, V j⟫_ℂ)
    (hU : ∀ i, ‖U i‖ ≤ R) (hV : ∀ i, ‖V i‖ ≤ R) :
    ‖renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤
      ‖contractionCovarianceProduct C h.2.val‖ * R ^ (2 * (q - r)) := by
  have hr := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  have hc : C = fun i j => ⟪U i, V j⟫_ℂ := funext fun i => funext (hC i)
  have hR' : firstTreeResidualGramWeight U V h.2.val ≤ R ^ (2 * (q - r)) := by
    unfold firstTreeResidualGramWeight
    calc
      _ ≤ (∏ _i : Fin (q - h.1.val.toList.length), R) *
          ∏ _i : Fin (q - h.1.val.toList.length), R :=
        mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hU _))
          (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hV _))
          (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
          (Finset.prod_nonneg (fun _ _ => hR))
      _ = _ := by simp [hr, ← pow_add, two_mul]
  obtain ⟨σ, hσ⟩ := a.wickSign_is_unit_sign
  unfold renormalizedVertexBBFChannel
  rw [norm_mul, norm_mul, norm_mul, norm_mul, hσ, firstTree_unitSign_norm, firstTree_unitSign_norm,
    one_mul, one_mul]
  change _ * renormalizedExternalExtractionCost n ≤ _
  rw [renormalizedExternalExtractionCost_eq_one, mul_one]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [hc]
  exact (firstTreeResidualIntegral_le _ _ _ U V h.2.val).trans hR'

/-- Strongly weighted pinned mass of one actual Wick history, before field
and sibling factorials. The child budgets use the same spatial edge metric
as the output weight. The shell hypotheses are individual rows and Gram
vectors, with no assumption about an integrated contraction. -/
theorem wickHistory_pinnedMass_le_of_rows {p : Fin 2 → ℝ × ℝ}
    {r q n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
    (mask : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) → Prop)
    (K : Fin (r + 1) → JetKernel p)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (κ s B R : ℝ) (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (U V : JetLeg × Pt → H) (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ R) (hV : ∀ l, ‖V l‖ ≤ R)
    (hgs : ∀ l m, Summable (fun x => ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x))
    (hgl : ∀ l m, (∑' x, ‖g (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x) ≤ B)
    (pin : Fin n) (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (hpin : (a.words root).get (pivot root) = Fin.natAdd (q + q) pin)
    (N : Fin (r + 1) → ℝ) :
    let M := jetKernelOneStepMaskedInput a mask K
    let A := fun i (y : {y : Fin (a.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) =>
      Real.exp (κ * conditionalRGPositionTreeLength s (fun j => (y.val j).2)) *
        ‖M i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    let P := fun z : Fin (q + q + n) → JetLeg × Pt =>
      Real.exp (κ * joinedWickTreeCost a h.2.val (fun j => (z j).2) s) *
        ‖jetKernelOneStepInputProduct a M z *
          renormalizedVertexBBFChannel a (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i)))
            h.1.val h.2.val‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
      Summable (fun z : {z : Fin (q + q + n) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) pin)).2 = 0} => P z.val) ∧
      (∑' z : {z : Fin (q + q + n) → JetLeg × Pt //
        (z (Fin.natAdd (q + q) pin)).2 = 0}, P z.val) ≤
        R ^ (2 * (q - r)) * (∏ i, N i) * B ^ r := by
  classical
  letI occurrenceDecidable (v : Fin (r + 1)) : Decidable (v ≠ root) :=
    @instDecidableNot _ (Classical.propDecidable (v = root))
  intro M A P hAs hN
  let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
  let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let row := jetKernelOneStepParentRow a (weightedPair κ s g) 0 1 root pivot h
  have hbase (l m : JetLeg) :
      Summable (fun t => ‖weightedPair κ s g (l, t) (m, 0)‖ *
        jetKernelOneStepLineWeight 0 1 t) ∧
      (∑' t, ‖weightedPair κ s g (l, t) (m, 0)‖ * jetKernelOneStepLineWeight 0 1 t) ≤ B := by
    have hpoint (t : Pt) :
        ‖weightedPair κ s g (l, t) (m, 0)‖ * jetKernelOneStepLineWeight 0 1 t ≤
          ‖g (l, t) (m, 0)‖ * jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s t := by
      rw [weightedPair_norm]
      rw [show jetKernelOneStepLineWeight 0 1 t = 1 by simp [jetKernelOneStepLineWeight], mul_one]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using sourceWickEdgeWeight_le_lineWeight κ s hκ hs t 0)
        (norm_nonneg _)
    have hsum := (hgs l m).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _)
      (Real.exp_nonneg _)) hpoint
    exact ⟨hsum, (hsum.tsum_le_tsum hpoint (hgs l m)).trans (hgl l m)⟩
  have hrows y i : Summable (row y i) ∧ (∑' t, row y i t) ≤ B := by
    simpa only [row, one_pow, one_mul] using
      jetKernelOneStepParentRow_summable a (weightedPair κ s g) (weightedPair_translate κ s g ht)
        0 1 B (fun l m => (hbase l m).1) (fun l m => (hbase l m).2) root pivot h y i
  have hpoint (y : JetKernelOneStepRelativeConfigurations a pivot)
      (x : {x : Fin (r + 1) → Pt // x root = 0}) :
      P (E.symm (y, x)).val ≤ R ^ (2 * (q - r)) * (∏ i, A i (y i)) *
        ∏ v, row y v (x.val v.val - x.val (renormalizedAnchorParent G hc root v)) := by
    let z := (E.symm (y, x)).val
    let C := jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))
    have hC := wickHistoryCoefficient_norm_le a h C
      (fun i => U (z (Fin.castAdd n (Fin.castAdd q i))))
      (fun i => V (z (Fin.castAdd n (Fin.natAdd q i)))) R hR (fun _ _ => hg _ _)
      (fun _ => hU _) (fun _ => hV _)
    have hprod := joinedWickTreeWeight_parent_product a h.1.val h.1.property root h.2.val
      (fun j => (z j).2) C κ s
    have hchildren (i : Fin (r + 1)) :
        conditionalRGPositionTreeLength s (fun j => (z ((a.words i).get j)).2) =
          conditionalRGPositionTreeLength s (fun j => ((y i).val j).2) := by
      change conditionalRGPositionTreeLength s
        (fun j => (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot).symm
          (y, x)).val ((a.words i).get j)).2) = _
      simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
      exact treeLength_translate s _ _
    have hedge (v : {v : Fin (r + 1) // v ≠ root}) :
        let k := jetKernelOneStepParentLineIndex h.1.val h.1.property root v
        ‖C (jetKernelOneStepHistoryBlackEmbedding h.2.val k)
          (jetKernelOneStepHistoryWhiteEmbedding h.2.val k)‖ *
            Real.exp (κ * conditionalRGScaledEdgeLength s
              (wickLineSites h.2.val (fun j => (z j).2) k).1
              (wickLineSites h.2.val (fun j => (z j).2) k).2) =
          row y v (x.val v.val - x.val (renormalizedAnchorParent G hc root v)) := by
      have he := jetKernelOneStepParentRow_eq a (weightedPair κ s g)
        (weightedPair_translate κ s g ht) 0 1 root pivot h y x v
      dsimp only at he
      rw [one_pow, one_mul, weightedPair_norm] at he
      simp only [jetKernelOneStepLineWeight, zero_mul, Real.exp_zero, mul_one] at he
      exact he.symm
    dsimp only at hprod
    simp_rw [hchildren, hedge] at hprod
    have hM := jetKernelOneStep_inputProduct_relative a root pivot M
      (fun i α x t => by
        dsimp only [M]
        rw [jetKernelOneStepMaskedInput_translate, norm_mul, renormalizedLatticeCharacter_norm, mul_one])
      (y, x)
    change Real.exp (κ * joinedWickTreeCost a h.2.val (fun j => (z j).2) s) *
      ‖jetKernelOneStepInputProduct a M z * renormalizedVertexBBFChannel a C h.1.val h.2.val‖ ≤ _
    rw [norm_mul, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_left hC
      (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))).trans_eq ?_
    dsimp only at hM
    change ‖jetKernelOneStepInputProduct a M z‖ = _ at hM
    rw [hM]
    dsimp only [A]
    rw [Finset.prod_mul_distrib]
    calc
      _ = R ^ (2 * (q - r)) *
          (∏ i, ‖M i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)‖) *
          (‖contractionCovarianceProduct C h.2.val‖ *
            Real.exp (κ * joinedWickTreeCost a h.2.val (fun j => (z j).2) s)) := by ac_rfl
      _ = _ := by
        rw [hprod]
        ring_nf
        congr 1
        apply Finset.prod_congr
        · ext v
          simp only [Finset.mem_univ]
        · intro v _
          rfl
  have hsp := jetKernelOneStep_graph_spatial_sum G hc root A N
    (fun _ _ => by positivity) hAs hN row (fun _ => B) (fun _ => hB)
    (fun _ _ _ => mul_nonneg (sq_nonneg (1 : ℝ))
      (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)))
    (fun y i => (hrows y i).1) (fun y i => (hrows y i).2)
    (R ^ (2 * (q - r))) (pow_nonneg hR _) (P ∘ Subtype.val ∘ E.symm)
    (fun _ => mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) hpoint
  have htransport := jetKernelOneStep_transport_pinned_sum a pin root pivot hpin P
    (P ∘ Subtype.val ∘ E.symm) (fun _ => rfl) hsp.1
  refine ⟨htransport.1, htransport.2.trans_le ?_⟩
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hsp.2

/-- The per-history estimate on the actual colour datum at a shell.
The derivative powers have been moved into the child coefficients.
The full Gram minor pays for exactly the pairs left by the selected tree. -/
theorem wickHistory_pinnedMass_le_of_shellControl {p : Fin 2 → ℝ × ℝ}
    {r : ℕ} (d : JetKernelOneStepColorDatum (r + 1))
    (h : JetKernelOneStepWickHistories d.family.blackVertex d.family.whiteVertex)
    (K : Fin (r + 1) → JetKernel p)
    {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ : ℝ} (hκ : 0 ≤ κ)
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (pin : Fin d.external) (root : Fin (r + 1))
    (pivot : (i : Fin (r + 1)) → Fin (d.family.words i).length)
    (hpin : (d.family.words root).get (pivot root) = Fin.natAdd (d.pairs + d.pairs) pin)
    (N : Fin (r + 1) → ℝ) :
    let M := jetKernelOneStepMaskedInput d.family d.mask (fun i => (K i).rescaleJets s)
    let A := fun i (y : {y : Fin (d.family.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) =>
      Real.exp (κ * conditionalRGPositionTreeLength s (fun j => (y.val j).2)) *
        ‖M i (fun j => (y.val j).1) (fun j => (y.val j).2)‖
    let P := fun z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt =>
      Real.exp (κ * joinedWickTreeCost d.family h.2.val (fun j => (z j).2) s) *
        ‖jetKernelOneStepInputProduct d.family M z *
          renormalizedVertexBBFChannel d.family
            (jetKernelOneStepCovariance (jetKernelOneStepJetPairing s g.value)
              (fun i => z (Fin.castAdd d.external i))) h.1.val h.2.val‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
      Summable (fun z : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
        (z (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0} => P z.val) ∧
      (∑' z : {z : Fin (d.pairs + d.pairs + d.external) → JetLeg × Pt //
        (z (Fin.natAdd (d.pairs + d.pairs) pin)).2 = 0}, P z.val) ≤
        (cΓ * s) ^ (d.pairs - r) * (∏ i, N i) * (c₁ / s) ^ r := by
  intro M A P hAs hN
  letI shellNormedGroup := S.normedGroup
  letI shellInnerSpace := S.innerSpace
  let gs := jetKernelOneStepJetPairing s g.value
  have htrans t l m : gs (l.1, l.2 + t) (m.1, m.2 + t) = gs l m := by
    simp only [gs, jetKernelOneStepJetPairing, g.translate]
  obtain ⟨hg, hU, hV⟩ := jetKernelOneStep_concrete_gram s cΓ S.scale_pos g.value
    S.left S.right S.gram S.left_bound S.right_bound
  have hgs_eq (l m : JetLeg) (x : Pt) :
      gs (l, x) (m, 0) = ((s : ℂ) ^ (l.2.order + m.2.order))⁻¹ * g.value (l, x) (m, 0) := by
    simp only [gs, jetKernelOneStepJetPairing, pow_add, mul_inv_rev]
    rw [mul_comm (((s : ℂ) ^ l.2.order)⁻¹)]
  have hgs (l m : JetLeg) : Summable (fun x => ‖gs (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x) := by
    have hh := (S.line_summable l m).mul_left ‖((s : ℂ) ^ (l.2.order + m.2.order))⁻¹‖
    simpa only [hgs_eq, norm_mul, ← mul_assoc] using hh
  have hgl (l m : JetLeg) : (∑' x, ‖gs (l, x) (m, 0)‖ *
      jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x) ≤ c₁ / s := by
    simp_rw [hgs_eq]
    exact (jetKernelOneStep_rescaled_tree_line s c₁ S.scale_pos (l.2.order + m.2.order)
      (fun x => g.value (l, x) (m, 0))
      (jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s) (S.line_bound l m)).2
  have hh := wickHistory_pinnedMass_le_of_rows d.family h d.mask
    (fun i => (K i).rescaleJets s) gs htrans κ s (c₁ / s) (Real.sqrt (cΓ * s))
    hκ S.scale_pos.le (div_nonneg S.line_pos.le S.scale_pos.le) (Real.sqrt_nonneg _)
    _ _ hg hU hV hgs hgl pin root pivot hpin N hAs hN
  rw [pow_mul, Real.sq_sqrt (mul_nonneg S.gram_pos.le S.scale_pos.le)] at hh
  exact hh

end TiltedIsing.Impl.RG.Packet3
