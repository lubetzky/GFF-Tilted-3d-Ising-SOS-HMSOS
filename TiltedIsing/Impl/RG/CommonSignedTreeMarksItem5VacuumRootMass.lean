-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRawSummable
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialPinnedMass

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5VacuumRawSummable
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5RawSineAbsoluteRow
import all TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialPinnedMass
import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing

/-! # Absolute-root integration for a complete regular Wick history -/

public section

open Classical
open scoped BigOperators InnerProductSpace

namespace TiltedIsing.Impl.RG.Packet3

/-- The distinguished child pays the absolute translation of a complete
regular Wick row. Other children use relative majorants. The pairing has
uniform line and Gram prices, so the result sums every complete leg label
and uses the same residual Gram exponent as a field-pinned row. Jet
powers can be moved to the children before applying this comparison. -/
theorem item5_regularWickHistory_mass_le_of_absoluteRoot
    {r q n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : ChannelIx a)
    (g : JetLeg × Pt → JetLeg × Pt → ℂ)
    (ht : ∀ t l m, g (l.1, l.2 + t) (m.1, m.2 + t) = g l m)
    (U V : JetLeg × Pt → H) (R B : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hg : ∀ l m, g l m = ⟪U l, V m⟫_ℂ)
    (hU : ∀ l, ‖U l‖ ≤ R) (hV : ∀ l, ‖V l‖ ≤ R)
    (hline : ∀ l m, Summable (fun t : Pt => ‖g (l, t) (m, 0)‖) ∧
      (∑' t : Pt, ‖g (l, t) (m, 0)‖) ≤ B)
    (K : (i : Fin (r + 1)) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → Pt) → ℂ)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (a.words i).length)
    (A : (i : Fin (r + 1)) →
      {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0} → ℝ)
    (hA : ∀ i z, 0 ≤ A i z) (hAs : ∀ i, Summable (A i))
    (hK : ∀ (i : Fin (r + 1)), i ≠ root → ∀ (t : Pt)
        (z : {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}),
      ‖K i (Prod.fst ∘ z.val) (fun k => (z.val k).2 + t)‖ ≤ A i z)
    (hroot : Summable (fun z : Fin (a.words root).length → JetLeg × Pt =>
      ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖)) :
    let row (z : Fin (q + q + n) → JetLeg × Pt) :=
      ‖jetKernelOneStepInputProduct a K z *
        renormalizedVertexBBFChannel a
          (jetKernelOneStepCovariance g (fun i => z (Fin.castAdd n i))) h.1.val h.2.val‖
    let N (i : Fin (r + 1)) := if i = root then
      ∑' z : Fin (a.words root).length → JetLeg × Pt,
        ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖
      else ∑' z, A i z
    Summable row ∧ (∑' z, row z) ≤ R ^ (2 * (q - r)) * (∏ i, N i) * B ^ r := by
  intro row N
  let I := Fin (r + 1)
  let Q := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) a pivot
  let T := {x : I → Pt // x root = 0}
  let E := jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) a root pivot
  let P (i : I) := {z : Fin (a.words i).length → JetLeg × Pt // (z (pivot i)).2 = 0}
  let eval (y : P root) (t : Pt) := ‖K root (Prod.fst ∘ y.val) (fun k => (y.val k).2 + t)‖
  let L (y : P root) := ∑' t, eval y t
  let Eroot : P root × Pt ≃ (Fin (a.words root).length → JetLeg × Pt) :=
    (Equiv.prodComm _ _).trans (absolutePlacementEquiv (pivot root))
  have hEval : Summable (fun v : P root × Pt => eval v.1 v.2) := Eroot.summable_iff.mpr hroot
  let A' := Function.update A root L
  have hA' (i : I) (y : P i) : 0 ≤ A' i y := by
    by_cases hi : i = root
    · subst i
      simp only [A', Function.update_self, L]
      exact tsum_nonneg fun _ => norm_nonneg _
    · simpa only [A', Function.update_of_ne hi] using hA i y
  have hAs' (i : I) : Summable (A' i) := by
    by_cases hi : i = root
    · subst i
      simpa only [A', Function.update_self] using hEval.prod
    · simpa only [A', Function.update_of_ne hi] using hAs i
  have hN (i : I) : (∑' y, A' i y) ≤ N i := by
    by_cases hi : i = root
    · subst i
      simp only [A', Function.update_self, N, ite_eq_left rfl, L]
      exact (hEval.tsum_prod.symm.trans (Eroot.tsum_eq (fun z =>
        ‖K root (Prod.fst ∘ z) (Prod.snd ∘ z)‖))).le
    · simp only [A', Function.update_of_ne hi, N, ite_eq_right hi, le_refl]
  let G := forestEdgeSetGraph (fun e : ForestPair I => e.val.1) (fun e : ForestPair I => e.val.2) h.1.val
  let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  letI occurrenceDecidable (v : I) : Decidable (v ≠ root) :=
    @instDecidableNot (v = root) (Classical.propDecidable (v = root))
  let price := R ^ (2 * (q - r))
  let cov (v : Q × T) := jetKernelOneStepCovariance g (fun i => (E.symm v).val (Fin.castAdd n i))
  let channel (v : Q × T) := ‖renormalizedVertexBBFChannel a (cov v) h.1.val h.2.val‖
  let priced (v : Q × T) := (∏ i, A' i (v.1 i)) * channel v
  let line := jetKernelOneStepParentRow a g 0 1 root pivot h
  have hline' (y : Q) (v : {i : I // i ≠ root}) :
      Summable (line y v) ∧ (∑' t, line y v t) ≤ B := by
    simpa only [line, one_pow, one_mul] using
      jetKernelOneStepParentRow_summable a g ht 0 1 B
        (fun l m => by simpa [jetKernelOneStepLineWeight] using (hline l m).1)
        (fun l m => by simpa [jetKernelOneStepLineWeight] using (hline l m).2) root pivot h y v
  have hpoint (y : Q) (x : T) : priced (y, x) ≤ price * (∏ i, A' i (y i)) *
      ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i)) := by
    let z := (E.symm (y, x)).val
    let b (i : Fin q) := z (Fin.castAdd n (Fin.castAdd q i))
    let w (i : Fin q) := z (Fin.castAdd n (Fin.natAdd q i))
    have hC := wickHistoryCoefficient_norm_le a h (cov (y, x))
      (U ∘ b) (V ∘ w) R hR (fun i j => hg (b i) (w j)) (fun i => hU (b i)) (fun j => hV (w j))
    have htree := jetKernelOneStep_parent_rows_product a g ht 0 1 root pivot h y x
    have htree' : ‖contractionCovarianceProduct (cov (y, x)) h.2.val‖ =
        ∏ i, line y i (x.val i.val - x.val (renormalizedAnchorParent G hc root i)) := by
      simp only [jetKernelOneStepHistoryLineWeight, jetKernelOneStepLineWeight,
        zero_mul, Real.exp_zero, Finset.prod_const_one, one_pow, one_mul, mul_one] at htree
      refine htree.trans ?_
      apply Finset.prod_congr
      · ext i
        simp only [Finset.mem_univ]
      · intro i _
        rfl
    rw [htree'] at hC
    exact (mul_le_mul_of_nonneg_left hC (Finset.prod_nonneg fun i _ => hA' i (y i))).trans_eq
      (by dsimp only [price]; ac_rfl)
  have hsum := jetKernelOneStep_graph_spatial_sum G hc root A' N hA' hAs' hN line
    (fun _ => B) (fun _ => hB) (fun y i t => by
      unfold line jetKernelOneStepParentRow
      exact mul_nonneg (sq_nonneg (1 : ℝ)) (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)))
    (fun y i => (hline' y i).1) (fun y i => (hline' y i).2) price (pow_nonneg hR _) priced
    (fun v => mul_nonneg (Finset.prod_nonneg fun i _ => hA' i (v.1 i)) (norm_nonneg _)) hpoint
  let M (v : Q × T) := (∏ i ∈ Finset.univ.erase root, A i (v.1 i)) * channel v
  have hM (v : Q × T) : 0 ≤ M v :=
    mul_nonneg (Finset.prod_nonneg fun i _ => hA i (v.1 i)) (norm_nonneg _)
  have hpriced (v : Q × T) : M v * L (v.1 root) = priced v := by
    unfold priced
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
    have hp : (∏ i ∈ Finset.univ.erase root, A' i (v.1 i)) =
        ∏ i ∈ Finset.univ.erase root, A i (v.1 i) :=
      Finset.prod_congr rfl fun i hi => congrFun
        (Function.update_of_ne (Finset.ne_of_mem_erase hi) L A) _
    rw [hp]
    simp only [A', Function.update_self, M]
    ac_rfl
  let majorant (v : (Q × T) × Pt) := M v.1 * eval (v.1.1 root) v.2
  have hmaj : Summable majorant :=
    summable_mul_of_marginal M (fun v => v.1 root) eval hM (fun _ _ => norm_nonneg _)
      hEval.prod_factor (hsum.1.congr fun v => (hpriced v).symm)
  have hmaj_sum : (∑' v, majorant v) = ∑' v, priced v := by
    rw [hmaj.tsum_prod]
    simp only [majorant, tsum_mul_left]
    exact tsum_congr hpriced
  let F : (Q × T) × Pt ≃ (Fin (q + q + n) → JetLeg × Pt) :=
    ((Equiv.prodCongr E.symm (Equiv.refl Pt)).trans (Equiv.prodComm _ _)).trans
      (absolutePlacementEquiv ((a.words root).get (pivot root)))
  have hrow (v : (Q × T) × Pt) : row (F v) ≤ majorant v := by
    rcases v with ⟨v, t⟩
    let z := (E.symm v).val
    have hz (j) : F (v, t) j = ((z j).1, (z j).2 + t) := rfl
    have hplace (i : I) (k : Fin (a.words i).length) :
        F (v, t) ((a.words i).get k) =
          (((v.1 i).val k).1, ((v.1 i).val k).2 + (v.2.val i + t)) := by
      have hy := jetKernelOneStepSpatialEquiv_symm_word a root pivot v.1 v.2 i k
      change z ((a.words i).get k) = _ at hy
      calc
        _ = ((z ((a.words i).get k)).1, (z ((a.words i).get k)).2 + t) := hz _
        _ = (((v.1 i).val k).1, (((v.1 i).val k).2 + v.2.val i) + t) :=
          congrArg (fun p : JetLeg × Pt => (p.1, p.2 + t)) hy
        _ = _ := congrArg (fun x : Pt => (((v.1 i).val k).1, x))
          (add_assoc ((v.1 i).val k).2 (v.2.val i) t)
    have hcov : jetKernelOneStepCovariance g (fun i => F (v, t) (Fin.castAdd n i)) = cov v := by
      funext i j
      unfold cov jetKernelOneStepCovariance
      simp only [hz, ht]
      rfl
    let bound (i : I) := if hi : i = root then eval (hi ▸ v.1 i) t else A i (v.1 i)
    have hchild (i : I) : ‖K i (fun k => (F (v, t) ((a.words i).get k)).1)
        (fun k => (F (v, t) ((a.words i).get k)).2)‖ ≤ bound i := by
      by_cases hi : i = root
      · subst i
        simp only [bound, dite_eq_left rfl, hplace, v.2.property, zero_add, eval]
        exact le_rfl
      · simp only [bound, dite_eq_right hi, hplace]
        exact hK i hi _ (v.1 i)
    unfold row
    rw [norm_mul, hcov, jetKernelOneStepInputProduct, norm_prod]
    refine (mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun i _ => hchild i)) (norm_nonneg _)).trans_eq ?_
    change (∏ i, bound i) * channel v = _
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ root)]
    have hp : (∏ i ∈ Finset.univ.erase root, bound i) =
        ∏ i ∈ Finset.univ.erase root, A i (v.1 i) :=
      Finset.prod_congr rfl fun i hi => dite_eq_right (Finset.ne_of_mem_erase hi)
    rw [hp]
    simp only [bound, dite_eq_left rfl, majorant, M]
    ac_rfl
  have hr : Summable (fun v => row (F v)) := hmaj.of_nonneg_of_le (fun _ => norm_nonneg _) hrow
  refine ⟨F.summable_iff.mp hr, ?_⟩
  rw [← F.tsum_eq row]
  refine (hr.tsum_le_tsum hrow hmaj).trans ?_
  rw [hmaj_sum]
  simpa only [price, I, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin, Nat.add_sub_cancel] using hsum.2

end TiltedIsing.Impl.RG.Packet3
