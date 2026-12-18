-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksSineNormalizedGram

import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Joined spatial convolution for one normalized sine mark -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical MeasureTheory Grassmann
open scoped BigOperators InnerProductSpace ENNReal

/-- The positive integral retains both the selected-line and residual
entry contributions, including the cofactor of each individual entry. -/
@[expose] noncomputable def wickSineNormalizedMarkMass {r q n : ℕ}
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (C dC : Matrix (Fin q) (Fin q) ℂ) (N : ℕ) : ENNReal :=
  ∫⁻ t in Set.Icc (fun _ : h.1.val => (0 : ℝ)) (fun _ => 1),
    ENNReal.ofReal ((4 / 5 : ℝ) ^ N *
      jetWickHistoryAbsoluteMarks h.1.val d.blackVertex d.whiteVertex C dC t h.2.val)

/-- Sum the normalized line and cofactor masses over the actual
centered positions of one compatible history. The original tree gives
the free displacement variables, and the affine orientation of each
selected occurrence determines the corresponding line envelope. -/
theorem wickHistory_sineNormalizedMarks_spatialMass_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g dg : JetKernelOneStepPairingData p} {κ s c₁ cΓ R η : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (T : JetKernelTreeShellControl dg (κ * Real.sqrt (Real.sqrt 2)) s (η * c₁) (η * cΓ))
    (hS : S.HasDisplacementBound R) (hT : T.HasDisplacementBound R)
    (hκ : 0 ≤ κ) (hR : 0 < R) (hη : 0 < η)
    {r q n : ℕ} (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (N : ℕ) (hN : q ≤ N)
    (A : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℝ)
    (B : Fin (r + 1) → ℝ)
    (hA : ∀ i y, 0 ≤ A i y) (hAs : ∀ i, Summable (A i)) (hB : ∀ i, ∑' y, A i y ≤ B i) :
    let rate := κ * Real.sqrt (Real.sqrt 2)
    let u i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let v j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    let F (G : (JetLeg × Pt) → (JetLeg × Pt) → ℂ) i j (x : Pt) :=
      ‖sineWickCovariance G (a i) (b j) (l i, x) (m j, 0)‖ * jetKernelOneStepLineWeight rate s x
    (∀ i j, Summable (F g.value i j) ∧ (∑' x, F g.value i j x) ≤ (c₁ / s) * u i * v j) →
    (∀ i j, Summable (F dg.value i j) ∧ (∑' x, F dg.value i j x) ≤ ((η * c₁) / s) * u i * v j) →
    let Y := JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot
    let J : Y × {x : Fin (r + 1) → Pt // x root = 0} → ENNReal := fun (y, x) =>
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm (y, x)).val
      let L i := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
      let U j := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
      let C := sineMarkUnitMatrix g.value s cΓ R a b L U
      let dC := sineMarkUnitMatrix dg.value s cΓ R a b L U
      ENNReal.ofReal ((∏ i, A i (y i)) * ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (fun j => (z j).2) k).1 (wickLineSites h.2.val (fun j => (z j).2) k).2)) *
        wickSineNormalizedMarkMass d h C dC N
    (∑' z, J z) ≤ ENNReal.ofReal (250 * η * (∏ i, B i) *
      (2 * (c₁ / cΓ) / s ^ 2) ^ r) := by
  intro rate u v F hline hlineD Y J
  letI parentDecidable (v : Fin (r + 1)) : Decidable (v ≠ root) :=
    @instDecidableNot _ (Classical.propDecidable (v = root))
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (r + 1)) => e.val.1)
    (fun e : ForestPair (Fin (r + 1)) => e.val.2) h.1.val
  let hc : G.Connected := (wickSpanningTrees_isTree h.1.property).connected
  let key := jetKernelOneStepParentLineIndex h.1.val h.1.property root
  let left (k : Fin h.1.val.toList.length) := jetKernelOneStepHistoryBlackEmbedding h.2.val k
  let right (k : Fin h.1.val.toList.length) := jetKernelOneStepHistoryWhiteEmbedding h.2.val k
  let rateBudget := 2 * (c₁ / cΓ) / s ^ 2
  have hRate : 0 ≤ rateBudget := by dsimp only [rateBudget]; positivity [S.line_pos, S.gram_pos]
  let E (L U : Fin q → JetLeg × Pt) (i j : Fin q) :=
    ((‖sineMarkUnitMatrix g.value s cΓ R a b L U i j‖ +
      ‖sineMarkUnitMatrix dg.value s (η * cΓ) R a b L U i j‖ : ℝ) : ℂ)
  let pair (v : {v : Fin (r + 1) // v ≠ root}) (x y : Pt) :=
    E (fun i => (l i, x)) (fun j => (m j, y)) (left (key v)) (right (key v)) *
      (Real.exp (κ * conditionalRGScaledEdgeLength s x y) : ℂ)
  have hpair_translate v t x y : pair v (x + t) (y + t) = pair v x y := by
    dsimp only [pair, E, sineMarkUnitMatrix]
    rw [sineWickCovariance_translate _ g.translate _ _ t (l (left (key v)), x) (m (right (key v)), y),
      sineWickCovariance_translate _ dg.translate _ _ t (l (left (key v)), x) (m (right (key v)), y)]
    simp only [conditionalRGScaledEdgeLength, Prod.fst_add, Prod.snd_add, Int.cast_add,
      add_sub_add_right_eq_sub]
  have hpair v x y : ‖pair v x y‖ =
      (‖sineMarkUnitMatrix g.value s cΓ R a b (fun i => (l i, x)) (fun j => (m j, y))
          (left (key v)) (right (key v))‖ +
        ‖sineMarkUnitMatrix dg.value s (η * cΓ) R a b (fun i => (l i, x)) (fun j => (m j, y))
          (left (key v)) (right (key v))‖) * Real.exp (κ * conditionalRGScaledEdgeLength s x y) := by
    dsimp only [pair, E]
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_nonneg _)]
  let row (y : Y) (v : {v : Fin (r + 1) // v ≠ root}) (t : Pt) : ℝ :=
    let z := jetKernelOneStepParentEndpoints d h root pivot y v t
    ‖pair v z.1.2 z.2.2‖
  have hrows y v : Summable (row y v) ∧ (∑' t, row y v t) ≤ rateBudget := by
    let C (u v' : JetLeg × Pt) := pair v u.2 v'.2
    have ht t (u v' : JetLeg × Pt) : C (u.1, u.2 + t) (v'.1, v'.2 + t) = C u v' :=
      hpair_translate v t u.2 v'.2
    let i := left (key v)
    let j := right (key v)
    obtain ⟨hlineS, hlineS'⟩ := hline i j
    obtain ⟨hlineT, hlineT'⟩ := hlineD i j
    obtain ⟨hs, hsum⟩ := sineMarkUnitMatrix_commonLine_mass g.value dg.value S.scale_pos
      S.gram_pos hη hR a b l m i j hlineS hlineS' hlineT hlineT'
    let W (x : Pt) :=
      (‖sineMarkUnitMatrix g.value s cΓ R a b (fun k => (l k, x)) (fun k => (m k, 0)) i j‖ +
        ‖sineMarkUnitMatrix dg.value s (η * cΓ) R a b (fun k => (l k, x)) (fun k => (m k, 0)) i j‖) *
        jetKernelOneStepLineWeight rate s x
    have hpoint (x : Pt) : ‖pair v x 0‖ ≤ W x := by
      rw [hpair]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using sourceWickEdgeWeight_le_lineWeight κ s hκ S.scale_pos.le x 0)
        (by positivity)
    have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hpoint
    have hsum' := (hs'.tsum_le_tsum hpoint hs).trans hsum
    have hrow := jetKernelOneStepParentRow_summable d C ht 0 1 rateBudget
      (fun _ _ => by simpa [C, jetKernelOneStepLineWeight] using hs')
      (fun _ _ => by simpa [C, jetKernelOneStepLineWeight] using hsum')
      root pivot h y v
    have he : jetKernelOneStepParentRow d C 0 1 root pivot h y v = row y v := by
      funext t
      simp [row, jetKernelOneStepParentRow, C, jetKernelOneStepLineWeight]
    rw [he, one_pow, one_mul] at hrow
    exact hrow
  let Q : Y × {x : Fin (r + 1) → Pt // x root = 0} → ℝ := fun (y, x) =>
    (250 * η) * (∏ i, A i (y i)) *
      ∏ v, row y v (x.val v.val - x.val (renormalizedAnchorParent G hc root v))
  have hQ : ∀ z, 0 ≤ Q z := fun ⟨y, x⟩ =>
    mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => hA i _)))
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have hsumQ := jetKernelOneStep_graph_spatial_sum G hc root A B hA hAs hB row
    (fun _ => rateBudget) (fun _ => hRate)
    (fun _ _ _ => norm_nonneg _) (fun y v => (hrows y v).1) (fun y v => (hrows y v).2)
    (250 * η) (by positivity) Q hQ (fun _ _ => le_rfl)
  have hpoint (y : Y) (x : {x : Fin (r + 1) → Pt // x root = 0}) : J (y, x) ≤ ENNReal.ofReal (Q (y, x)) := by
    let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm (y, x)).val
    let L i := (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
    let U j := (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
    let C := sineMarkUnitMatrix g.value s cΓ R a b L U
    let dC := sineMarkUnitMatrix dg.value s cΓ R a b L U
    let w (k : Fin h.1.val.toList.length) :=
      Real.exp (κ * conditionalRGScaledEdgeLength s
        (wickLineSites h.2.val (fun j => (z j).2) k).1
        (wickLineSites h.2.val (fun j => (z j).2) k).2)
    have hJ : wickSineNormalizedMarkMass d h C dC N ≤
        ENNReal.ofReal (250 * η * ‖contractionCovarianceProduct (E L U) h.2.val‖) :=
      wickHistory_sineNormalizedMarks_integral_le S T hS hT hR hη d h a b L U N hN
    have hw := jetKernelOneStep_parent_row_product h.1.val h.1.property root h.2.val (E L U) w
    have he (v : {v : Fin (r + 1) // v ≠ root}) :
        ‖E L U (left (key v)) (right (key v))‖ * w (key v) =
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
      dsimp only [E]
      rw [Complex.norm_real, Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      rfl
    change ENNReal.ofReal ((∏ i, A i (y i)) * ∏ k, w k) *
      wickSineNormalizedMarkMass d h C dC N ≤ _
    refine (mul_le_mul_right hJ _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (Finset.prod_nonneg fun i _ => hA i _) (by positivity))]
    congr 1
    unfold Q
    calc
      _ = 250 * η * (∏ i, A i (y i)) *
          (‖contractionCovarianceProduct (E L U) h.2.val‖ * ∏ k, w k) := by ring
      _ = _ := by
        rw [hw]
        congr 1
        apply Finset.prod_congr
        · ext v
          simp only [Finset.mem_univ]
        · intro v _
          exact he v
  calc
    _ ≤ ∑' z, ENNReal.ofReal (Q z) := ENNReal.tsum_le_tsum (fun ⟨y, x⟩ => hpoint y x)
    _ = ENNReal.ofReal (∑' z, Q z) :=
      (ENNReal.ofReal_tsum_of_nonneg hQ hsumQ.1).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      refine hsumQ.2.trans_eq ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
        Fintype.card_fin, Fintype.card_unique, Nat.add_sub_cancel]
      rfl

end TiltedIsing.Impl.RG.Packet3
