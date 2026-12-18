-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickSpatial
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialSampledWick
public import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSineWickAverage

import TiltedIsing.Impl.RG.JetKernelOneStepPrimitiveGluing
import TiltedIsing.Impl.RG.CommonSignedTreeBoundsKernelSpatialNetworkGeometry
import Mathlib.Tactic

/-! # Absolute masses of centered Wick rows -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Classical
open scoped BigOperators ENNReal

variable {r q n : ℕ}

/-- Relative child configurations and their centers, with the root center pinned. -/
abbrev WickCenteredCoordinates
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length) :=
  JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := Pt) d pivot ×
    {x : Fin (r + 1) → Pt // x root = 0}

/-- The signed channel evaluated at the centers after the sine differences.
The leg labels for the covariance are fixed before the position sum. -/
@[expose] noncomputable def wickCenteredRow
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (g : (JetLeg × Pt) → (JetLeg × Pt) → ℂ)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (K : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℂ)
    (u : WickCenteredCoordinates d root pivot) : ℂ :=
  let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
  let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
    sineWickCovariance g (a i) (b j)
      (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
      (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
  (∏ i, K i (u.1 i)) * renormalizedVertexBBFChannel d E h.1.val h.2.val

/-- Sum the moduli of the grouped rows with the joined spatial cost.
Line and Gram bounds use the same per-slot factors, so each displaced
or differentiated contracted occurrence supplies its scale factor once. -/
theorem wickCenteredRow_joinedMass_le_of_rows
    {p : Fin 2 → ℝ × ℝ} {g : JetKernelOneStepPairingData p} {κ s c₁ cΓ R : ℝ}
    (S : JetKernelTreeShellControl g (κ * Real.sqrt (Real.sqrt 2)) s c₁ cΓ)
    (hS : S.HasDisplacementBound R) (hκ : 0 ≤ κ) (hR : 0 ≤ R)
    (d : GaussianOccurrenceFamily (Fin (r + 1)) (q + q + n))
    (h : JetKernelOneStepWickHistories d.blackVertex d.whiteVertex)
    (root : Fin (r + 1)) (pivot : (i : Fin (r + 1)) → Fin (d.words i).length)
    (a b : Fin q → Option (Fin 2)) (l m : Fin q → JetLeg)
    (K : (i : Fin (r + 1)) →
      {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0} → ℂ)
    (N : Fin (r + 1) → ℝ) :
    let f i := (a i).elim 1 (fun _ => R) * s ^ (l i).2.order
    let f' j := (b j).elim 1 (fun _ => R) * s ^ (m j).2.order
    (∀ i j,
      let F (x : Pt) := ‖sineWickCovariance g.value (a i) (b j) (l i, x) (m j, 0)‖ *
        jetKernelOneStepLineWeight (κ * Real.sqrt (Real.sqrt 2)) s x
      Summable F ∧ (∑' x, F x) ≤ (c₁ / s) * f i * f' j) →
    let A i (y : {y : Fin (d.words i).length → JetLeg × Pt // (y (pivot i)).2 = 0}) :=
      Real.exp (κ * wickSpatialLength (wickSpatialSites s (fun k => (y.val k).2))) * ‖K i y‖
    (∀ i, Summable (A i)) → (∀ i, ∑' y, A i y ≤ N i) →
    let P (u : WickCenteredCoordinates d root pivot) :=
      let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
      Real.exp (κ * joinedWickSpatialCost d h.2.val (fun k => (z k).2) s) *
        ‖wickCenteredRow d h root pivot g.value a b l m K u‖
    Summable P ∧ (∑' u, P u) ≤
      (cΓ * s) ^ (q - r) * (c₁ / s) ^ r *
        ((∏ i, f i) * ∏ j, f' j) * ∏ i, N i := by
  intro f f' hline A hAs hN P
  have hpos i y : 0 ≤ A i y := mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)
  have hB i j : 0 ≤ (c₁ / s) * f i * f' j :=
    (tsum_nonneg (fun x => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))).trans
      (hline i j).2
  obtain ⟨hconv, hsum⟩ := wickHistory_sineSpatialMass_le_of_rows S hS hκ hR d h root pivot
    a b l m (fun i j => (c₁ / s) * f i * f' j) hB hline A N hpos hAs hN
  have he (u : WickCenteredCoordinates d root pivot) :
      P u =
        let z := ((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm u).val
        let E : Matrix (Fin q) (Fin q) ℂ := fun i j =>
          sineWickCovariance g.value (a i) (b j)
            (l i, (z (Fin.castAdd n (Fin.castAdd q i))).2)
            (m j, (z (Fin.castAdd n (Fin.natAdd q j))).2)
        (∏ i, A i (u.1 i)) * (‖renormalizedVertexBBFChannel d E h.1.val h.2.val‖ *
          ∏ k, Real.exp (κ * conditionalRGScaledEdgeLength s
            (wickLineSites h.2.val (fun j => (z j).2) k).1
            (wickLineSites h.2.val (fun j => (z j).2) k).2)) := by
    have hchild (i : Fin (r + 1)) :
        wickSpatialLength (wickSpatialSites s (fun j =>
          (((jetKernelOneStepSpatialEquiv (L := JetLeg) (X := Pt) d root pivot).symm
            u).val ((d.words i).get j)).2)) =
          wickSpatialLength (wickSpatialSites s (fun j => ((u.1 i).val j).2)) := by
      obtain ⟨y, x⟩ := u
      simp_rw [jetKernelOneStepSpatialEquiv_symm_word]
      exact wickSpatialLength_sites_translate s _ _
    dsimp only [P, wickCenteredRow, A]
    simp only [joinedWickSpatialCost, mul_add, Finset.mul_sum, Real.exp_add, Real.exp_sum,
      norm_mul, norm_prod, Finset.prod_mul_distrib]
    simp_rw [hchild]
    ac_rfl
  have hp := funext he
  refine ⟨hp.symm ▸ hconv, ?_⟩
  rw [hp]
  refine hsum.trans_eq ?_
  have hlen := (renormalizedVertexBBF_residual_degree h.1.property h.2.val).1
  let k := h.1.val.toList.length
  have hk : k ≤ q := contractionHistory_le h.2.val
  have hfac := wickHistory_slotFactor_product h.2.val hk f f'
  change ((cΓ * s) ^ (q - r) * ((∏ i, f _) * ∏ j, f' _)) *
    (∏ i, N i) * (∏ i : Fin k, c₁ / s * f _ * f' _) = _
  have hlineFactor :
      (∏ i : Fin k, c₁ / s * f (jetKernelOneStepHistoryBlackEmbedding h.2.val i) *
        f' (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)) =
        (c₁ / s) ^ k * ∏ i : Fin k, f (jetKernelOneStepHistoryBlackEmbedding h.2.val i) *
          f' (jetKernelOneStepHistoryWhiteEmbedding h.2.val i) := by
    simp_rw [mul_assoc (c₁ / s)]
    rw [Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hlineFactor]
  calc
    _ = (cΓ * s) ^ (q - r) * (c₁ / s) ^ k *
        ((∏ i : Fin k, f (jetKernelOneStepHistoryBlackEmbedding h.2.val i) *
          f' (jetKernelOneStepHistoryWhiteEmbedding h.2.val i)) *
          ((∏ i, f (contractionResidualBlack h.2.val i)) *
            ∏ j, f' (contractionResidualWhite h.2.val j))) * ∏ i, N i := by ring
    _ = _ := by rw [hfac, show k = r from hlen]

end TiltedIsing.Impl.RG.Packet3
