-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedSecondResolvedTreeMoment
public import TiltedIsing.Impl.Reference.GMT17PrintedSecondWickOrders
import all TiltedIsing.Impl.Reference.GMT17PrintedSecondWickOrders
import Mathlib.Tactic

/-! # Parent Wick majorants for absolute coefficient envelopes -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open Classical GMT17Native TiltedIsing.Impl.RG
open scoped ENNReal

private theorem planeSecondWickMass_le_tuple_of_resolved_tree_bound (K : PlaneKernel)
    (z : ℂ) {s d : ℕ} (R : ℝ) (hR : 0 ≤ R) (M : Position → ℝ)
    (w : RootedTopWord d) (D : PlaneWickDatum (s + 1) d)
    (ht :
      let S := planeTopDatumSupport D w.val
      ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 1 z) D w.val‖ *
          ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S) ^ 1) ≤
        ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) *
          (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i) ^ 1)) *
          ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
            ∏ k : Fin s, firstTreeSupportEdge
              (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
              (S (firstTreeLabelledParent T k)) (S k.succ)) :
    let V := ((planeTopRestoredDatum_byWords (s + 1) d).symm
      (planeTopRestoreDatum Subtype.val (w, D))).1
    planeSecondWickMass K z s d (w, D) ≤
      planeMarkedTuple K R M V / ((s + 1).factorial : ℝ≥0∞) := by
  intro V
  let S := planeTopDatumSupport D w.val
  let c (i : Fin (s + 1)) := K (D.degree i) (fun j => planeDatumLeg D w.val ⟨i, j⟩)
  have hP := ht
  let Tmass := ∑ T : {T : Finset (ForestPair (Fin (s + 1))) // T ∈ wickSpanningTrees},
    ∏ k : Fin s, firstTreeSupportEdge
      (fun x y => ENNReal.ofReal (M (x.1 - y.1) + M (y.1 - x.1)))
      (S (firstTreeLabelledParent T k)) (S k.succ)
  let F := ((s + 1).factorial : ℝ≥0∞)⁻¹
  let P := ENNReal.ofReal ‖planeConnectedPfaffian (planeCovariance 1 z) D w.val‖
  let Q := ENNReal.ofReal (planeTopSupportMoment (Finset.univ.biUnion S))
  have hprod : ENNReal.ofReal (R ^ Fintype.card (PlaneSlot D.degree)) =
      ∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => pow_nonneg hR _),
      Finset.prod_pow_eq_pow_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
  dsimp only at hP
  simp only [pow_one, hprod] at hP
  change P * Q ≤ _ * _ * Tmass at hP
  have hMark : 1 ≤ ∑ i, planeTopOriginMark (S i) := bareTuple_origin_le D w.val w.property
  change F * _ * Q ≤ _
  calc
    _ ≤ F * (P * ∏ j, ENNReal.ofReal ‖c j‖) * Q :=
      mul_le_mul' (mul_le_mul' le_rfl (planeWickTerm_norm_le_of_K K z w D)) le_rfl
    _ = F * ((P * Q) * ∏ j, ENNReal.ofReal ‖c j‖) := by ac_rfl
    _ ≤ F * ((((∏ i, ENNReal.ofReal (R ^ (2 * (D.degree i + 1)))) *
        (∏ i, ENNReal.ofReal (planeTopSupportMoment (S i)))) *
          Tmass) * (∏ i, ENNReal.ofReal ‖c i‖)) :=
      mul_le_mul' le_rfl (mul_le_mul' hP le_rfl)
    _ = F * ((∏ i, planeWordMomentActivity K R 1 (V i)) * Tmass) := by
      have he (i : Fin (s + 1)) : planeWordMomentActivity K R 1 (V i) =
          ENNReal.ofReal (R ^ (2 * (D.degree i + 1))) *
          ENNReal.ofReal (planeTopSupportMoment (S i)) * ENNReal.ofReal ‖c i‖ := by
        unfold planeWordMomentActivity
        change ENNReal.ofReal (R ^ (2 * (D.degree i + 1)) * planeTopSupportMoment (S i) ^ 1) *
            ‖c i‖ₑ = _
        rw [pow_one, ENNReal.ofReal_mul (pow_nonneg hR _), ofReal_norm]
      simp only [he, Finset.prod_mul_distrib]
      ac_rfl
    _ ≤ F * ((∏ i, planeWordMomentActivity K R 1 (V i)) * Tmass) *
        ∑ i, planeTopOriginMark (S i) := le_mul_of_one_le_right' hMark
    _ = _ := by
      simp only [planeMarkedTuple, firstTreePatternTupleWeight, firstTreePatternUnrootedTerm,
        ← Finset.mul_sum, div_eq_mul_inv, F, Tmass,
        show ∀ i, planeTopBareVertexSupport (V i) = S i from fun _ => rfl]
      ac_rfl

/-- The full marked Wick order estimate also bounds positive
coefficient envelopes of resolved preparations. The connected
Pfaffian itself handles repeated fast occurrences, and the envelope
may assign positive mass to repeated retained occurrences. -/
theorem planeSecondWickMass_order_le_resolved :
    ∃ R : ℝ, 1 ≤ R ∧ ∃ M : Position → ℝ, Summable M ∧ (∀ x, 0 ≤ M x) ∧
      ∀ (K : PlaneKernel) (z : ℂ), ‖z‖ ≤ 1 / 2 →
        ∀ s d : ℕ, d ≤ 1 →
          (∑' i, planeSecondWickMass K z s d i) ≤ planeMarkedOrder K R 1 M s := by
  obtain ⟨R, hR, M, hM, hM₀, H⟩ := planeConnectedPfaffian_powerMoment_tree_bound_resolved 1 1
    (ρ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨16 * R, by linarith, M, hM, hM₀, fun K z hz s d hd => ?_⟩
  exact planeSecondWickMass_order_le_of_tree_bound K z hd R (by linarith) M
    (fun w D => planeSecondWickMass_le_tuple_of_resolved_tree_bound K z R (by linarith) M w D
      (H z hz D w.val))

end TiltedIsing.Impl.Reference.GMT17Printed
