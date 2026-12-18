-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.NativeUVInputC3PlanarLineMass
public import TiltedIsing.Impl.Reference.NativeUVInputC3MixedHistoryIntegrability
import all TiltedIsing.Impl.RG.JetKernelPropagatorMarksWickIntegratedHistory
import TiltedIsing.Impl.RG.ReferencePlanarHistoryLineProduct
import TiltedIsing.Impl.RG.ReferencePlanarCentralTreeChart
import TiltedIsing.Impl.RG.ReferencePlanarNoncentralTreeMass

/-! # The weighted product of planar selected lines in rooted coordinates -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- Integrating the selected line product on the whole plane pays one
inverse shell scale per tree edge, uniformly in the incoming offsets. -/
theorem nativeUVC3PlanarHistoryLines_weightedMass :
    ∃ κ₀ B : ℝ, 0 < κ₀ ∧ 0 < B ∧
      ∀ {b q n : ℕ} (a : GaussianOccurrenceFamily (Fin (b+1)) (q+q+n))
      (H : JetKernelOneStepWickHistories a.blackVertex a.whiteVertex)
      (h : ℕ) (root : Fin (b+1)) (χ ψ : Fin q → Bool) (x y : Fin q → ℝ × ℝ)
      (κ : ℝ), κ ≤ κ₀ →
      let I := {i : Fin (b+1) // i ≠ root}
      let ex (z : I → ℝ × ℝ) (i : Fin (b+1)) := if hi : i ≠ root then z ⟨i, hi⟩ else 0
      let A z i := x i + ex z (a.blackVertex i)
      let Y z i := y i + ex z (a.whiteVertex i)
      let ib := jetKernelOneStepHistoryBlackEmbedding H.2.val
      let iw := jetKernelOneStepHistoryWhiteEmbedding H.2.val
      let W (i l : Fin q) (v : ℝ × ℝ) :=
        if χ i = ψ l then ENNReal.ofReal (referenceUV_steinerEdgeWeight κ v 0 *
          ‖shellInverseFourierInterpolation (nativeUVC3ShellPropagator (h+1 : ℕ) (χ i)) (-v)‖)
        else 0
      (∫⁻ z : I → ℝ × ℝ, ∏ k : Fin H.1.val.toList.length,
        W (ib k) (iw k) (A z (ib k) - Y z (iw k))) ≤
        ENNReal.ofReal (B * (2 : ℝ)^(-((h+1 : ℕ) : ℤ)))^H.1.val.toList.length := by
  classical
  obtain ⟨κ₀, C, hκ, hC, HC⟩ := nativeUVC3PlanarLine_weightedMass
  refine ⟨κ₀, C, hκ, hC, ?_⟩
  intro b q n a H h root χ ψ x y κ hκ' I ex A Y ib iw W
  let S := H.1.val
  let k := jetKernelOneStepParentLineIndex S H.1.property root
  let G := forestEdgeSetGraph (fun e : ForestPair (Fin (b+1)) => e.1.1) (fun e => e.1.2) S
  let hG := (wickSpanningTrees_isTree H.1.property).connected
  let p := renormalizedAnchorParent G hG root
  let r (i : Fin (b+1)) := G.dist i root
  let d (i : I) := x (ib (k i)) - y (iw (k i))
  let fwd (i : I) := decide (a.blackVertex (ib (k i)) = i.val)
  let D (z : I → ℝ × ℝ) (i : I) := if fwd i then z i + (d i - ex z (p i))
    else ex z (p i) + (d i - z i)
  letI : (volume : Measure (ℝ × ℝ)).IsNegInvariant := by
    constructor
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (Measure.measurePreserving_neg (volume : Measure ℝ))).map_eq
  have hr (i : Fin (b+1)) (hi : i ≠ root) : r root < r i := by
    unfold r
    rw [SimpleGraph.dist_self]
    exact hG.pos_dist_of_ne hi
  have hD : MeasurePreserving D (volume : Measure (I → ℝ × ℝ)) volume := by
    rw [volume_pi]
    exact referencePlanar_measurePreserving_orientedTreeCoordinates volume root 0 r hr p
      (renormalizedAnchorParent_decreases G hG root) d fwd
  let Φ (i : I) := W (ib (k i)) (iw (k i))
  have hΦ (i : I) : Measurable (Φ i) := by
    unfold Φ W
    split
    · have hW : Continuous (fun v : ℝ × ℝ => referenceUV_steinerEdgeWeight κ v 0) := by
        unfold referenceUV_steinerEdgeWeight
        fun_prop
      exact (hW.mul (nativeUVC3PlanarLine_continuous_integrable (h+1 : ℕ) _).1.norm).measurable.ennreal_ofReal
    · exact measurable_const
  have hline (z : I → ℝ × ℝ) :
      (∏ l : Fin S.toList.length, W (ib l) (iw l) (A z (ib l) - Y z (iw l))) =
      ∏ i : I, Φ i (D z i) := by
    symm
    apply Fintype.prod_equiv k
    intro i
    let u : Fin (q+q+n) → ℝ × ℝ := Fin.addCases (Fin.addCases x y) (fun _ => 0)
    have hz : ex z i.val = z i := by simp [ex, i.property]
    apply congrArg (Φ i)
    symm
    have h := referencePlanar_historyLine_displacement a H root u (ex z) i
    simp only [u, Fin.addCases_left, Fin.addCases_right] at h
    change A z (ib (k i)) - Y z (iw (k i)) =
      (if a.blackVertex (ib (k i)) = i.val then ex z i.val + (d i - ex z (p i))
       else ex z (p i) + (d i - ex z i.val)) at h
    rw [h, hz]
    unfold D fwd
    by_cases hi : a.blackVertex (ib (k i)) = i.val <;> simp only [hi, decide_true,
      decide_false, if_pos, if_neg, Bool.false_eq_true, not_false_eq_true]
  let Φprod (z : I → ℝ × ℝ) := ∏ i, Φ i (z i)
  have hm : Measurable Φprod := Finset.measurable_prod _ fun i _ => (hΦ i).comp (measurable_pi_apply i)
  have hbound (i : I) : (∫⁻ z, Φ i z) ≤ ENNReal.ofReal (C * (2 : ℝ)^(-((h+1 : ℕ) : ℤ))) := by
    unfold Φ W
    split
    · exact (HC (h+1 : ℕ) (by positivity) _ κ hκ').2
    · simp
  change (∫⁻ z : I → ℝ × ℝ, ∏ l : Fin S.toList.length,
    W (ib l) (iw l) (A z (ib l) - Y z (iw l))) ≤ _
  rw [show (fun z : I → ℝ × ℝ => ∏ l : Fin S.toList.length,
    W (ib l) (iw l) (A z (ib l) - Y z (iw l))) = fun z => ∏ i : I, Φ i (D z i) from funext hline]
  change (∫⁻ z, Φprod (D z)) ≤ _
  rw [hD.lintegral_comp hm]
  unfold Φprod
  rw [volume_pi, referencePlanar_lintegral_pi_prod volume Φ hΦ]
  refine (Finset.prod_le_prod' (fun i _ => hbound i)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_congr k, Fintype.card_fin]

end TiltedIsing.Impl.Reference
