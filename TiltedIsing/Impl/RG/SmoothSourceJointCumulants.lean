-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgBulkSourceCarrier
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! # Joint directions in the physical source functional

See the proof of Proposition 5.56 [`prop:smooth-source-cumulants`]. The differentiated source marks
are labeled independently and the same edge may occur at any number
of marks.
-/

public section

open Filter
open scoped BigOperators Topology

namespace TiltedIsing.Impl.RG

variable {ν : TiltedIsing.Impl.Transfer.StationaryErgodicLozengeLaw}

/-- The finite-source derivative in different edge profiles is the
weighted joint cumulant sum, with all coincident choices retained. -/
theorem smoothSource_jointDerivative_eq_weightedEdgeCumulants
    (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 1 ≤ m) (F : Finset CoefficientRgEdge)
    (A : Fin m → CoefficientRgEdge → ℂ) :
    iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val) =
      ∑ e : Fin m → {e : CoefficientRgEdge // e ∈ F},
        (∏ i, A i (e i).val) *
          (coefficientRgEdgeCumulant ν m (fun i => (e i).val) : ℂ) := by
  classical
  let D := iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0
  have hA : (fun i (e : {e : CoefficientRgEdge // e ∈ F}) => A i e.val) =
      (fun i => ∑ e : {e : CoefficientRgEdge // e ∈ F}, A i e.val • Pi.single e (1 : ℂ)) := by
    funext i e
    simp [Finset.sum_apply, Pi.single_apply, smul_eq_mul]
  change D.toMultilinearMap _ = _
  rw [hA]
  refine (D.toMultilinearMap.map_sum
    (fun i (e : {e : CoefficientRgEdge // e ∈ F}) => A i e.val • Pi.single e (1 : ℂ))).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  have hScale := D.toMultilinearMap.map_smul_univ (fun i => A i (e i).val)
    (fun i => Pi.single (e i) (1 : ℂ))
  rw [hScale, smul_eq_mul]
  congr 1
  exact (B.coefficient_is_source_derivative F m hm (fun i => (e i).val)
    (fun i => (e i).property)).symm.trans (B.cumulant_eq m hm _).symm

private theorem smoothSource_summable_product {E : Type*} {m : ℕ}
    (f : Fin m → E → ℝ) (hn : ∀ i x, 0 ≤ f i x) (hs : ∀ i, Summable (f i)) :
    Summable (fun e : Fin m → E => ∏ i, f i (e i)) := by
  induction m with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ m ih =>
    have hTail := ih (fun i => f i.succ) (fun i => hn i.succ) (fun i => hs i.succ)
    have hProd := (hs 0).mul_of_nonneg hTail (hn 0) (fun x => Finset.prod_nonneg fun i _ => hn i.succ (x i))
    let e : (Fin (m + 1) → E) ≃ E × (Fin m → E) := (Fin.insertNthEquiv (fun _ : Fin (m + 1) => E) 0).symm
    refine (e.summable_iff.mpr hProd).congr fun x => ?_
    change f 0 (x 0) * (∏ i : Fin m, f i.succ (x i.succ)) = _
    rw [Fin.prod_univ_succ]

/-- The coarse response bound gives absolute summability of the full
weighted joint edge cumulant, including tuples with repeated edges. -/
theorem smoothSource_jointEdgeCumulant_summable_norm
    (B : CoefficientRgBulkSourceResponseData ν) {m : ℕ} (hm : 2 ≤ m)
    (A : Fin m → CoefficientRgEdge → ℂ) (hA : ∀ i, Summable (fun e => ‖A i e‖)) :
    Summable (fun e : Fin m → CoefficientRgEdge =>
      ‖(∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)‖) := by
  have hWeight := (smoothSource_summable_product (fun i e => ‖A i e‖)
    (fun _ _ => norm_nonneg _) hA).mul_right ((Nat.factorial m : ℝ) * B.C ^ m)
  refine hWeight.of_nonneg_of_le (fun _ => norm_nonneg _) fun e => ?_
  rw [norm_mul, norm_prod, B.cumulant_eq m (by omega : 1 ≤ m) e]
  refine mul_le_mul_of_nonneg_left ((B.response_decay m hm e).trans ?_) (by positivity)
  have hDiam : 0 ≤ coefficientRgEdgeTupleDiameter e := by
    unfold coefficientRgEdgeTupleDiameter
    split
    · rfl
    · apply Finset.le_sup'_of_le _ (Finset.mem_univ
        ((⟨0, by omega⟩, ⟨0, by omega⟩) : Fin m × Fin m))
      exact Real.sqrt_nonneg _
  have hFactor : (1 + B.s₀ * coefficientRgEdgeTupleDiameter e) ^ (-(3 / 4 : ℝ)) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
      (le_add_of_nonneg_right (mul_nonneg B.s₀_pos.le hDiam))
      (by norm_num : -(3 / 4 : ℝ) ≤ 0)
  have hC := B.C_pos
  exact mul_le_of_le_one_right (by positivity) hFactor

/-- Removing the finite set of observed edges gives the full joint
cumulant series. Every tuple is eventually included, regardless of
coincidences among its entries. -/
theorem smoothSource_jointDerivative_tendsto_weightedEdgeCumulant
    (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖)) :
    Tendsto (fun F : Finset CoefficientRgEdge =>
      iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val))
      atTop (𝓝 (∑' e : Fin m → CoefficientRgEdge,
        (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ))) := by
  classical
  let f (e : Fin m → CoefficientRgEdge) :=
    (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)
  let tuples (F : Finset CoefficientRgEdge) : Finset (Fin m → CoefficientRgEdge) :=
    Fintype.piFinset fun _ => F
  have hCofinal : Tendsto tuples atTop atTop := by
    refine tendsto_atTop.2 fun E => ?_
    let S : Finset CoefficientRgEdge := E.biUnion fun e => Finset.univ.image e
    filter_upwards [eventually_ge_atTop S] with F hF
    intro e he
    exact Fintype.mem_piFinset.mpr fun i =>
      hF (Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hSum : HasSum f (∑' e, f e) :=
    (smoothSource_jointEdgeCumulant_summable_norm B hm A hA).of_norm.hasSum
  change Tendsto (fun E : Finset (Fin m → CoefficientRgEdge) => ∑ e ∈ E, f e)
    atTop (𝓝 (∑' e, f e)) at hSum
  refine (hSum.comp hCofinal).congr fun F => ?_
  rw [smoothSource_jointDerivative_eq_weightedEdgeCumulants B (by omega)]
  symm
  apply Finset.sum_bij (fun e _ => fun i => (e i).val)
  · intro e _
    exact Fintype.mem_piFinset.mpr fun i => (e i).property
  · intro e _ e' _ he
    exact funext fun i => Subtype.ext (congrFun he i)
  · intro e he
    exact ⟨fun i => ⟨e i, Fintype.mem_piFinset.mp he i⟩, Finset.mem_univ _, rfl⟩
  · intro e _
    rfl

/-- A comparison uniform over large finite source supports passes to
the physical joint cumulant, with the same bound and reference coefficient. -/
theorem smoothSource_jointEdgeCumulant_norm_sub_le_of_finiteSources
    (B : CoefficientRgBulkSourceResponseData ν)
    {m : ℕ} (hm : 2 ≤ m) (A : Fin m → CoefficientRgEdge → ℂ)
    (hA : ∀ i, Summable (fun e => ‖A i e‖)) (reference : ℂ) (error : ℝ)
    (hComp : ∀ᶠ F : Finset CoefficientRgEdge in atTop,
      ‖iteratedFDeriv ℂ m (B.sourceFunctional F).limit 0 (fun i e => A i e.val) -
        reference‖ ≤ error) :
    ‖(∑' e : Fin m → CoefficientRgEdge,
        (∏ i, A i (e i)) * (coefficientRgEdgeCumulant ν m e : ℂ)) -
      reference‖ ≤ error :=
  le_of_tendsto (((smoothSource_jointDerivative_tendsto_weightedEdgeCumulant B hm A hA).sub
    tendsto_const_nhds).norm) hComp

end TiltedIsing.Impl.RG
