-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentSampledFast
public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentFastOrder
public import TiltedIsing.Impl.Reference.GMT17NativeChartPairingTransport
import Mathlib.Tactic

/-! # Fast matrix entries at the original prepared slots -/

public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native TiltedIsing.Impl.RG TiltedIsing.Impl.RG.Packet3

private theorem cellSite_coord (α γ : Fin 4) (u : Position)
    (h : α.val % 2 = γ.val % 2) :
    chartChargeCoordinate α (chartCellSite γ u) = ((u.1 : ℝ), (u.2 : ℝ)) := by
  rcases u with ⟨a, b⟩
  unfold chartChargeCoordinate chartCellSite chartCellDisplacement chartCellMomentum
  simp only [Prod.mk_add_mk, Int.cast_add, Int.cast_sub, Int.cast_natCast, h]
  apply Prod.ext <;> dsimp <;> ring

/-- On the integer lattice the interpolated black–white entry is the
ordinary pairing of the checkerboard chart at zero derivative labels. -/
theorem preparedParentCellFastPairing_eq (D : InfraredShellData) {j : ℕ}
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin 4) (ha : α.val % 2 = 0) (hb : β.val % 2 = 1) (u v : Position) :
    ((chartCellCandidate D).pair h).value ((α, JetMultiIndex.zero), u)
      ((β, JetMultiIndex.zero), v) =
      if infraredLabelFlavor α = infraredLabelFlavor β then
        chartOrientedFourierLine j (KernelChart.z h) (infraredLabelFlavor α)
          (((u.1 : ℝ), (u.2 : ℝ)) - ((v.1 : ℝ), (v.2 : ℝ)))
      else 0 := by
  let g := ((chartCellCandidate D).pair h).value
  have hzrev : g ((β, JetMultiIndex.zero), v) ((α, JetMultiIndex.zero), u) = 0 := by
    simp [g, KernelChart.pair, jetKernelOneStepShellPairingData, jetKernelOneStepShellPairing, hb]
  have ht := chartCellCandidate_skew_pair_eq_plane_of_norm_lt_one D h hz α β u v
  change g ((α, JetMultiIndex.zero), u) ((β, JetMultiIndex.zero), v) -
    g ((β, JetMultiIndex.zero), v) ((α, JetMultiIndex.zero), u) =
      chartChargeCovariance j (KernelChart.z h) α β (chartCellSite α u) (chartCellSite β v) at ht
  rw [hzrev, sub_zero, ← chartChargeFourierLine_eq_plane_of_norm_lt_one j hz] at ht
  change g ((α, JetMultiIndex.zero), u) ((β, JetMultiIndex.zero), v) = _
  rw [ht]
  simp only [chartChargeFourierLine, ha, hb, and_self, ite_true, cellSite_coord _ _ _ rfl]

/-- Real inverse cell coordinates for a charge at a physical site. -/
@[expose] noncomputable def preparedParentChargeCellSite (α : Fin 4) (x : Position) : ℂ :=
  let r := chartChargeCoordinate α x
  ⟨r.1, r.2⟩

/-- Each original black–white point pair is the sum over two independent
sampled occurrences in the actual chart pairing. Fractional cell
positions and the chirality mask are included. -/
theorem preparedParentPhysicalFastEntry_hasSum (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin 4) (ha : α.val % 2 = 0) (hb : β.val % 2 = 1) (x y : Position) :
    let d := chartCellSamplingRadius D j
    let g := ((chartCellCandidate D).pair h).value
    HasSum (fun a : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      preparedParentCellSample d (preparedParentChargeCellSite α x) a.1 *
        preparedParentCellSample d (preparedParentChargeCellSite β y) a.2 *
        g ((α, JetMultiIndex.zero), (a.1 0, a.1 1))
          ((β, JetMultiIndex.zero), (a.2 0, a.2 1)))
      (chartChargeFourierLine j (KernelChart.z h) α β x y) := by
  intro d g
  by_cases hc : infraredLabelFlavor α = infraredLabelFlavor β
  · have hsum := preparedParentOrientedFast_hasSum D j hj (KernelChart.z h) hz
      (infraredLabelFlavor α) (preparedParentChargeCellSite α x) (preparedParentChargeCellSite β y)
    have ht : chartChargeFourierLine j (KernelChart.z h) α β x y =
        chartOrientedFourierLine j (KernelChart.z h) (infraredLabelFlavor α)
          (chartChargeCoordinate α x - chartChargeCoordinate β y) := by
      simp [chartChargeFourierLine, ha, hb, hc]
    rw [ht]
    refine hsum.congr_fun ?_
    intro a
    rw [show g ((α, JetMultiIndex.zero), (a.1 0, a.1 1))
      ((β, JetMultiIndex.zero), (a.2 0, a.2 1)) = _ from
        preparedParentCellFastPairing_eq D h hz α β ha hb _ _, ite_eq_left hc]
  · simp only [chartChargeFourierLine, hc, ite_false]
    refine (hasSum_zero : HasSum (fun _ : (Fin 2 → ℤ) × (Fin 2 → ℤ) => (0 : ℂ)) 0).congr_fun ?_
    intro a
    rw [show g ((α, JetMultiIndex.zero), (a.1 0, a.1 1))
      ((β, JetMultiIndex.zero), (a.2 0, a.2 1)) = _ from
        preparedParentCellFastPairing_eq D h hz α β ha hb _ _, ite_eq_right hc, mul_zero]

/-- Keep the native Majorana coefficient and every point displacement
inside the sampled charge component of the same prepared field. -/
@[expose] noncomputable def preparedParentSampledFastField (D : InfraredShellData)
    (j : ℕ) (α : Fin 4) (F : PlaneField) (u : Fin 2 → ℤ) : ℂ :=
  F.sum fun v c =>
    c * chartMajoranaInverseEntry v.2 α *
      preparedParentCellSample (chartCellSamplingRadius D j) (preparedParentChargeCellSite α v.1) u

/-- The matrix entry of the signed printed forest equals the chart
pairing summed over the two sampled prepared fields. The two field
differences can stay inside this entry before it enters a residual
determinant or a marked tree edge. -/
theorem preparedParentChargeFastEntry_hasSum (D : InfraredShellData) {j : ℕ} (hj : 1 ≤ j)
    (h : Hist j) (hz : ‖KernelChart.z h‖ < 1)
    (α β : Fin 4) (ha : α.val % 2 = 0) (hb : β.val % 2 = 1) (F G : PlaneField) :
    let g := ((chartCellCandidate D).pair h).value
    HasSum (fun a : (Fin 2 → ℤ) × (Fin 2 → ℤ) =>
      preparedParentSampledFastField D j α F a.1 * preparedParentSampledFastField D j β G a.2 *
        g ((α, JetMultiIndex.zero), (a.1 0, a.1 1)) ((β, JetMultiIndex.zero), (a.2 0, a.2 1)))
      (planeFieldCovariance (chartNativeFourierLine j (KernelChart.z h))
        (preparedParentChargeComponent α F) (preparedParentChargeComponent β G)) := by
  classical
  intro g
  rw [preparedParentChargeComponent_pairing j _ hz]
  let d := chartCellSamplingRadius D j
  let c (v : Leg) := F v * chartMajoranaInverseEntry v.2 α
  let d' (w : Leg) := G w * chartMajoranaInverseEntry w.2 β
  let p (v : Leg) := preparedParentCellSample d (preparedParentChargeCellSite α v.1)
  let q (w : Leg) := preparedParentCellSample d (preparedParentChargeCellSite β w.1)
  let l (a : (Fin 2 → ℤ) × (Fin 2 → ℤ)) :=
    g ((α, JetMultiIndex.zero), (a.1 0, a.1 1)) ((β, JetMultiIndex.zero), (a.2 0, a.2 1))
  have ht (v w : Leg) :
      HasSum (fun a => c v * d' w * (p v a.1 * q w a.2 * l a))
        (c v * d' w * chartChargeFourierLine j (KernelChart.z h) α β v.1 w.1) :=
    (preparedParentPhysicalFastEntry_hasSum D hj h hz α β ha hb v.1 w.1).mul_left _
  have hs := hasSum_sum (s := F.support) (fun v _ =>
    hasSum_sum (s := G.support) (fun w _ => ht v w))
  apply hs.congr_fun
  intro a
  symm
  change (∑ v ∈ F.support, ∑ w ∈ G.support, c v * d' w * (p v a.1 * q w a.2 * l a)) =
    (∑ v ∈ F.support, c v * p v a.1) * (∑ w ∈ G.support, d' w * q w a.2) * l a
  rw [Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
