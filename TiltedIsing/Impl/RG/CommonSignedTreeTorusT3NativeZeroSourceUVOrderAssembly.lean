-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVOrderComparison
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVPlanarOrders
public import TiltedIsing.Impl.RG.CommonSignedTreeTorusT3NativeZeroSourceUVRootedRows
import all TiltedIsing.Impl.Transfer.DeletedDeterminantComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-! # From rooted ultraviolet histories to the physical connected orders -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Filter Grassmann Lozenge Transfer Weak51
open scoped Classical ENNReal Topology

noncomputable section

/-- Compare the actual zero-source UV site orders with the independently
contracted planar orders. The three masses are on the original rooted
history carriers. The factor of the torus volume comes from exact
root apportionment at each connected order. -/
theorem physicalT3_nativeUVOrderComparison_of_shortEquiv
    {W : CoefficientRgCompactLiquidWeightSet} {support b : ℝ} {s : {x : ℝ // 0 < x}}
    (P : VacuumPacketOneMember W support s b) (i : W.weights)
    (z : DressedSourceParameter (P.fast i).s₀.val (P.fast i).bStar)
    {Ξ : Type} [TopologicalSpace Ξ] (D : RGAdmissible Ξ)
    (β : ℝ) (hβ : β ∈ D.betaRange) (ξ : Ξ) (hξ : ξ ∈ D.parameterRange)
    {T : RGTorusShape} (hT : T ∈ D.tori) (G : CoefficientRgSampledPhysicalGrid T)
    (frame : LastModeMovingCoordinates T G.twist) (hf : frame.family = P.fast i)
    (hz : hf ▸ frame.member = z) (r : ℝ) (hr : r ≠ 0) :
    let O := P.O i z
    let cut := P.cut i
    let cov := physicalTorusUVEffectiveSiteCovariance G frame O cut r G.sites 0
    let line := physicalVacuumNativeLatticeRow (P.fast i) z O 0
    let torusInput {k : ℕ} (u : Fin (k+1) → RGTorusPattern T) (v : Fin (k+1)) :
        TorusFirstTreesInput T (∅ : Finset (RGTorusEdgeOrbit T)) := .inl (u v)
    let A k := Σ u : Fin (k+1) → RGTorusPattern T, VacuumTorusTupleHistory (torusInput u)
    let B k := Σ u : Fin (k+1) → TorusFirstTreesPlanarInput, VacuumBarePlanarHistory u
    let a k (h : A k) := let cells := witnessFirstStepVacuumCells ⟨k,torusInput h.1⟩
      if (0 : HexCoord ⧸ rgPeriodLattice T.basis) ∈ cells then
        physicalTorusOuterHistoryRow D β ξ hT cut G.twist 0 cov 0 ∅ ⟨torusInput h.1,h.2⟩ /
          (cells.card : ℂ)
      else 0
    let b k (h : B k) := physicalT3NativeUVPlanarRootedRow D β ξ i.val line h.1 h.2
    ∀ (p : (k : ℕ) → A k → Prop) (q : (k : ℕ) → B k → Prop)
      (e : ∀ k, {h // p k h} ≃ {h // q k h}),
    (∀ k, (∑' h, ENNReal.ofReal ‖b k h‖) ≠ ⊤) →
    ∀ (M L R : ℝ), 0 ≤ M → 0 ≤ L → 0 ≤ R →
    (∑' h : Σ k, {h // p k h}, ENNReal.ofReal ‖a h.1 h.2.val - b h.1 (e h.1 h.2).val‖) ≤
      ENNReal.ofReal M →
    (∑' h : Σ k, A k, if p h.1 h.2 then 0 else ENNReal.ofReal ‖a h.1 h.2‖) ≤
      ENNReal.ofReal L →
    (∑' h : Σ k, B k, if q h.1 h.2 then 0 else ENNReal.ofReal ‖b h.1 h.2‖) ≤
      ENNReal.ofReal R →
    let order := physicalTorusUVSiteLogOrder D β ξ hT G frame O cut r G.sites
      (0 : CoefficientRgFiniteSource (∅ : Finset CoefficientRgEdge)) 0
    let bulk := physicalT3NativeUVPlanarOrder D β ξ i.val line
    let diff k := ‖order k - (rgTorusVolume T : ℂ) * bulk k‖
    Summable diff ∧ (∑' k, diff k) ≤ (rgTorusVolume T : ℝ) * (M + L + R) := by
  intro O cut cov line torusInput A B a b p q e hb M L R hM hL hR hShort hLeft hRight
    order bulk diff
  have hA (k : ℕ) : (∑' h, ENNReal.ofReal ‖a k h‖) ≠ ⊤ := by
    as_aux_lemma =>
      rw [tsum_fintype]
      exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top
  have h := nativeUV_orderDifference_of_shortEquiv a b p q e hA hb M L R hM hL hR hShort
    hLeft hRight
  dsimp only at h
  have hzero : order 0 = 0 := by
    unfold order physicalTorusUVSiteLogOrder firstSourceOrdinaryLogCoefficient
    simp
  have hTorus (k : ℕ) : order (k+1) = (rgTorusVolume T : ℂ) * (∑' h, a k h) := by
    as_aux_lemma =>
      rw [tsum_fintype, Fintype.sum_sigma]
      exact physicalT3_nativeUVVacuumOrder_eq_rootedRows_on_member P i z D β hβ ξ hξ
        hT G frame hf hz r hr k
  refine nativeUV_orderDifference_of_rootedOrders order bulk (rgTorusVolume T)
    (fun k => (∑' h, a k h) - (∑' h, b k h)) (M+L+R) hzero rfl ?_ h.1 h.2
  intro k
  rw [hTorus, mul_sub]
  rfl

/-- With a common shape cap, the volume times a rooted UV bound with
a square-root spatial exponent is small above one size threshold.
The threshold precedes the geometry and twist. -/
theorem physicalT3_nativeUV_volumeDecay_eventually
    (H c C : ℝ) (hH : 0 < H) (hc : 0 < c) (hC : 0 ≤ C) :
    ∀ δ > (0 : ℝ), ∃ N₀ : ℕ, ∀ (T : RGTorusShape), N₀ ≤ T.scale →
      rgTorusShapeNorm T ≤ H →
      (rgTorusVolume T : ℝ) * (C * Real.exp (-c * Real.sqrt (T.scale : ℝ))) ≤ δ := by
  intro δ hδ
  let A := (H^2 / 2) * C
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 4 c hc).const_mul A
  have h := ht.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at h
  have he := (tendsto_order.1 h).2 δ hδ
  rw [eventually_atTop] at he
  obtain ⟨N₀,hN₀⟩ := he
  refine ⟨N₀, fun T hN hShape => ?_⟩
  have hbound := hN₀ (T.scale : ℕ) hN
  change A * (Real.sqrt (T.scale : ℝ) ^ (4 : ℝ) *
    Real.exp (-c * Real.sqrt (T.scale : ℝ))) < δ at hbound
  have hS : Real.sqrt (T.scale : ℝ) ^ (4 : ℝ) = (T.scale : ℝ)^2 := by
    rw [show (4 : ℝ) = (4 : ℕ) by norm_num, Real.rpow_natCast]
    calc
      _ = (Real.sqrt (T.scale : ℝ)^2)^2 := by rw [← pow_mul]
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  rw [hS] at hbound
  refine (mul_le_mul_of_nonneg_right (rgTorusVolume_le_of_shape T H hH hShape)
    (mul_nonneg hC (Real.exp_nonneg _))).trans ?_
  calc
    _ = A * ((T.scale : ℝ)^2 * Real.exp (-c * Real.sqrt (T.scale : ℝ))) := by dsimp [A]; ring
    _ ≤ δ := hbound.le

end

end TiltedIsing.Impl.RG.Packet3
