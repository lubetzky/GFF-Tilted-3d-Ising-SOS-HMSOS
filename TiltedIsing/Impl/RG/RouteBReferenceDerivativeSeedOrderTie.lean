-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.SelectedMultilinearTransport
import Mathlib.Tactic

/-! # Identification of the plane orders of the ordinary derivative seed -/

public section

open Filter MeasureTheory
open scoped Topology

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract

open Packet3 TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1

/-- Fixed-period removal of the UV cutoff followed by the plane limit
identifies the bare order with the pinned order in the seed. -/
theorem packet9RouteB_derivativeSeedOrdinaryOrder_eq_of_cutoffLimits
    (D : AdaptedInfraredCutoffData) (V : RouteBReferenceOrders) (hV : V.PinnedViaUV D)
    {f : ℕ} (hf : 2 ≤ f) (β : Fin f → Bool × Bool) (r : ℕ)
    (U : {T : ℝ // 1 ≤ T} → VM f 0) (W : VM f 0) :
    let t := packet7InitialRadius D / 2
    (∀ T : {T : ℝ // 1 ≤ T}, let hT := zero_lt_one.trans_le T.property
      letI : Fact (0 < T.val) := ⟨hT⟩
      Tendsto (fun M => VectorMeasure.etvDist (U T)
        (nativeUVC3TopCoefficient T t hT (packet7C3PositionScale_pos D)
          ⟨1, by norm_num⟩ 0 M r Fin.elim0 β (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
    Tendsto (fun T => VectorMeasure.etvDist (U T) W) atTop (𝓝 0) →
    W = V f 0 hf Fin.elim0 β r := by
  intro t hCut hVol
  let side (L : ℝ) : {T : ℝ // 1 ≤ T} := ⟨max 1 (t*L),le_max_left _ _⟩
  have ht : 0 < t := packet7C3PositionScale_pos D
  have hSide : Tendsto side atTop atTop := by
    apply tendsto_atTop.mpr
    intro T
    filter_upwards [(tendsto_id.const_mul_atTop ht).eventually_ge_atTop T.val] with L hL
    exact hL.trans (le_max_right _ _)
  let C (L : ℝ) (hL : 0 < L) (M : ℕ) : VM f 0 :=
    let hT := mul_pos ht hL
    letI : Fact (0 < t*L) := ⟨hT⟩
    nativeUVC3TopCoefficient (t*L) t hT ht ⟨1, by norm_num⟩ 0 M r Fin.elim0 β
      (.inl ⟨0, by omega⟩)
  have hC (L : ℝ) (hL : 0 < L) (hs : 8 ≤ packet9TorusSize D L 0) :
      Tendsto (fun M => VectorMeasure.etvDist (C L hL M) (U (side L))) atTop (𝓝 0) := by
    have hSize : packet9TorusSize D L 0 = t*L := by
      unfold packet9TorusSize t packet7InitialRadius
      rw [packet9_infraredScale_zero]
      ring
    have hTL : 1 ≤ t*L := (by norm_num : (1 : ℝ) ≤ 8).trans (hSize ▸ hs)
    have he : side L = ⟨t*L,hTL⟩ := Subtype.ext (max_eq_right hTL)
    rw [he]
    exact (hCut ⟨t*L,hTL⟩).congr fun M => VectorMeasure.etvDist_comm _ _
  ext E _
  have hW := viaUV_of_fixedPeriod_etvDist D E C (U ∘ side) W hC (hVol.comp hSide)
  exact tendsto_nhds_unique hW.2 ((hV f 0 hf Fin.elim0 β r).2 E).2

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun.PlaneContract
