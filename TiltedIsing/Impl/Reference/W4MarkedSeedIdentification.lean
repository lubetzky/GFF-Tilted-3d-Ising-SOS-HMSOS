-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.SelectedMarkedUVEndpoint
import TiltedIsing.Impl.Reference.C3SeedVolumeUniqueness
import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneLimit
import all TiltedIsing.Impl.Reference.NativeUVInputC3TopVacuumShell
import Mathlib.Tactic

/-! # The selected marked UV rows as iterated fixed-period limits -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.Reference.Packet7R1

open TiltedIsing.Impl.RG

/-- Any family of fixed-period cutoff limits of the pinned one-source C.3
coefficient has the selected marked order as its large-period limit. -/
theorem markedUVOrders_tendsto_of_fixedPeriodCutoffLimits
    (G : AdaptedInfraredCutoffData) (w : ℤˣ) (f : ℕ) (hf : 2 ≤ f)
    (β : Fin f → Bool × Bool) (r : ℕ)
    (F : Ici (1 : ℝ) → VectorMeasure ((Fin f ⊕ Fin 1) → ℝ × ℝ) ℂ)
    (hF : ∀ L : Ici (1 : ℝ),
      let hL : 0 < L.val := zero_lt_one.trans_le L.property
      letI : Fact (0 < L.val) := ⟨hL⟩
      Tendsto (fun M => VectorMeasure.etvDist (F L)
        (nativeUVC3TopCoefficient L (packet7InitialRadius G / 2) hL
          (packet7C3PositionScale_pos G) ⟨1, by norm_num⟩ 0 M r
          (fun _ : Fin 1 => decide (w = 1)) β (.inr 0))) atTop (𝓝 0)) :
    Tendsto (fun L => VectorMeasure.etvDist (F L) (markedUVOrders G w f hf β r))
      atTop (𝓝 0) := by
  let s := packet7InitialRadius G / 2
  let K := Icc s s
  let v : K := ⟨s, le_rfl, le_rfl⟩
  have hp : K ⊆ Ioi 0 := fun _ hx => (packet7C3PositionScale_pos G).trans_le hx.1
  let ε : ℝ := (64 * (1 + Real.sqrt 1000))⁻¹
  have he : 0 < ε := by unfold ε; positivity
  have hs : Real.sqrt 1000 * ε ≤ 1/64 := by
    unfold ε
    rw [mul_inv_le_iff₀ (by positivity)]
    nlinarith only [Real.sqrt_nonneg 1000]
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  let H := nativeUVC3Top_planeDiagonal_on_compact K isCompact_Icc hp ε he hs top
  let h := H.choose_spec.2.choose_spec.2 f 1 hf (fun _ => decide (w = 1)) β (.inr 0)
  let U := h.choose
  let V := h.choose_spec.choose
  have hData := h.choose_spec.choose_spec.choose_spec
  have hEq (L : Ici (1 : ℝ)) : F L = U v L r := by
    let hL : 0 < L.val := zero_lt_one.trans_le L.property
    letI : Fact (0 < L.val) := ⟨hL⟩
    let C (M k : ℕ) := nativeUVC3TopCoefficient L s hL (packet7C3PositionScale_pos G)
      top 0 M k (fun _ : Fin 1 => decide (w = 1)) β (.inr 0)
    have hU := packet7C3Seed_orderCutoff_tendsto_of_geometric (U v L) C
      (ENNReal.ofReal_pos.mpr H.choose_spec.2.choose_spec.1) hData.1 (fun M => ?_) r
    · exact packet7C3Seed_plane_eq_of_iteratedCutoffLimits
        (pure L) (fun _ M => C M r) (fun _ => F L) (fun _ => U v L r) (F L) (U v L r)
        (fun _ => hF L) (fun _ => hU)
        (by simp [VectorMeasure.etvDist]) (by simp [VectorMeasure.etvDist])
    refine (ENNReal.tsum_le_tsum fun k => mul_le_mul' le_rfl ?_).trans (hData.2.1 v L top M)
    unfold VectorMeasure.etvDist
    rw [← lintegral_one]
    exact lintegral_mono fun x => nativeUVWeight_one_le H.choose H.choose_spec.1.le _
  change Tendsto (fun L => VectorMeasure.etvDist (F L) (V v r)) atTop (𝓝 0)
  refine tendsto_order.mpr ⟨fun a ha => (not_lt_of_ge bot_le ha).elim, ?_⟩
  intro a ha
  obtain ⟨η, hη, hηa⟩ := exists_between ha
  exact (hData.2.2.1 r η hη).mono fun L hL => hEq L ▸ (hL v).trans_lt hηa

end TiltedIsing.Impl.Reference.Packet7R1
