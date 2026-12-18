-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import all TiltedIsing.Impl.Reference.C3WardVacuumIncomingReadout
import TiltedIsing.Impl.Reference.NativeUVInputC3TopDisplacementMoment
import TiltedIsing.Impl.Reference.C3AnnularFourierUnits
import TiltedIsing.Impl.Reference.C3WardUVOrdinarySeries
import Mathlib.Tactic

/-! # Restored quartic restart input on supplied pinned UV limits -/

public section

open MeasureTheory Filter Set
open scoped Topology

namespace TiltedIsing.Impl.Reference

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann GMT20Parameters TwoBlock

/-- The ordinary restart reads the supplied pinned UV limit on a
canonical coupling disc chosen before the chart in a compact width set.
The coefficient family also serves the subsequent volume limit. -/
theorem packet7C3WardUVRestart_restoredOrders_of_cutoffLimits_on_compact
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) :
    ∃ γ > 0, ∀ (G : AdaptedInfraredCutoffData), packet7InitialRadius G / 2 ∈ K →
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β
            (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) *
            ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L (s*L) a u β Fin.elim0 x
              ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient (s*L) (U β r)])
            ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  classical
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVRestart_coord_hasSum_orders_on_compact K hK hpos
  refine ⟨γ,hγ,?_⟩
  intro G hWidth s c P L hL hs _ hSide k hk top hTop u hu U hLim g hg a
  let T := s*L
  let hT : 0 < T := mul_pos hs hL
  let pin : Fin u.card ⊕ Fin 0 := .inl ⟨0, by omega⟩
  let v := nativeUVTorusPotential T s hT hs
  obtain ⟨_,_,_,_,_,_,HV⟩ := nativeUVTorusPotential_uniformBounds s 0 hs le_rfl
  have hv : Continuous v := (HV T hT hSide).continuous
  have hev : ∀ x, v (-x) = v x := (HV T hT hSide).even
  have hU (β : Fin u.card → Bool × Bool) (r : ℕ) : IsFiniteMeasure (U β r).variation := by
    let W N := nativeUVC3TopCoefficient T s hT hs top 0 N (r+1) Fin.elim0 β pin
    obtain ⟨N,hN⟩ := ((hLim β r).eventually (Iio_mem_nhds ENNReal.zero_lt_top)).exists
    let finiteDifference : IsFiniteMeasure (U β r - W N).variation := ⟨hN⟩
    let nonemptyVertices : Nonempty (Fin ((r+1)+0)) := ⟨0⟩
    let finiteCutoff := topCoefficient_finiteVariation (r := r+1) T hT s hs hv top 0 N Fin.elim0 β pin
    rw [show U β r = (U β r - W N) + W N by abel]
    exact isFiniteMeasure_of_le _ VectorMeasure.variation_add_le
  let B (r : ℕ) := (g / (P.discriminant : ℂ))^(r+1) *
    ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L T a u β Fin.elim0 x
      ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient T (U β r)]
  have hB (r : ℕ) : Tendsto (fun N : ℕ => packet7C3WardUVOrder G g L ((N : ℤ)+k+1)
      (r+1) Fin.elim0 Fin.elim0 u) atTop (𝓝 (B r)) :=
    packet7C3WardUVOrdinaryOrder_tendsto_restoredPinned G g L hL k hs hk top hTop r u pin
      hv hev (fun β => U β r) (fun β => hU β r) (fun β => hLim β r)
  exact wardRestart_coord_hasSum_of_pinnedOrderLimits G L hL g γ (H G hWidth) hSide hg u hu k B hB

/-- The actual ordinary restart reads the signed measures supplied by
the pinned UV limit. This lets the occupied expansion use the same
coefficient family as the UV-first, volume-second planar convergence. -/
theorem packet7C3WardUVRestart_restoredOrders_of_cutoffLimits
    (G : AdaptedInfraredCutoffData) :
    let s := packet7InitialRadius G / 2
    let c := packet7InitialRadius G
    let P := packet7C3Parameters G
    ∃ γ > 0, ∀ (L : ℝ) (hL : 0 < L) (hs : 0 < s) [Fact (0 < s*L)], 1 ≤ s*L →
      ∀ (k : ℤ), (2 : ℝ)^k ≤ s → ∀ (top : NativeUVC3TopDilation),
      (∀ (M : ℕ) n, P.uvCutoff L ((M : ℤ)+k+1) n = nativeUVC3TopCutoff (s*L) top M n) →
      ∀ (u : Finset (Fin (4*irDim c L))) (hu : 2 ≤ u.card),
      ∀ (U : (Fin u.card → Bool × Bool) → ℕ → VectorMeasure ((Fin u.card ⊕ Fin 0) → ℝ × ℝ) ℂ),
        (∀ β r, Tendsto (fun M : ℕ => VectorMeasure.etvDist (U β r)
          (nativeUVC3TopCoefficient (s*L) s (mul_pos hs hL) hs top 0 M (r+1) Fin.elim0 β
            (.inl ⟨0, by omega⟩))) atTop (𝓝 0)) →
        ∀ g : ℂ, ‖g / (P.discriminant : ℂ)‖ < γ →
          let a : ℂ := (Real.sqrt (s^3 * P.sqrtDisc) : ℂ)⁻¹
          HasSum (fun r => (g / (P.discriminant : ℂ))^(r+1) *
            ∑ β, ∫ᵛ x, packet7C3WardRetainedTest c L (s*L) a u β Fin.elim0 x
              ∂[ContinuousLinearMap.mul ℝ ℂ; referenceUV_restoreCoefficient (s*L) (U β r)])
            ((basis _).coord u (gmt20NativeUVRestart P packet7C3UVProfile c packet7Gaussian g L)) := by
  intro s c P
  have hs : 0 < s := (packet7C3_selectedTopCarrier G).1
  obtain ⟨γ,hγ,H⟩ := packet7C3WardUVRestart_restoredOrders_of_cutoffLimits_on_compact
    {s} isCompact_singleton (singleton_subset_iff.mpr hs)
  exact ⟨γ,hγ,H G rfl⟩

end TiltedIsing.Impl.Reference
