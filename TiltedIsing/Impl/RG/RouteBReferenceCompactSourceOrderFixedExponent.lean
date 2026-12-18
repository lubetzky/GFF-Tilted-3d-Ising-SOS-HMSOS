-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceCompactCarry
public import TiltedIsing.Impl.Reference.NativeUVInputC3LatticePlaneSpatialReserveFixedExponent
public import TiltedIsing.Impl.Reference.NativeUVInputC3TopFreeCutoff
import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit

/-! # The compact spatial reserve on the Route B coefficients -/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51 Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- UV-first uniqueness transfers the reserved spatial weight to the
actual Route B orders at a fixed source order, including order two. -/
theorem routeBReferenceOrders_sourceOrderMass_of_compactUV_of_exponent
    (K : Set ℝ) (hK : IsCompact K) (hpos : K ⊆ Ioi 0) (m : ℕ)
    (η : ℝ) (hη : 0 < η)
    (hshell : 2*η ≤ (nativeUVC3TorusShellEdgeMass_le 1 (by norm_num)).choose)
    (htf : 2*η ≤ (nativeUVC3TopShellEdgeMass_le false).choose)
    (htt : 2*η ≤ (nativeUVC3TopShellEdgeMass_le true).choose)
    (hbf : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le false).choose)
    (hbt : 2*η ≤ (nativeUVC3TopBubbleDifference_weightedMoment_le true).choose) :
    ∀ a : ℝ, 0 < a → ∃ price > 0, ∃ γ > 0, ∃ C > 0,
      ∀ (D : AdaptedInfraredCutoffData) (hw : packet7InitialRadius D / 2 ∈ K)
        (V : RouteBReferenceOrders),
        (∀ f hf χ (α : Fin f → Bool × Bool) r E,
          let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
          let width := packet7InitialRadius D / 2
          ViaUV D 0 (fun L hL M =>
            let hT := mul_pos (packet7C3PositionScale_pos D) hL
            letI : Fact (0 < width * L) := ⟨hT⟩
            nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
              ⟨1, by norm_num⟩ 0 M r χ α o E) (V f m hf χ α r E)) →
        (∑' f : ℕ, ENNReal.ofReal (a^f * price^m) * ∑' r : ℕ, ENNReal.ofReal (γ^r) *
          (if hf : 2 ≤ f then nativeUVFamilyMass (referencePlanar_steinerWeight η)
            (fun χ α => V f m hf χ α r) else 0)) ≤ ENNReal.ofReal C := by
  let top : NativeUVC3TopDilation := ⟨1, by norm_num⟩
  have H := nativeUVC3_planeEndpoint_withSpatialReserve_on_compact_of_exponent K hK hpos top η hη hshell htf htt hbf hbt
  intro a ha
  obtain ⟨price, hPrice, γ, hγ, C, hC, F, hF, hMass⟩ := H a ha
  refine ⟨price, hPrice, γ, hγ, C, hC, ?_⟩
  intro D hw V hUV
  let w : K := ⟨_, hw⟩
  have hEq (f : ℕ) (hf : 2 ≤ f) (χ : Fin m → Bool) (α : Fin f → Bool × Bool) (r : ℕ) :
      V f m hf χ α r = F f m hf χ α w r := by
    obtain ⟨U, A, δ, hA, hδ, hCut, hVol, _⟩ := hF f m hf χ α
    ext E _
    have h := routeB_nativeUVOrder_viaUV_of_compactLimits D χ α (.inl ⟨0, by omega⟩)
      (U w) (F f m hf χ α w) A δ hA hδ (hCut w)
      (fun n ε hε => (hVol n ε hε).mono fun _ hL => hL w) top r E
    exact tendsto_nhds_unique (hUV f hf χ α r E).2 h.2
  refine (ENNReal.tsum_le_tsum fun f => ?_).trans (hMass w).1
  refine le_trans ?_ (ENNReal.le_tsum m)
  refine mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun r => mul_le_mul' le_rfl ?_)
  dsimp only
  split_ifs with hf
  · apply le_of_eq
    congr 1
    funext χ α
    exact hEq f hf χ α r
  · exact le_rfl

end TiltedIsing.Impl.RG.Packet3
