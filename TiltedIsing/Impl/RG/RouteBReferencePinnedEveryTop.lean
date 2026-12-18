-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferencePinnedUVLimits
import TiltedIsing.Impl.RG.RouteBReferenceCompact

/-! # Top dilation for pinned Route B coefficients -/

public section

open Filter MeasureTheory Set

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- Uniqueness of the unit-top limit identifies the pinned family with the
compact-width family, whose UV limit holds at every top dilation. -/
theorem RouteBReferenceOrders.PinnedViaUV.everyTop
    {V : RouteBReferenceOrders} {D : AdaptedInfraredCutoffData} (hV : V.PinnedViaUV D) :
    ∀ f m (hf : 2 ≤ f) χ (α : Fin f → Bool × Bool) r,
      let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
      let s := packet7InitialRadius D / 2
      (∀ᵐ x ∂(V f m hf χ α r).variation, x o = 0) ∧
        ∀ top E, ViaUV D 0 (fun L hL M =>
          let hT := mul_pos (packet7C3PositionScale_pos D) hL
          letI : Fact (0 < s * L) := ⟨hT⟩
          nativeUVC3TopCoefficient (s * L) s hT (packet7C3PositionScale_pos D)
            top 0 M r χ α o E) (V f m hf χ α r E) := by
  intro f m hf χ α r o s
  refine ⟨(hV f m hf χ α r).1, ?_⟩
  intro top E
  have hp : ({s} : Set ℝ) ⊆ Ioi 0 := singleton_subset_iff.mpr (packet7C3PositionScale_pos D)
  obtain ⟨_, _, F, hF, _⟩ :=
    packet8RouteBReferenceRun_on_compact_widths {s} isCompact_singleton hp 1 1 one_pos one_pos
  let w : ({s} : Set ℝ) := ⟨s, mem_singleton s⟩
  obtain ⟨U, A, δ, hA, hδ, hCut, hVol, _⟩ := hF f m hf χ α
  have h := routeB_nativeUVOrder_viaUV_of_compactLimits D χ α o
    (U w) (F w f m hf χ α) A δ hA hδ (hCut w)
    (fun n ε hε => (hVol n ε hε).mono fun _ hL => hL w)
  have he : V f m hf χ α r E = F w f m hf χ α r E :=
    tendsto_nhds_unique ((hV f m hf χ α r).2 E).2 (h ⟨1, by norm_num⟩ r E).2
  rw [he]
  exact h top r E

end TiltedIsing.Impl.RG.Packet3
