-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.RouteBReferenceEndpoint
public import TiltedIsing.Impl.RG.RouteBReferenceCompactSeedLimit

/-! # Pinned coefficient limits on the selected Route B family -/

public section

open MeasureTheory

namespace TiltedIsing.Impl.RG.Packet3

open TiltedIsing.Impl.Reference TiltedIsing.Impl.Reference.Packet7R1
open Weak51.FiniteWindow Weak51.FiniteWindow.TwoRun

/-- The fixed-fermion-pin UV-first limits on the physical period, using
the unit top dilation. All source labels and field-bearing orders use the
supplied coefficient family. -/
@[expose] def RouteBReferenceOrders.PinnedViaUV (V : RouteBReferenceOrders)
    (D : AdaptedInfraredCutoffData) : Prop :=
  ∀ f m (hf : 2 ≤ f) χ (α : Fin f → Bool × Bool) r,
    let o : Fin f ⊕ Fin m := .inl ⟨0, by omega⟩
    let width := packet7InitialRadius D / 2
    (∀ᵐ x ∂(V f m hf χ α r).variation, x o = 0) ∧
      ∀ E, ViaUV D 0 (fun L hL M =>
        let hT := mul_pos (packet7C3PositionScale_pos D) hL
        letI : Fact (0 < width * L) := ⟨hT⟩
        nativeUVC3TopCoefficient (width * L) width hT (packet7C3PositionScale_pos D)
          ⟨1, by norm_num⟩ 0 M r χ α o E) (V f m hf χ α r E)

end TiltedIsing.Impl.RG.Packet3
