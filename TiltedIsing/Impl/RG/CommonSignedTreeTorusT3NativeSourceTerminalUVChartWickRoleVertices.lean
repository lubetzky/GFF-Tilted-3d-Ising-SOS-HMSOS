-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesRoleSupport

/-! # Vertex labels of matched native and planar Wick slots -/

public section

namespace TiltedIsing.Impl.RG.Packet3

open Grassmann

/-- A match of original slots which preserves their owners also
preserves the black and white vertex tables in the contracted order. -/
theorem physicalT3_wickVertices_eq_of_roleSlots
    {V : Type*} [Fintype V] [LinearOrder V] {N M : ℕ}
    (x : GaussianOccurrenceFamily V N) (y : GaussianOccurrenceFamily V M)
    (r : Fin N → FirstTreeFieldRole) (s : Fin M → FirstTreeFieldRole)
    (hr : firstTreeRoleCount r .fastWhite = firstTreeRoleCount r .fastBlack)
    (hs : firstTreeRoleCount s .fastWhite = firstTreeRoleCount s .fastBlack)
    (F : Fin N ≃ Fin M) (ho : ∀ j, y.owner (F j) = x.owner j)
    (B W : Fin (firstTreeRoleCount r .fastBlack) ≃ Fin (firstTreeRoleCount s .fastBlack))
    (hB : ∀ j, F (firstTreeRoleBlackSlot r hr j) = firstTreeRoleBlackSlot s hs (B j))
    (hW : ∀ j, F (firstTreeRoleWhiteSlot r hr j) = firstTreeRoleWhiteSlot s hs (W j)) :
    let a := firstTreeOccurrenceRelabel x (firstTreeBalancedRoleEnum r hr)
    let b := firstTreeOccurrenceRelabel y (firstTreeBalancedRoleEnum s hs)
    a.blackVertex = b.blackVertex ∘ B ∧ a.whiteVertex = b.whiteVertex ∘ W := by
  intro a b
  constructor
  · funext j
    change x.owner (firstTreeRoleBlackSlot r hr j) =
      y.owner (firstTreeRoleBlackSlot s hs (B j))
    rw [← hB, ho]
  · funext j
    change x.owner (firstTreeRoleWhiteSlot r hr j) =
      y.owner (firstTreeRoleWhiteSlot s hs (W j))
    rw [← hW, ho]

end TiltedIsing.Impl.RG.Packet3
