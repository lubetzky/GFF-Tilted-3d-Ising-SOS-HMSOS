-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore

import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffRestore
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffFibre
import all TiltedIsing.Impl.RG.CommonSignedTreeMarksItem5BranchCutoffReindex

/-! # Count the tested inherited field columns on the original cutoff -/

public section

open Classical TiltedIsing.Impl.RG.Packet3
open Item5BranchPlacementLabel
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51

/-- Restoring a rooted column reads its original exterior probe with
the same child occurrence. -/
theorem packet9_original_placedEquiv
    {D : KernelChart} {m j : ℕ} (X Y : Item5PrimitivePrefix D)
    (pivot : ∀ (r : ℕ) (d : JetKernelOneStepColorDatum (r + 2)) i,
      Fin (d.family.words i).length)
    (v : Item5RootedCutoffColumn X Y j m pivot) :
    (Item5RootedCutoffColumn.placedEquiv X Y j m pivot v).original =
      originalColumn X Y j v.2.1
        ((rootedEquiv (u := 0) (pivot v.1 v.2.1)).symm v.2.2.1) v.2.2.2 := by
  rfl

end TiltedIsing.Impl.RG.Weak51
end
