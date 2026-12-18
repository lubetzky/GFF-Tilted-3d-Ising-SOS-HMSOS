-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.JetKernelOneStepContraction
import TiltedIsing.Impl.RG.FirstTreesOccurrencePartition

/-! # Reindexing the joined internal and retained placements -/

public section

namespace TiltedIsing.Impl.RG.P188

open scoped ENNReal

/-- Sum the internal and retained placements by complete original child
words. The equation handles arbitrary coupling of the child supports
and the empty retained word. -/
theorem correctionPlacement_tsum {X : Type*} {r q n : ℕ}
    (f : GaussianOccurrenceFamily (Fin r) (q+q+n))
    (row : ((v : Fin r) → Fin (f.words v).length → X) → ℝ≥0∞) :
    (∑' (x : Fin n → X) (z : Fin (q+q) → X),
      row (fun v j => Fin.append z x ((f.words v).get j))) = ∑' y, row y := by
  let E : (Fin n → X) × (Fin (q+q) → X) ≃ (Fin (q+q+n) → X) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv (q+q) n)
  let C := (Equiv.arrowCongr (firstTreeOccurrenceSlotEquiv f).symm (Equiv.refl X)).trans
    (Equiv.piCurry (fun (v : Fin r) (_ : Fin (f.words v).length) => X))
  exact (ENNReal.tsum_prod' (f := fun p => row (E.trans C p))).symm.trans
    ((E.trans C).tsum_eq row)

end TiltedIsing.Impl.RG.P188
