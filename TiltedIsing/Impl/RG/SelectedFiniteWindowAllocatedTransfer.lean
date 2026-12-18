-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.SelectedFiniteWindowTransferOrderRead
public import TiltedIsing.Impl.RG.SelectedScalarAllocatedTuple
import TiltedIsing.Impl.RG.SelectedPlaneAllOrderMajorant

/-! # Ordered source allocations in the grouped transfer construction -/

public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun

open TiltedIsing.Impl.Reference Packet7R1 GMT20Parameters TwoBlock
open TiltedIsing.Impl.Grassmann

/-- The number of ordered source slots placed at a vertex. -/
abbrev finiteWindowAllocationDegree {m k : ℕ} (alloc : Fin m → Fin k) (i : Fin k) :=
  Fintype.card {l : Fin m // alloc l = i}

/-- Within each vertex, source slots keep their global order. -/
@[expose] noncomputable def finiteWindowAllocationSlots {m k : ℕ}
    (alloc : Fin m → Fin k) : Fin m ≃ Σ i, Fin (finiteWindowAllocationDegree alloc i) :=
  (Equiv.sigmaFiberEquiv alloc).symm.trans
    (Equiv.sigmaCongrRight fun i => (Fintype.orderIsoFinOfCardEq
      {l : Fin m // alloc l = i} rfl).toEquiv.symm)

/-- The induced order is inherited even when both marks belong to one vertex. -/
theorem finiteWindowAllocationSlots_strictMono {m k : ℕ} (alloc : Fin m → Fin k) (i : Fin k) :
    StrictMono (fun l => (finiteWindowAllocationSlots alloc).symm ⟨i,l⟩) := by
  intro a b hab
  change ((Fintype.orderIsoFinOfCardEq {l : Fin m // alloc l = i} rfl a).val : Fin m) <
    (Fintype.orderIsoFinOfCardEq {l : Fin m // alloc l = i} rfl b).val
  exact (Fintype.orderIsoFinOfCardEq {l : Fin m // alloc l = i} rfl).strictMono hab

/-- Read the ordered transfers on the same grouped measure used for every
allocation and every test. -/
@[expose] noncomputable def finiteWindowAllocatedTransferWord {m k : ℕ}
    (w : Window) (U : SelectedPlaneWords) (col : Fin m → Fin 3) (q : Fin m → ℤ × ℤ)
    (alloc : Fin m → Fin k) (i : Fin k) (v : SelectedScalarInputWord) :
    Alg (irDim (packet7InitialRadius w.D) w.L) :=
  let n := finiteWindowAllocationDegree alloc i
  let slot (l : Fin n) := (finiteWindowAllocationSlots alloc).symm ⟨i,l⟩
  finiteWindowTransferWord w (Prod.fst ∘ v.2) (selectedPlaneDirections ∘ v.2)
    (q ∘ slot) (U v.1.val n v.2 (col ∘ slot))

end TiltedIsing.Impl.RG.Weak51.FiniteWindow.TwoRun
