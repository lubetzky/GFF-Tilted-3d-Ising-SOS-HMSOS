-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.CoefficientRgSourceMergerAllocationCoordinates
import Mathlib.Tactic

/-! # Spatial coordinates with an outgoing field pinned -/

public section

namespace TiltedIsing.Impl.RG

/-- With a field pinned, all source positions may be summed independently.
Rewriting each source position relative to its own child leaves precisely
one independent relative offset per labelled source. -/
@[expose] noncomputable def jetKernelOneStep_outgoingAllocationEquiv
    {L X : Type*} [AddCommGroup X] {r N m : ℕ}
    (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin m → Fin r) :
    ({z : Fin N → L × X // (z ((a.words root).get (pivot root))).2 = 0} × (Fin m → X)) ≃
      ((JetKernelOneStepRelativeConfigurations (L := L) (X := X) a pivot × (Fin m → X)) ×
        {x : Fin r → X // x root = 0}) :=
  (Equiv.prodCongr (jetKernelOneStepSpatialEquiv a root pivot) (Equiv.refl _)).trans
    { toFun := fun u => ((u.1.1, fun j => u.2 j - u.1.2.val (owner j)), u.1.2)
      invFun := fun u => ((u.1.1, u.2), fun j => u.1.2 j + u.2.val (owner j))
      left_inv := fun u => Prod.ext rfl (funext fun j => sub_add_cancel _ _)
      right_inv := fun u => Prod.ext (Prod.ext rfl (funext fun j => add_sub_cancel_right _ _)) rfl }

/-- A child profile and the relative offsets reconstruct the same physical
input mass as the corresponding outgoing configuration. This is the
translation identity for one allocated child, with the edge type fixed. -/
theorem jetKernelOneStep_outgoingAllocation_inputProduct_norm
    {r N m : ℕ} (a : GaussianOccurrenceFamily (Fin r) N)
    (root : Fin r) (pivot : (i : Fin r) → Fin (a.words i).length)
    (owner : Fin m → Fin r) (typ : Fin m → Fin 3)
    (K : (i : Fin r) → (Fin (a.words i).length → JetLeg) →
      (Fin (a.words i).length → ℤ × ℤ) →
      ({j : Fin m // owner j = i} → CoefficientRgEdge) → ℂ)
    (hK : ∀ i α x v (t : ℤ × ℤ),
      ‖K i α (fun j => x j + t)
        (fun j => ((v j).1 + selectedPatchFourierCoord t, (v j).2))‖ = ‖K i α x v‖)
    (y : JetKernelOneStepRelativeConfigurations (L := JetLeg) (X := ℤ × ℤ) a pivot)
    (offset : Fin m → ℤ × ℤ) (x : {x : Fin r → ℤ × ℤ // x root = 0}) :
    let u := (jetKernelOneStep_outgoingAllocationEquiv a root pivot owner).symm ((y, offset), x)
    let e (j : Fin m) : CoefficientRgEdge := (selectedPatchFourierCoord (u.2 j), typ j)
    ‖jetKernelOneStepInputProduct a (fun i α w => K i α w (fun j => e j.val)) u.1.val‖ =
      ∏ i, ‖K i (fun j => ((y i).val j).1) (fun j => ((y i).val j).2)
        (fun j => (selectedPatchFourierCoord (offset j.val), typ j.val))‖ := by
  intro u e
  have hz (i : Fin r) (j : Fin (a.words i).length) :
      u.1.val ((a.words i).get j) = (((y i).val j).1, ((y i).val j).2 + x.val i) := by
    change ((jetKernelOneStepSpatialEquiv a root pivot).symm (y, x)).val _ = _
    exact jetKernelOneStepSpatialEquiv_symm_word a root pivot y x i j
  have hsrc (i : Fin r) (j : {j : Fin m // owner j = i}) :
      e j.val = (selectedPatchFourierCoord (offset j.val) + selectedPatchFourierCoord (x.val i),
        typ j.val) := by
    change (selectedPatchFourierCoord (offset j.val + x.val (owner j.val)), typ j.val) = _
    rw [j.property]
    congr 1
    ext <;> simp [selectedPatchFourierCoord, add_comm]
  simp only [jetKernelOneStepInputProduct, norm_prod]
  apply Finset.prod_congr rfl
  intro i _
  simpa only [hz, hsrc] using hK i (fun j => ((y i).val j).1)
    (fun j => ((y i).val j).2)
    (fun j => (selectedPatchFourierCoord (offset j.val), typ j.val)) (x.val i)

end TiltedIsing.Impl.RG

end
