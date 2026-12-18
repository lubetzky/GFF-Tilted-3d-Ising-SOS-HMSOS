-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

public section

namespace TiltedIsing.Impl.RG.Packet3

/-- Bound the mass on long lifts by the mass on an original planar
cutoff containing their images. The field-free lift rows vanish. -/
theorem uvLiftTail_transport_of_support
    {J K C : Type*} [NormedAddCommGroup C] (positive long : J → Prop) (cut : K → Prop)
    (F : Subtype positive ≃ K) (liftRow : J → C) (planeRow : K → C)
    (hZero : ∀ j, ¬ positive j → liftRow j = 0)
    (hRow : ∀ j : Subtype positive, liftRow j.val = planeRow (F j))
    (hCut : ∀ j : Subtype positive, long j.val → cut (F j))
    (hPlane : Summable (fun k : Subtype cut => ‖planeRow k.val‖)) :
    (∑' j : Subtype long, ‖liftRow j.val‖) ≤ ∑' k : Subtype cut, ‖planeRow k.val‖ := by
  let P : Set (Subtype long) := {j | positive j.val}
  let f (j : P) : Subtype cut := ⟨F ⟨j.val.val, j.property⟩, hCut _ j.val.property⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun x : Subtype positive => x.val)
      (F.injective (congrArg (fun x : Subtype cut => x.val) hij))
  have hSupport : Function.support (fun j : Subtype long => ‖liftRow j.val‖) ⊆ P := by
    intro j hj
    by_contra hn
    exact hj ((congrArg norm (hZero j.val hn)).trans norm_zero)
  calc
    (∑' j : Subtype long, ‖liftRow j.val‖) = ∑' j : P, ‖liftRow j.val.val‖ :=
      (tsum_subtype_eq_of_support_subset hSupport).symm
    _ = ∑' j : P, ‖planeRow (f j).val‖ :=
      tsum_congr (fun j => congrArg norm (hRow ⟨j.val.val, j.property⟩))
    _ ≤ ∑' k : Subtype cut, ‖planeRow k.val‖ :=
      tsum_comp_le_tsum_of_inj hPlane (fun _ => norm_nonneg _) hf

end TiltedIsing.Impl.RG.Packet3
