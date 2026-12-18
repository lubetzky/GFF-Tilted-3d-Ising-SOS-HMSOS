-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17NativePlaneTopProbeMass
import TiltedIsing.Impl.Reference.GMT17NativePlaneTopPinnedPlacement
import all TiltedIsing.Impl.Reference.GMT17NativePlaneTopPhysicalLine
import Mathlib.Tactic

/-! # The ordered probe weights on complete words

The external factors stripping the phases cancel those in the
scalar extraction. In complete-word coordinates only the directed
kinetic displacement and the external color permutation sign remain.
-/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Native

open Classical

/-- Kinetic weight on complete words, supported at a root at zero and
two selected fields of color zero. -/
noncomputable def planeTopOrderedKineticWeight (w : Fin 2 → Leg) : ℂ :=
  if (w 0).1 = 0 ∧ ∀ j, (w j).2 = 0 then (((-(w 1).1).1 : ℤ) : ℂ) else 0

/-- Quartic weight on complete words, supported at a root at zero
with all four colors appearing exactly once. -/
noncomputable def planeTopOrderedQuarticWeight (w : Fin 4 → Leg) : ℂ :=
  if h : (w 0).1 = 0 ∧ Function.Injective (fun j => (w j).2) then
    ((Equiv.Perm.sign (Equiv.ofBijective (fun j => (w j).2) h.2.bijective_of_finite) : ℤ) : ℂ)
  else 0

/-- The only positional support guard on the kinetic extraction is
the position of the selected root. -/
theorem planeTopOrderedKineticWeight_zero_of_unpinned (w : Fin 2 → Leg)
    (h : (w 0).1 ≠ 0) : planeTopOrderedKineticWeight w = 0 := by
  simp [planeTopOrderedKineticWeight, h]

/-- A nonzero ordered kinetic weight belongs to the kinetic probe family. -/
theorem planeTopOrderedKineticWeight_zero_of_not_probe (w : Fin 2 → Leg)
    (h : w ∉ Set.range planeTopKineticProbe) : planeTopOrderedKineticWeight w = 0 := by
  rw [planeTopOrderedKineticWeight]
  split_ifs with hw
  · exfalso
    apply h
    refine ⟨-(w 1).1, ?_⟩
    funext i
    fin_cases i
    · exact Prod.ext hw.1.symm (hw.2 0).symm
    · exact Prod.ext (neg_neg _) (hw.2 1).symm
  · rfl

/-- Restore the kinetic probe weight after stripping the outgoing
phases. The color-zero character is identically one. -/
theorem planeTopOrderedKineticWeight_eq (x : Position) :
    planeTopKineticWeight x *
      (∏ j, (fermiPhase (planeTopKineticProbe x j).2 (planeTopKineticProbe x j).1)⁻¹) =
    planeTopOrderedKineticWeight (planeTopKineticProbe x) := by
  have hc (j : Fin 2) : (planeTopKineticProbe x j).2 = 0 := by fin_cases j <;> rfl
  have h0 : (planeTopKineticProbe x 0).1 = 0 := rfl
  have h1 : (planeTopKineticProbe x 1).1 = -x := rfl
  simp only [planeTopKineticWeight, planeTopOrderedKineticWeight, hc, h0, h1,
    true_and, forall_const, ite_true, top_fermiPhase_zero, inv_one, Finset.prod_const_one,
    mul_one, neg_neg]

/-- The only positional support guard on the quartic extraction is
the position of the selected root. -/
theorem planeTopOrderedQuarticWeight_zero_of_unpinned (w : Fin 4 → Leg)
    (h : (w 0).1 ≠ 0) : planeTopOrderedQuarticWeight w = 0 := by
  simp [planeTopOrderedQuarticWeight, h]

/-- A nonzero ordered quartic weight belongs to the quartic probe family. -/
theorem planeTopOrderedQuarticWeight_zero_of_not_probe (w : Fin 4 → Leg)
    (h : w ∉ Set.range planeTopQuarticProbe) : planeTopOrderedQuarticWeight w = 0 := by
  rw [planeTopOrderedQuarticWeight]
  split_ifs with hw
  · exfalso
    apply h
    let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ hw.2.bijective_of_finite
    refine ⟨⟨((w 1).1, (w 2).1, (w 3).1), σ⟩, ?_⟩
    funext j
    fin_cases j
    · exact Prod.ext hw.1.symm rfl
    · rfl
    · rfl
    · rfl
  · rfl

/-- The restored quartic probe weight is the signed color ordering. -/
theorem planeTopOrderedQuarticWeight_eq (x : PlaneTopQuarticProbe) :
    planeTopQuarticWeight x *
      (∏ j, (fermiPhase (planeTopQuarticProbe x j).2 (planeTopQuarticProbe x j).1)⁻¹) =
    planeTopOrderedQuarticWeight (planeTopQuarticProbe x) := by
  have h : (planeTopQuarticProbe x 0).1 = 0 ∧
      Function.Injective (fun j => (planeTopQuarticProbe x j).2) := ⟨rfl, x.2.injective⟩
  let P := ∏ j, fermiPhase (planeTopQuarticProbe x j).2 (planeTopQuarticProbe x j).1
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => Complex.exp_ne_zero _)
  have hcolor : Equiv.ofBijective (fun j => (planeTopQuarticProbe x j).2)
      h.2.bijective_of_finite = x.2 := Equiv.ext (fun _ => rfl)
  rw [planeTopOrderedQuarticWeight, dite_eq_left h, hcolor, planeTopQuarticWeight,
    Finset.prod_inv_distrib]
  change (((Equiv.Perm.sign x.2 : ℤ) : ℂ) * P) * P⁻¹ = _
  rw [mul_assoc, mul_inv_cancel₀ hP, mul_one]

/-- A quartic readout contributes at most the norm of a unit sign. -/
theorem planeTopOrderedQuarticWeight_norm_le (w : Fin 4 → Leg) :
    ‖planeTopOrderedQuarticWeight w‖ ≤ 1 := by
  rw [planeTopOrderedQuarticWeight]
  split_ifs with h
  · rcases Int.units_eq_one_or
        (Equiv.Perm.sign (Equiv.ofBijective (fun j => (w j).2) h.2.bijective_of_finite))
        with hs | hs <;> simp [hs]
  · simp

end TiltedIsing.Impl.Reference.GMT17Native
