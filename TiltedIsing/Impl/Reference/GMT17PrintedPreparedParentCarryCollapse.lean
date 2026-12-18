-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PrintedPreparedParentCarryPreparedWords
import Mathlib.Tactic

/-! # Ordered coefficients of the inherited collapsed words -/

@[expose] public section

namespace TiltedIsing.Impl.Reference.GMT17Printed

open GMT17Native

/-- The sign needed to put the collapsed colors in native order. A
repeated color contributes zero to the alternating parent response. -/
noncomputable def preparedParentCollapsedQuarticSign (v : Fin 4 → Leg) : ℂ := by
  classical
  exact if h : Function.Injective (fun i => (v i).2) then
    ((Equiv.Perm.sign (Equiv.ofBijective _ h.bijective_of_finite) : ℤ) : ℂ)
  else 0

/-- The collapsed coefficient includes the sign of the reordering and
the normalization of the inherited word, both at its original anchor. -/
noncomputable def preparedParentCollapsedQuarticWeight (z : ℝ) (M : PlaneGroupedMonomial 1)
    (v : Fin 4 → Leg) : ℂ :=
  preparedParentResolvedQuarticWeight z M v * preparedParentCollapsedQuarticSign v

/-- One collapsed word has precisely one ordered onsite response after
alternation. Its anchor stays at the original first field. -/
theorem preparedParentCollapsedQuartic_response (R : PlaneField [⋀^Fin 4]→ₗ[ℂ] ℂ)
    (v : Fin 4 → Leg) :
    R (fun i => planeFieldAt ((v 0).1, (v i).2)) =
      preparedParentCollapsedQuarticSign v * R (fun i => planeFieldAt ((v 0).1, i)) := by
  classical
  by_cases h : Function.Injective (fun i => (v i).2)
  · let σ : Equiv.Perm (Fin 4) := Equiv.ofBijective _ h.bijective_of_finite
    rw [preparedParentCollapsedQuarticSign, dite_eq_left h]
    change R ((fun i => planeFieldAt ((v 0).1, i)) ∘ σ) = _
    simpa only [Units.smul_def, zsmul_eq_mul] using R.map_perm
      (fun i => planeFieldAt ((v 0).1, i)) σ
  · have hdup : ¬ Function.Injective (fun i => planeFieldAt ((v 0).1, (v i).2)) :=
      fun H => h fun i j hij => H (congrArg (fun c => planeFieldAt ((v 0).1, c)) hij)
    rw [R.map_eq_zero_of_not_injective _ hdup, preparedParentCollapsedQuarticSign,
      dite_eq_right h, zero_mul]

/-- At a common prepared input each normalized, signed collapsed
coefficient carries a minus sign. A response to the uncollapsed form
is retained before the two embeddings are compared. -/
theorem preparedParentInheritedQuartic_response_ordered (z : ℝ) (M : PlaneGroupedMonomial 1)
    (R : PlaneField [⋀^Fin 4]→ₗ[ℂ] ℂ) :
    (prepareWord z ⟨1, M⟩).response 1 R =
      ∑ v ∈ Fintype.piFinset (fun i => (M.field i).support),
        (preparedParentResolvedQuarticWeight z M v * R (fun i => planeFieldAt (v i)) -
          preparedParentCollapsedQuarticWeight z M v * R (fun i => planeFieldAt ((v 0).1, i))) := by
  classical
  change (prepareWord z ⟨1, M⟩).response 1 R.toMultilinearMap = _
  rw [preparedParentInheritedQuartic_response z M R.toMultilinearMap]
  apply Finset.sum_congr rfl
  intro v _
  change preparedParentResolvedQuarticWeight z M v *
      (R (fun i => planeFieldAt (v i)) - R (fun i => planeFieldAt ((v 0).1, (v i).2))) = _
  rw [preparedParentCollapsedQuartic_response R v, preparedParentCollapsedQuarticWeight]
  ring

end TiltedIsing.Impl.Reference.GMT17Printed
