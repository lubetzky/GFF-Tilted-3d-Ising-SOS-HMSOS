-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.RG.FirstTreesCumulantChoices
public import TiltedIsing.Impl.RG.FirstTreesUnbalancedChoices
import Mathlib.Tactic

/-! # The actual complete-word fast/external expansion

Theorem 5.10 [`thm:truncated_expectation_bound`]; Step 5 of the proof of Proposition 5.12 [`st:first-trees`]. Each original occurrence has its
physical colour. Expanding every occurrence once retains exactly the
globally balanced choices; the other connected coefficients vanish.
-/

@[expose] public section
open Classical
open scoped BigOperators
namespace TiltedIsing.Impl.RG
open Grassmann

/-- Role of an original occurrence after choosing the fast slots `S`.
`true` is black and `false` is white; every other slot stays external. -/
noncomputable def firstTreeChoiceRole {N : ℕ} (black : Fin N → Bool)
    (S : Finset (Fin N)) (i : Fin N) : FirstTreeFieldRole :=
  if i ∈ S then if black i then .fastBlack else .fastWhite else .external

/-- Actual fast vector at an original occurrence of its prescribed colour. -/
noncomputable def firstTreeOriginalFastVectors {N m d : ℕ}
    (black : Fin N → Bool) (b w : Fin N → Fin m) (i : Fin N) :
    GeneratorSpace m × GeneratorSpace d :=
  (if black i then blackVector (b i) else whiteVector (w i),0)

/-- Slotwise fast/external choices are precisely the role-labelled
original vectors; neither their order nor their input owner changes. -/
theorem firstTreeChoiceRole_vectors {N m d : ℕ}
    (black : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (S : Finset (Fin N)) :
    S.piecewise (firstTreeOriginalFastVectors black b w) (fun i => (0,e i)) =
      firstTreeRoleVectors (firstTreeChoiceRole black S) b w e := by
  funext i
  by_cases hi : i ∈ S <;> cases hcol : black i <;>
    simp [Finset.piecewise,hi,firstTreeChoiceRole,hcol,
      firstTreeOriginalFastVectors,firstTreeRoleVectors]

/-- Exact expansion of the actual complete-word cumulant over balanced
retained-fast choices only. No local colour balance is assumed. -/
theorem firstTreeActualCumulant_balanced_choices
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (black : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) :
    gaussianCovarianceJointCumulant C
      (a.insertion (firstTreeOriginalFastVectors black b w + (fun i => (0,e i)))) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack =
          firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite),
        gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole black S) b w e)) := by
  rw [firstTreeCumulant_expand_choices]
  simp_rw [firstTreeChoiceRole_vectors]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro S hS hnot
  have hne : firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack ≠
      firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite := by
    simpa only [Finset.mem_filter,Finset.mem_univ,true_and] using hnot
  exact firstTreeUnbalancedChoice_cumulant C a _ b w e hne

/-- External extraction commutes with the actual balanced-choice
expansion, so every remaining term can use the physical cumulant bound. -/
theorem firstTreeActualCoefficient_balanced_choices
    {V : Type*} [Fintype V] [LinearOrder V] {N m d : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily V N)
    (black : Fin N → Bool) (b w : Fin N → Fin m)
    (e : Fin N → GeneratorSpace d) (U : Finset (Fin (2*d))) :
    (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
      (a.insertion (firstTreeOriginalFastVectors black b w + (fun i => (0,e i))))) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin N))).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole black S) .fastBlack =
          firstTreeRoleCount (firstTreeChoiceRole black S) .fastWhite),
        (monomialBasis d).coord U (gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole black S) b w e))) := by
  rw [firstTreeActualCumulant_balanced_choices,map_sum]

end TiltedIsing.Impl.RG
