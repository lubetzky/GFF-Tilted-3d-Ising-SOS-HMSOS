-- Copyright (c) 2026 Benoît Laslier and Eyal Lubetzky. All rights reserved.
-- Released under Apache 2.0 license as described in the file LICENSE.
module

public import TiltedIsing.Impl.Reference.GMT17PureLocalTaylorSignedComparison
public import TiltedIsing.Impl.RG.FirstTreesRoleSupport
public import TiltedIsing.Impl.RG.FirstTreesActualChoices

/-! # Signed sum of the defects for all balanced role choices

The physical Wick representation and the comparison use the same
fast and retained slots. This allows a linear readout to be applied
after forming the difference in GMT20 Appendix B.
-/

public section

open MeasureTheory

namespace TiltedIsing.Impl.Reference.SiteCluster

open TiltedIsing.Impl.RG TiltedIsing.Impl.Grassmann

/-- External choices with equal numbers of fast black and white fields. -/
abbrev BalancedWickChoice {n : ℕ} (colour : Fin n → Bool) :=
  {E : Finset (Fin n) //
    firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
      firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack}

section

variable {r n m d : ℕ}
variable {colour : Fin n → Bool}

/-- Occurrence family after grouping the selected fast slots by colour. -/
@[expose] noncomputable def balancedWickFamily
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour) :=
  firstTreeOccurrenceRelabel a (firstTreeBalancedRoleEnum (firstTreeChoiceRole colour E.val) E.property)

/-- Sum signed history integrals against the retained exterior word. -/
@[expose] noncomputable def balancedWickSum
    (a : GaussianOccurrenceFamily (Fin (r+1)) n) (E : BalancedWickChoice colour)
    (e : Fin n → GeneratorSpace d)
    (F : ∀ T : Finset (ForestPair (Fin (r+1))),
      ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack)
        T.toList.length → (T → ℝ) → ℂ) : Algebra d :=
  let role := firstTreeChoiceRole colour E.val
  let f := balancedWickFamily a E
  (∑ T ∈ wickSpanningTrees,
    ∑ h ∈ compatibleContractionHistories T.toList f.blackVertex f.whiteVertex,
      (f.wickSign * (contractionHistorySign h : ℂ)) *
        ∫ t in Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1), F T h t) •
    ExteriorAlgebra.ιMulti ℂ (firstTreeRoleCount role .external)
      (e ∘ firstTreeRoleExternalSlot role E.property)

/-- The physical BBF integrand on the selected black and white slots. -/
@[expose] noncomputable def balancedWickIntegrand
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily (Fin (r+1)) n)
    (E : BalancedWickChoice colour) (b w : Fin n → Fin m)
    (T : Finset (ForestPair (Fin (r+1))))
    (h : ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack)
      T.toList.length) (t : T → ℝ) : ℂ :=
  let role := firstTreeChoiceRole colour E.val
  let f := balancedWickFamily a E
  let M := C.submatrix (b ∘ firstTreeRoleBlackSlot role E.property)
    (w ∘ firstTreeRoleWhiteSlot role E.property)
  (wickResidualMatrix T f.blackVertex f.whiteVertex M t h).det *
    contractionCovarianceProduct M h

/-- The actual cumulant minus the summed comparison equals the summed
pointwise defect on the same balanced choices and compatible histories. -/
theorem gaussianCovarianceJointCumulant_sub_eq_balancedWickDefect_of_integrable
    (C : Matrix (Fin m) (Fin m) ℂ) (a : GaussianOccurrenceFamily (Fin (r+1)) n)
    (colour : Fin n → Bool) (b w : Fin n → Fin m) (e : Fin n → GeneratorSpace d)
    (heven : ∀ i, Even (a.words i).length)
    (F : ∀ (E : BalancedWickChoice colour) (T : Finset (ForestPair (Fin (r+1)))),
      ContractionHistory (firstTreeRoleCount (firstTreeChoiceRole colour E.val) .fastBlack)
        T.toList.length → (T → ℝ) → ℂ)
    (hF : ∀ (E : BalancedWickChoice colour) T, T ∈ wickSpanningTrees →
      ∀ h ∈ compatibleContractionHistories T.toList (balancedWickFamily a E).blackVertex
        (balancedWickFamily a E).whiteVertex,
          IntegrableOn (F E T h) (Set.Icc (fun _ : T => (0 : ℝ)) (fun _ => 1))) :
    gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeOriginalFastVectors colour b w + (fun i => (0, e i)))) -
      (∑ E : BalancedWickChoice colour, balancedWickSum a E e (F E)) =
      ∑ E : BalancedWickChoice colour, balancedWickSum a E e
        (fun T h t => balancedWickIntegrand C a E b w T h t - F E T h t) := by
  classical
  rw [firstTreeActualCumulant_balanced_choices]
  have hchoices :
      (∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (fun S => firstTreeRoleCount (firstTreeChoiceRole colour S) .fastBlack =
          firstTreeRoleCount (firstTreeChoiceRole colour S) .fastWhite),
        gaussianCovarianceJointCumulant C
          (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour S) b w e))) =
      ∑ E : BalancedWickChoice colour, gaussianCovarianceJointCumulant C
        (a.insertion (firstTreeRoleVectors (firstTreeChoiceRole colour E.val) b w e)) := by
    exact Finset.sum_subtype (p := fun E =>
        firstTreeRoleCount (firstTreeChoiceRole colour E) .fastWhite =
          firstTreeRoleCount (firstTreeChoiceRole colour E) .fastBlack)
      _ (by intro E; simp [eq_comm]) _
  rw [hchoices, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [firstTreeBalancedChoice_cumulant C a _ E.property b w e]
  exact gaussianCovarianceJointCumulant_sub_eq_historyDefect_of_integrable C
    (balancedWickFamily a E) _ _ _ (by
      intro i
      exact firstTreeOccurrenceRelabel_even a _ heven i)
    (F E) (hF E)

end

end TiltedIsing.Impl.Reference.SiteCluster
